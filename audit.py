"""Build CLRT and audit source-level statements and compiled declarations."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Ordinary import outside a module gives access to private and generated names.
# This pass is independent of the source parser used for human-readable output.
ENVIRONMENT_CHECK = r"""import CLRT
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 20000000 in
run_cmd do
  let expected : Nat := EXPECTED_MODULES
  let env ← getEnv
  let mut numMods : Nat := 0
  let mut numProofs : Nat := 0
  let mut names : Array Name := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`CLRT).isPrefixOf m then
      numMods := numMods + 1
      for d in md.constants do
        if d.isAxiom then throwError "project axiom {d.name}"
        if d.isTheorem then numProofs := numProofs + 1
        names := names.push d.name
  let mut used : NameSet := {}
  for nm in names do
    let deps ← collectAxioms nm
    for a in deps do
      unless #[ALLOWED_AXIOMS].contains a do throwError "unexpected {a} for {nm}"
      used := used.insert a
  unless numMods == expected do throwError "unexpected module count {numMods}"
  let npriv := (names.filter isPrivateName).size
  logInfo m!"{numMods} modules, {names.size} constants, {npriv} private names, {numProofs} theorem records, axiom union {used.toArray}"
"""


def check_environment(module_count):
    allowed = ", ".join("`" + name for name in sorted(ALLOWED))
    check = ENVIRONMENT_CHECK.replace("EXPECTED_MODULES", str(module_count))
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT,
        input=check.replace("ALLOWED_AXIOMS", allowed), text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode or re.search(r"\b(?:warning|error)[:(]", result.stdout):
        sys.exit(result.stdout or "Compiled declaration audit failed")
    print(result.stdout.strip())


def targets():
    """Read project-style declarations and check that the root imports every file."""
    root = (ROOT / "CLRT.lean").read_text()
    found = {}
    for path in sorted((ROOT / "CLRT").rglob("*.lean")):
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if f"public import {module}" not in root.splitlines():
            sys.exit(f"Missing top-level import for {module}")
        namespaces = []
        content = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        for line in content.splitlines():
            code = line.split("--")[0].strip()
            if re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", code):
                sys.exit(f"Inspect {module} for {code}")
            if code.startswith("namespace "):
                namespaces.append(code.split()[1])
            elif namespaces and code == "end " + namespaces[-1]:
                namespaces.pop()
            elif re.match(r"^(?:@\[.*?\]\s*)?(?:public |protected )?(?:lemma|theorem)\s", code):
                ident = re.search(r"(?:lemma|theorem)\s+([^\s(\[:{]+)", code)[1]
                name = ".".join([*namespaces, ident])
                if name in found or not name.startswith("CLRT."):
                    sys.exit(f"Check namespace or duplicate for {name} in {module}")
                found[name] = module
        if namespaces:
            sys.exit(f"Open namespace in {module} or unsupported source format")
    if not found:
        sys.exit("No targets found")
    return found


def main():
    def snapshot():
        return {p: p.read_bytes() for p in [ROOT / "CLRT.lean", *(ROOT / "CLRT").rglob("*.lean")]}

    sources = snapshot()
    subprocess.run(["lake", "--wfail", "build"], cwd=ROOT, check=True)
    names = targets()
    source = "module\nimport CLRT\n" + "".join(
        f"#check {name}\n#print axioms {name}\n" for name in names
    )
    run = subprocess.run(
        ["lake", "env", "lean", "--stdin"], input=source, text=True, cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if run.returncode or re.search(r"\b(?:warning|error):", run.stdout):
        sys.exit(run.stdout)
    if "--verbose" in sys.argv:
        print(run.stdout)
    results = {}
    for match in re.finditer(
        r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        run.stdout, re.MULTILINE,
    ):
        name, raw = match.groups()
        deps = frozenset(item.strip() for item in raw.split(",")) if raw else frozenset()
        if deps - ALLOWED:
            sys.exit(f"Unexpected dependencies for {name}: {sorted(deps - ALLOWED)}")
        results[name] = deps
    if set(names) != set(results):
        sys.exit(f"Missing or unmatched axiom output for {sorted(set(names) ^ set(results))}")
    check_environment(len(sources))
    if sources != snapshot():
        sys.exit("Lean sources changed during the check. Run the audit again.")
    print(f"Checked {len(names)} public theorems across {len(set(names.values()))} modules.")
    for axioms, count in Counter(results.values()).items():
        print(f"{count} with {sorted(axioms)}")


if __name__ == "__main__":
    main()
