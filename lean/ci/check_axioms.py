"""Check each declaration requested by Audit.lean against the trusted Lean axioms."""
import pathlib
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
audit_path = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else "Audit.lean")
expected = set(re.findall(r"^#print axioms\s+(\S+)", audit_path.read_text(), re.M))
seen = set()
log = pathlib.Path(sys.argv[1]).read_text()
for name, payload in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.S):
    if name not in expected:
        continue
    seen.add(name)
    axioms = {x.strip() for x in payload.split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"{name}: disallowed dependencies {axioms - allowed}")
if not expected or seen != expected:
    raise SystemExit(f"Missing audit declarations: {expected - seen}")
print(f"Verified allowed dependencies of {len(seen)} declarations.")
