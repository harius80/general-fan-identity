"""Check source integrity and the completed Lean kernel dependency audit.

Lean proves the mathematical statements. This script checks the recorded
revision, full theorem-audit coverage, and permitted kernel dependencies.
"""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
manifest = json.loads((root / "certificate-manifest.json").read_text())
assert manifest["status"] == "complete"
for relative, digest in manifest["source_sha256"].items():
    assert hashlib.sha256((root / relative).read_bytes()).hexdigest() == digest, relative

expected_sources = {p for p in manifest["source_sha256"] if p.endswith(".lean")}
actual_sources = {str(p.relative_to(root)) for p in (root / "FanIdentity").rglob("*.lean")}
actual_sources |= {"FanIdentity.lean", "AxiomAudit.lean", "TheoremStatements.lean"}
assert actual_sources == expected_sources, (actual_sources - expected_sources, expected_sources - actual_sources)

report = (root / "verification-axioms.txt").read_text()
assert "error:" not in report and "sorryAx" not in report, report
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report, re.S)
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for name, axiom_text in entries:
    axioms = {a.strip() for a in axiom_text.split(",") if a.strip()}
    assert axioms <= allowed, (name, axioms)
    seen.add(name)
seen.update(re.findall(r"'([^']+)' does not depend on any axioms", report))
assert seen == set(manifest["theorems"]), (set(manifest["theorems"]) - seen, seen - set(manifest["theorems"]))
assert set(manifest["principal_theorems"]) <= seen
for name in ("verification-build.txt", "verification-statements.txt"):
    text = (root / name).read_text()
    assert "error:" not in text and "declaration uses 'sorry'" not in text, name
assert "Build completed successfully" in (root / "verification-build.txt").read_text()
print(f"PASS: {len(seen)} theorem audits; all source hashes match; only standard Lean axioms.")
print("Scope: complete arbitrary-fan identity, full recurrence extension, and translated targets.")
