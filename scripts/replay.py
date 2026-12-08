"""Recompile the exact K19 transitive private cone; fail closed on unexpected axioms."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

repo = Path(__file__).resolve().parents[1]
src = repo / "Proofs"
out = Path(sys.argv[1]).resolve()
public = Path(sys.argv[2]).resolve()
provenance = json.loads((repo / "verification/source-provenance.json").read_text())
modules = {
    ".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")
}
assert modules.keys() == provenance.keys(), "Proof module inventory changed."
for m, p in modules.items():
    assert hashlib.sha256(p.read_bytes()).hexdigest() == provenance[m]["sha256"], m
public_proof = public / "ElevenTwelfths" / "Unconditional.lean"
expected = (repo / "verification/public-source.sha256").read_text().strip()
assert hashlib.sha256(public_proof.read_bytes()).hexdigest() == expected, "Public proof source changed."

seen = set()
pending = set()
audits = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}

def replay(module):
    if module in seen or module not in modules:
        return
    if module in pending:
        raise SystemExit(f"Private import cycle: {module}")
    pending.add(module)
    path = modules[module]
    for line in path.read_text().splitlines():
        imp = re.match(r"(?:public )?import\s+([^\-]+)", line)
        if imp:
            for dep in imp[1].split():
                if dep not in modules and not dep.startswith("Mathlib.") and dep != "ElevenTwelfths.Unconditional":
                    raise SystemExit(f"Undeclared external dependency: {dep}")
                replay(dep)
    result = out.joinpath(*module.split(".")).with_suffix(".olean")
    result.parent.mkdir(parents=True, exist_ok=True)
    job = subprocess.run(
        ["lean", f"--root={src}", "-o", str(result), str(path)],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(f"=== {module} ===", flush=True)
    print(job.stdout, end="", flush=True)
    if job.returncode or re.search(r"\b(error:|sorryAx|sorry|admit)\b", job.stdout):
        raise SystemExit(f"Rejected proof module: {module}")
    for name, deps in re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]",
                                 job.stdout, re.MULTILINE | re.DOTALL):
        dependencies = set(re.findall(r"[\w.]+", deps))
        if dependencies - allowed:
            raise SystemExit(f"Unexpected axiom: {name}: {dependencies - allowed}")
        audits[name] = sorted(dependencies)
    seen.add(module)
    pending.remove(module)

for target in ("CheckUniformExternal", "K19PublicZeroFreeCandidate"):
    replay(target)
assert seen == modules.keys(), "Some private sources were not replayed."
for name in (
    "uniform_eleven_twelfths_smoke",
    "ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths",
    "NexusFormalisation.Jalon6.published_conjecture19_from_external_zero_free",
):
    assert name in audits, f"Missing mandatory axiom audit: {name}"
print(f"Verified {len(seen)} private modules and {len(audits)} distinct axiom checks.", flush=True)
(out / "axiom-audit.json").write_text(json.dumps(audits, indent=2) + "\n")
