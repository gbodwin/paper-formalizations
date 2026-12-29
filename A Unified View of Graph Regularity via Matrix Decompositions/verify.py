"""Restore the audited paper layout, verify its original digests, and run the pinned checker."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = "A Unified View of Graph Regularity via Matrix Decompositions"
SOURCE = "1ae28b393ca4a852e19e131f19f38232569c840907a3505c7778a1fffd6920ea"
INNER = "1fad7ee81fc3667b844f4c8c01c6ac71613520a3cf8517298b581fc5e423b003"
OUTER = "bc9de207e0d7f2201260904d98360d2fbef8b868aa37dc1a8f6484581fbce43e"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_manifest(files, expected):
    data = "".join(f"{digest(files[p])}  {p}\n" for p in sorted(files)).encode("utf-8")
    if digest(data) != expected:
        raise RuntimeError("The reconstructed manifest differs from the reviewed release")
    return data


def restore(dest):
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes()
             for p in (ROOT / "src").rglob("*.lean")}
    if len(files) != 808:
        raise RuntimeError("Expected 808 Lean modules")
    files["source.sha256"] = checked_manifest(files, SOURCE)
    for f in ("Closure.lean", "Joint.lean", "Smoke.lean", "SymSmoke.lean",
              "combined.txt", "verify.py"):
        files[f] = (ROOT / "checks" / f).read_bytes()
    files["README.md"] = (ROOT / "checks" / "original-readme.txt").read_bytes()
    files["source-map.csv"] = (ROOT / "source-map.csv").read_bytes()
    files["SHA256SUMS"] = checked_manifest(files, INNER)
    checked_manifest({PAPER + "/" + p: b for p, b in files.items()}, OUTER)
    dest.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    print(f"Restored and authenticated {len(files)} original files", flush=True)


def run(dest, options):
    restore(dest)
    args = ["--inventory"] if options.inventory or options.restore else ["--jobs", str(options.jobs)]
    # Inherit the caller's working directory for relative Lake dependency paths.
    subprocess.run([sys.executable, str(dest / "verify.py"), *args], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--inventory", action="store_true", help="Only check digests and imports")
    modes.add_argument("--restore", type=Path, metavar="DIR",
                       help="Write all original files to a new directory and check inventory")
    options = parser.parse_args()
    if options.restore:
        run(options.restore.resolve(), options)
    else:
        with tempfile.TemporaryDirectory(prefix="unified-") as tmp:
            run(Path(tmp) / PAPER, options)
