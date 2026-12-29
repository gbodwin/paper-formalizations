"""Verify the compact source tree and reconstruct the reviewed CP90 tree offline."""
import argparse, base64, hashlib, json, lzma, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "evidence" / "packed"
INDEX = "b522b0479e2b25740e9cb59aaf6488e87b651b4ff97effa9e84d1ccbb4eb946f"
CP90 = "fe811f301ef2ba65fffaebd1c2243269834040f1c1c8023dd0bf2afe793c6d7f"
PACKED = {"proofs.csv", "evidence/project-dependencies.tsv", "SHA256SUMS",
          "verify.py", "README.md"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def manifest(data):
    out = {}
    for line in data.decode("utf-8").splitlines():
        digest, path = line.split("  ", 1)
        require(path not in out and not Path(path).is_absolute()
                and ".." not in Path(path).parts, path)
        out[path] = digest
    return out

def read_local(path):
    f = ROOT / path
    require(f.is_file() and not f.is_symlink() and ROOT in f.resolve().parents, path)
    return f.read_bytes()

def reconstruct(dest):
    current = manifest(read_local("SHA256SUMS"))
    for name, digest in current.items():
        require(sha(read_local(name)) == digest, name)
    index = (DATA / "index.json").read_bytes()
    require(sha(index) == INDEX, "packed index")
    entries = json.loads(index)
    require(set(entries) == PACKED, "evidence paths")
    decoded = {}
    for name, item in entries.items():
        parts = []
        for part in item["parts"]:
            require(Path(part).name == part, part)
            parts.append((DATA / part).read_bytes().replace(b"\n", b""))
        data = lzma.decompress(base64.b64decode(b"".join(parts), validate=True))
        require(sha(data) == item["sha256"] and len(data) == item["bytes"], name)
        decoded[name] = data
    require(sha(decoded["SHA256SUMS"]) == CP90, "CP90 manifest")
    original = manifest(decoded["SHA256SUMS"])
    require(len(original) == 812, "original file count")
    original["SHA256SUMS"] = CP90
    for name, digest in original.items():
        data = decoded[name] if name in decoded else read_local(name)
        require(sha(data) == digest, name)
        target = dest / name
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)
    for lib in ("Spanning", "Review87", "Review89"):
        require({p.relative_to(ROOT).as_posix() for p in (ROOT / lib).glob("*.lean")}
                == {path for path in original if path.startswith(lib + "/")}, lib)
    subprocess.run([sys.executable, "-B", "verify.py"], cwd=dest, check=True)
    print("Verified 813 reconstructed CP90 files, including the original proof and dependency tables.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--restore", type=Path, help="also save CP90 to a new directory")
    args = parser.parse_args()
    if args.restore and args.restore.exists():
        parser.error("choose a new directory")
    with tempfile.TemporaryDirectory() as tmp:
        reconstruct(Path(tmp))
        if args.restore:
            shutil.copytree(tmp, args.restore)
            print("Restored", args.restore)

