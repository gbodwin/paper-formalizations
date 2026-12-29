"""Check the pins and index, then expose read-only cached mathlib objects."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

packages, build = map(Path, sys.argv[1:])
paper = Path(__file__).resolve().parents[1]
if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.34.0":
    sys.exit("Unexpected toolchain")
lock = Path("lake-manifest.json").read_bytes()
if hashlib.sha256(lock).hexdigest() != "615d78a994009475b0e34cd0cd67325b2d863ae37e9f42d8ded7f9d575bf4b2f":
    sys.exit("Unexpected lockfile")
pins = json.loads(lock)["packages"]
for package in pins:
    cwd = packages / package["name"]

    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=cwd, text=True).strip()

    head = git("rev-parse", "HEAD")
    if head != package["rev"] or git("status", "--porcelain", "--untracked-files=no"):
        sys.exit(f"{cwd} differs from its pin")
    if git("ls-files", "--others", "--exclude-standard", "--", "*.lean"):
        sys.exit(f"Unexpected untracked Lean sources in {cwd}")
    if package["name"] == "mathlib" and not (cwd / ".lake/build/lib/lean").is_dir():
        sys.exit(f"Missing dependency objects for {cwd}")
    print(package["name"], head)
(build / "packages").write_text("".join(p["name"] + "\n" for p in pins))

index = (paper / "ShortcutComm.lean").read_text().splitlines()
if not index or not all(re.fullmatch(r"import ShortcutComm\.\w+", s) for s in index):
    sys.exit("Expected an import-only index")
files = sorted((paper / "ShortcutComm").rglob("*.lean"))
if sorted(index) != sorted(f"import ShortcutComm.{s.stem}" for s in files):
    sys.exit("The source files and index do not agree")
seen = set()
for s in index:
    module = s.split()[1]
    source = (paper / (module.replace(".", "/") + ".lean")).read_text()
    deps = set(re.findall(r"^import (ShortcutComm\.\w+)$", source, re.M))
    if deps - seen:
        sys.exit(f"Index order error in {module}")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|set_option|run_elab|run_cmd|run_tac|macro|elab)\b", source):
        sys.exit(f"Unsupported proof or environment command in {module}")
    seen.add(module)
print("Checking", len(seen), "modules")

# Lean resolves the package root once. For incomplete caches, symlink
# existing files into the new directory before filling in missing imports.
lib = packages / "mathlib/.lake/build/lib/lean/Mathlib"
missing = ["Data/Nat/NthRoot/Defs", "Analysis/SpecialFunctions/Pow/Complex",
           "Analysis/SpecialFunctions/Pow/Real"]
if any(not (lib / (n + ".olean")).exists() for n in missing):
    for src in lib.rglob("*"):
        if src.is_file() and src.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")):
            link = build / "deps/Mathlib" / src.relative_to(lib)
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(src)
