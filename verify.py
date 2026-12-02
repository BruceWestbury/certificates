#!/usr/bin/env python3
"""Build and run the two obstruction certificates with the bundled dependency sources."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LAKE = ["lake", "--no-cache", "--packages=Referee/packages.json"]


def run(args):
    print("+", " ".join(map(str, args)), flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def check_files():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, path = line.split("  ", 1)
        digest = hashlib.sha256()
        with (ROOT / path).open("rb") as file:
            for chunk in iter(lambda: file.read(1024 * 1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch for {path}")
    print("Archive inputs match SHA256SUMS.", flush=True)


def prepare_packages():
    base = ROOT / ".lake/offline"
    base.mkdir(parents=True, exist_ok=True)
    for pkg in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        name = pkg["name"]
        dest = base / name
        if dest.is_dir():
            continue
        with tempfile.TemporaryDirectory(dir=base) as tmp:
            subprocess.run(["tar", "-xzf", ROOT / "vendor" / (name + ".tar.gz"), "-C", tmp],
                           check=True)
            (Path(tmp) / name).rename(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["all", "f4", "e6"], default="all", nargs="?")
    case = parser.parse_args().case
    if not shutil.which("lake") or not shutil.which("tar"):
        raise ValueError("Install Lean/Lake 4.30.0 and tar. See README.md.")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    if not version.startswith("Lean (version 4.30.0,"):
        raise ValueError(f"Expected Lean 4.30.0. Detected {version}")
    print(version, flush=True)
    check_files()
    prepare_packages()
    targets = []
    if case in ("all", "f4"):
        targets.append("Certificates.F4ObstructionClosed")
    if case in ("all", "e6"):
        targets += ["Certificates.E6ObstructionClosed", "e6_cancel", "e6_obstruction"]
    run(LAKE + ["build"] + targets)
    if case in ("all", "f4"):
        run(LAKE + ["env", "lean", "--run", "Referee/F4Run.lean"])
    if case in ("all", "e6"):
        inputs = ["data/e6/sources_0253.json", "data/e6/sources_0254.json"]
        run(LAKE + ["exe", "e6_cancel"] + inputs)
        run(LAKE + ["exe", "e6_obstruction", inputs[0]])
        print("PASS E6: 144*n^2*(n+3)^2*(n+1)*(n-1)*(n-3)^2*(n-6)*(n-9)*(n-15)*(n-27)",
              flush=True)
    if case == "all":
        run(LAKE + ["env", "lean", "Referee/Results.lean"])
    print(f"PASS: {case} verification complete.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed: {error}")
