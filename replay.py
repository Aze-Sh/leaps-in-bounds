"""Serial, resumable replay of a selected set of Lean matrix theorems.

Use 'lake env python3 replay.py' from a fresh extraction after 'lake update'
and 'lake exe cache get'. See README.md for command-line options.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def audit():
    names = set()
    for line in Path("SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, rel = line.split("  ", 1)
        path = ROOT / rel
        if not path.is_file() or sha256(path) != digest:
            sys.exit("Missing or changed file: " + rel)
        names.add(rel)
    actual={p.name for p in ROOT.glob("*.lean")}
    actual.update(p.relative_to(ROOT).as_posix() for p in (ROOT/'LeapsInBounds').rglob('*.lean'))
    if actual != {n for n in names if n.endswith(".lean")}:
        sys.exit("Unexpected or missing Lean source file")
    return len(names)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("orders", type=int, nargs="*", help="orders to compile (default: all supplied)")
    parser.add_argument("--resume", action="store_true", help="reuse only your own matching local builds")
    parser.add_argument("--audit-only", action="store_true", help="check file hashes without starting Lean")
    args = parser.parse_args()
    count = audit()
    print("Verified", count, "file digests")
    meta = json.loads(Path("proofs.json").read_text(encoding="utf-8"))
    orders = args.orders or list(map(int, meta["theorems"]))
    needed = set()
    def add(m):
        if m in needed:
            return
        needed.add(m)
        for b in meta["imports"][m]:
            add(b)
    for n in orders:
        if str(n) not in meta["theorems"]:
            sys.exit(f"Order {n} is not included in this archive")
        add(meta["theorems"][str(n)]["module"])
    modules = [m for m in Path("modules.txt").read_text().split() if m in needed]
    if len(modules) != len(needed):
        sys.exit("Module list does not match the dependency closure")
    print("Selected", len(modules), "modules for orders", orders)
    if args.audit_only:
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.31.0," not in version:
        sys.exit("This replay requires Lean 4.31.0")
    dest = ROOT / "build"
    logs = dest / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(dest) + os.pathsep + os.environ.get("LEAN_PATH", "")
    replay_id = sha256(ROOT / "SHA256SUMS") + "\n" + version + "\n"
    stamp = dest / "run-id"
    matching = args.resume and stamp.exists() and stamp.read_text(encoding="utf-8") == replay_id
    stamp.write_text(replay_id, encoding="utf-8")
    changed = set()
    for index, m in enumerate(modules, 1):
        obj = dest / (m + ".olean")
        log = logs / (m + ".txt")
        receipt = logs / (m + ".done")
        if (matching and obj.is_file() and log.is_file() and receipt.is_file()
                and not changed.intersection(meta["imports"][m])
                and receipt.read_text().strip() == sha256(obj) + " " + sha256(log)):
            continue
        start = time.monotonic()
        changed.add(m)
        print(f"[{index}/{len(modules)}] {m}", end=" ", flush=True)
        cmd = ["lean", "-j1", "-s131072", "-o", str(obj), m + ".lean"]
        with log.open("wb") as fp:
            result = subprocess.run(cmd, stdout=fp, stderr=subprocess.STDOUT)
        out = log.read_text(encoding="utf-8", errors="replace")
        if result.returncode or "sorryAx" in out or "uses 'sorry'" in out:
            print(out[-1800:])
            sys.exit("Failed. Inspect " + str(log))
        print(f"{time.monotonic() - start:.2f}s", flush=True)
        receipt.write_text(sha256(obj) + " " + sha256(log) + "\n")
    for n in orders:
        target = meta["theorems"][str(n)]
        out = (logs / (target["module"] + ".txt")).read_text(encoding="utf-8")
        name = target["name"]
        found = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]", out)
        if not found or set(x.strip() for x in found.group(1).split(",")) != {
            "propext", "Classical.choice", "Quot.sound"
        }:
            sys.exit("Unexpected final axiom report for " + name)
        print(name, "checked, upper bound", target["upper"], "axioms", found.group(1))

if __name__ == "__main__":
    main()
