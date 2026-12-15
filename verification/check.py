"""Check the 37 declarations after building the pinned sources. Run via lake env."""
from __future__ import annotations

from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
PIN = "d39e85b975dc80da6053871289b00781d0e7ae39"
TOOL = "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def output(*args, cwd=ROOT, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env).decode("utf-8").strip()


def sources():
    require((ROOT / "Proof/Penrose.lean").is_file(), "Start in the proof repository root.")
    require(TOOL in output("lean", "--version"), "Use the Lean release pinned by lean-toolchain.")
    require(os.environ.get("LEAN_PATH"), "Start with lake env python3 verification/check.py.")
    diff = output("git", "diff", "--name-only", PIN, "--", ".", ":(exclude)verification/**")
    require(not diff, "The working sources differ from the proof commit.\n" + diff)
    stray = output("git", "ls-files", "--others", "--", "Proof/")
    require(not stray, "Unexpected files under Proof/.\n" + stray)
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in packages["packages"]:
        directory = ROOT / packages["packagesDir"] / pkg["name"]
        head = output("git", "rev-parse", "HEAD", cwd=directory)
        require(head == pkg["rev"], "Dependency revision changed for " + pkg["name"])
        require(not output("git", "status", "--porcelain", "-uno", cwd=directory),
                "Tracked dependency changes in " + pkg["name"])
    print("Lean version, proof sources and dependency revisions match.", flush=True)


def check():
    sources()
    spec = json.loads((HERE / "targets.json").read_text(encoding="utf-8"))
    require(spec["commit"] == PIN and set(spec["allowed_axioms"]) == AXIOMS,
            "Unexpected target configuration.")
    expected = [t["declaration"] for t in spec["targets"]]
    require(len(expected) == len(set(expected)) == 37, "Unexpected target count.")
    modules = {"JSPPenrose." + src.stem: src for src in (HERE / "harness").glob("*.lean")}
    require(len(modules) == 12, "Expected 12 supplemental modules.")
    graph = {}
    for name, src in modules.items():
        text = src.read_text(encoding="utf-8")
        imports = set(re.findall(r"^(?:public )?import\s+(\S+)", text, re.M))
        graph[name] = set(modules).intersection(imports)
    build = ROOT / ".lake/build/lib/lean/JSPPenrose"
    require((build / "KruskalAngular.olean").is_file(), "Run lake build first.")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="penrose-check-") as directory:
        out = Path(directory)
        (out / "JSPPenrose").mkdir()
        # Lean resolves the JSPPenrose prefix in a single directory. Expose the
        # original objects there too. All supplemental outputs have fresh names.
        for obj in build.glob("*.olean*"):
            if not obj.is_file() or obj.name.endswith((".hash", ".trace")):
                continue
            require("JSPPenrose." + obj.name.split(".")[0] not in modules,
                    "An audit module already exists in the project build.")
            link = out / "JSPPenrose" / obj.name
            try:
                os.link(obj, link)
            except OSError:
                shutil.copyfile(obj, link)
        env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
        for module in TopologicalSorter(graph).static_order():
            src = modules[module]
            target = out / "JSPPenrose" / src.name
            target.write_bytes(src.read_bytes())
            print("Checking", module, flush=True)
            subprocess.run(["lean", "-R", str(out), "-o", str(target.with_suffix(".olean")),
                            str(target)], env=env, check=True)
        report = output("lean", str(HERE / "Check.lean"), env=env)
        print(report)
        results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
        require([name for name, _ in results] == expected, "A declaration is missing or out of order.")
        for name, values in results:
            require({s.strip() for s in values.split(",")} == AXIOMS, "Unexpected axioms in " + name)
    print("37/37 declarations use the expected three axioms.")


if __name__ == "__main__":
    check()
