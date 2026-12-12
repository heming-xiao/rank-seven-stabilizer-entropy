"""Read the frozen release in place. With a module argument, print numbered source lines."""
import argparse
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require_equal(actual, expected, description):
    if actual != expected:
        raise ValueError(f"Source verification failed for {description}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", help="module name, e.g. Rank7FullLocalUnitaryOrbit")
    parser.add_argument("start", nargs="?", type=int, default=1)
    parser.add_argument("stop", nargs="?", type=int)
    args = parser.parse_args()
    release = Path(__file__).resolve().parent
    outer = release / "rank-seven-reproduction-v5.zip"
    require_equal(digest(outer.read_bytes()),"a87ff4760d23e00effb4dcb89cfee30e3ace87c6e2a246dd2a47ca876da6928b","v3.1 reproduction ZIP")
    with ZipFile(outer) as package, ZipFile(io.BytesIO(package.read("lean-v5.zip"))) as sources:
        if args.module:
            key = "src/" + args.module.replace(".", "/") + ".lean"
            for line_no, line in enumerate(sources.read(key).decode("utf8").splitlines(), 1):
                if args.start <= line_no and (args.stop is None or line_no <= args.stop):
                    print(f"{line_no:5}  {line}")
            return
        for line in package.read("SHA256SUMS.txt").decode("utf8").splitlines():
            expected, name = line.split("  ", 1)
            require_equal(digest(package.read(name)), expected, name)
        for name in ("rank7_submission.tex", "rank7_submission.pdf"):
            if (release / name).exists():
                require_equal(package.read("paper/" + name), (release / name).read_bytes(), name)
        record = json.loads(package.read("audit/independent-final-verification.json"))
        require_equal(digest(package.read("lean-v5.zip")), record["completeCandidateArchiveSHA256"], "Lean archive")
        manifest = sources.read("source-manifest.json")
        require_equal(digest(manifest), record["manifestSHA256"], "manifest")
        modules = json.loads(manifest)["modules"]
        module_paths = {"src/" + mod.replace(".", "/") + ".lean": v for mod, v in modules.items()}
        actual = sorted(name for name in sources.namelist() if name.endswith(".lean"))
        require_equal(actual, sorted(module_paths), "source inventory")
        require_equal(len(actual), record["checkedModuleCount"], "module count")
        for name, entry in module_paths.items():
            require_equal(digest(sources.read(name)), entry["source_sha256"], name)
        log = package.read("audit/Rank7TheoremAudit.log")
        require_equal(digest(log), record["targetLogSHA256"], "axiom log")
        require_equal(log, package.read("audit/reproduction-2026-11-22/Rank7TheoremAudit.log"), "fresh-build axiom log")
        print(f"{len(actual):,} Lean sources match the manifest.")
        print(f"Lean archive SHA-256 {digest(package.read('lean-v5.zip'))}")
        print(f"Identical audit logs SHA-256 {digest(log)}")
        print("All listed release payload hashes match. No compiler was run.")


if __name__ == "__main__":
    main()
