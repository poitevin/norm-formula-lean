#!/usr/bin/env python3
"""Report the library's organization without importing Lean or changing build files."""

import json
from pathlib import Path
import re


def imports(path):
    return re.findall(r"^import\s+(\S+)", path.read_text(), re.MULTILINE)


def reachable(roots, graph):
    seen = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        pending.extend(graph.get(module, []))
    return seen


def library_report(package, name):
    sources = {
        ".".join(path.relative_to(package).with_suffix("").parts): path
        for path in sorted((package / name).rglob("*.lean"))
    }
    graph = {module: imports(path) for module, path in sources.items()}
    root_imports = imports(package / f"{name}.lean")
    closure = reachable(root_imports, graph)
    covered = closure & sources.keys()
    lengths = {module: len(path.read_text().splitlines()) for module, path in sources.items()}
    redundant = [
        module for module in root_imports
        if module in reachable([other for other in root_imports if other != module], graph)
    ]
    report = {
        "library_modules": len(sources),
        "library_physical_lines": sum(lengths.values()),
        "internal_import_edges": sum(
            dependency in sources for dependencies in graph.values() for dependency in dependencies
        ),
        "umbrella_direct_imports": len(root_imports),
        "umbrella_redundant_imports": redundant,
        "umbrella_covered_modules": len(covered),
        "umbrella_uncovered_modules": sorted(sources.keys() - covered),
        "largest_module": max(lengths, key=lengths.get),
        "largest_module_lines": max(lengths.values()),
    }
    return report, lengths, closure


def main():
    package = Path(__file__).resolve().parents[1]
    report, lengths, paper = library_report(package, "NormFormula")
    extra, _, _ = library_report(package, "NormFormulaMiscellanea")
    report["miscellanea"] = extra
    report["paper_imports_from_miscellanea"] = sorted(
        name for name in paper
        if name == "NormFormulaMiscellanea" or name.startswith("NormFormulaMiscellanea.")
    )
    report["refactored_groups"] = {}
    for group in ("LocalTypeNIP", "XHilbertBallCoherence", "XHilbertBallDirectedUnion"):
        group_lengths = {
            module: lines for module, lines in lengths.items()
            if module.startswith("NormFormula.ContinuousLogic." + group + ".")
        }
        if group_lengths:
            report["refactored_groups"][group] = {
                "modules": len(group_lengths),
                "physical_lines": sum(group_lengths.values()),
                "largest_module": max(group_lengths, key=group_lengths.get),
                "largest_module_lines": max(group_lengths.values()),
            }
    print(json.dumps(report, indent=2))
    if (report["paper_imports_from_miscellanea"] or report["umbrella_uncovered_modules"]
            or extra["umbrella_uncovered_modules"]):
        raise SystemExit("Check the separation and import coverage of both libraries.")


if __name__ == "__main__":
    main()
