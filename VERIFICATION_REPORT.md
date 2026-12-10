# Verification report

The historical verification below was performed on 5 December 2026 using Lean 4.35.0, Mathlib at the revision in this package, and the corresponding companion source before bundling. Executable-token comparisons bind the mathematical source, definitions, proof bodies and comparator signatures to this snapshot. The Lake path arrangement and script entry points were adapted for source distribution. The fresh-checkout compilation of that arrangement is recorded below. The comparator results remain the historical results listed here.

| Historical check | Result and scope |
| --- | --- |
| Main comparator | Exit 0 for the law, stationarity, continuous density and Theorem 1.1. The comparator accepted statement agreement, the axiom allowlist and Lean default kernel replay of the closed export. |
| Fourier comparator | Exit 0 for both Proposition 3.3 targets. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron accepted. |
| Phase comparator | Exit 0 for Lemma 3.1 at the explicit phase-entrance interface. All six named kernels accepted. |
| Continuation comparator | Exit 0 for Lemma 4.1 and Proposition 4.2 at their explicit input interfaces. All six named kernels accepted. |
| Separate solution axiom audits | All nine solution exports used only `propext`, `Classical.choice` and `Quot.sound`. |
| Ordinary kernel replay | Passed separately for each of the four compiled solution modules with imports loaded. |
| Ordinary project build | Exit 0, 4,446 Lake jobs. The Main solution build completed 5,756 jobs including the integrated companion proof closure. |
| Additional Main kernels | Con-ron accepted 93,011 declarations in verified mode and nanoda accepted the same solution export. The subsequent duplicate Lean default replay was stopped after these two acceptances. That follow-up invocation exited 1 and logged process status 143. It has no completed combined comparator verdict. |
| Unsuccessful launch/export checks | Earlier invocations stopped at namespace setup or read-only filesystem errors before comparison. They have no accepted comparator verdict. |

The historical Main build emitted 152 lint and deprecation warnings in companion moment source and the expected four challenge-placeholder warnings. The other suites reported their expected challenge placeholders. Solutions had no proof-hole or unpermitted-axiom reports.

## Evidence files

The files under `verification/evidence/` are excerpts of historical logs. They retain build completion messages, kernel verdicts, theorem axiom reports and ordinary replay lines. Path-bearing traces, compiler warning details and environment/process records were omitted. Each excerpt has its own SHA-256 and the unabridged input log's SHA-256 recorded in [index.json](verification/evidence/index.json). The original unabridged evidence is preserved separately. The unsuccessful follow-up retains both independent acceptances and the interrupted default-kernel status.

## Source checks on 6 December 2026

The checks performed on 6 December 2026 are lexical source-preservation comparisons, static import and dependency resolution, file and hash inventory checks, documentation-link checks, commentary/privacy scans, comparator interface and evidence-consistency checks, shell syntax checks and ZIP inventory verification. They establish the recorded content and dependency arrangement. The packaged Lake configuration, new consumer and relocated wrappers have not been elaborated or built in this check.

The exact source inventory and executable-token contracts appear in `verification/lean-sources.json`. All existing mathematical Lean files preserve their executable token streams. The sole additional Lean file is the exact-type and axiom consumer `verification/Check.lean`. The snapshot content hash is recorded in `verification/source.json`.


## Fresh-checkout compilation on 10 December 2026

The tested source commit is `3f71c7aa41d572f2cc6bc0a9761f7fb23d9acbbb`.
It was fetched from this repository into a new isolated checkout. Before compilation
the checkout had no project build artifacts and no prebuilt artifacts under
`vendor/`. All required companion source came from the repository. Public
dependencies were fetched at the unchanged manifest revisions. Their source
revisions were checked, and existing public dependency artifacts at those same
revisions were used as a standard dependency cache.

The environment was Debian GNU/Linux 13, x86-64 Linux 6.18.64, with Lean 4.35.0
at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, a four-CPU affinity and
a 16 GiB memory limit. The command was `bash scripts/verify.sh`, run from
12:47:51 to 13:12:09 UTC. It returned exit 0.

| Check | Result |
| --- | --- |
| Distributed-source inventory and lexical contracts | Passed before and after compilation. |
| `lake build` | Exit 0, 5,814 Lake jobs. All 238 BKT library modules and the integrated theorem dependency closure compiled freshly. |
| Four `Comparator.*.Solution` module builds | All exited 0. These commands compile the existing solutions. |
| `lake env lean verification/Check.lean` | Exit 0. Full-type consumers for the main and combined production results elaborated. |
| Final axiom-log check | All eleven required declarations use only `propext`, `Classical.choice` and `Quot.sound`. |

The default build emitted 152 lint and deprecation warnings in the bundled
moment source. Lake repeated those diagnostics when building the Main solution
module. The other solution modules and final axiom consumer emitted no warnings.
There were no compilation errors or proof-hole diagnostics in the successful run.

The first cache command failed because its default cache location was read-only.
A retry using a writable cache encountered repeated HTTP proxy 403 errors and
was stopped with status 143. Compilation then used the isolated public dependency
cache described above. The initial source-check invocation also exposed a
packaging-checker defect. Its TOML scan descended into downloaded dependencies
under `.lake`. The tested commit restricts that scan to distributed source
files, excluding `.lake`, `.git` and `__pycache__`. The file-hash inventory
was refreshed. Every mathematical Lean file, toolchain/dependency pin, Lake
configuration and comparator configuration is identical to the reviewed package.

[Results and source-log hashes](verification/evidence/clean-build-2026-12-10/results.json)
record the commands, statuses, environment and setup qualifications.
[Build excerpt](verification/evidence/clean-build-2026-12-10/build.log) and
[axiom reports](verification/evidence/clean-build-2026-12-10/axioms.log) provide
the compilation and consumer evidence. Excerpts omit warning details and local
paths, with original log hashes retained in the results record.

This run adds compilation and axiom evidence for the packaged source. It did
not run Comparator, standalone proof-export/kernel replay or independent kernels.
The conditional interfaces, historical verification outcomes and mathematical
coverage limitations above and in `CORRESPONDENCE.md` continue to apply.
