# Dependencies

The toolchain is `leanprover/lean4:v4.35.0`. Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All public transitive dependency revisions are retained exactly in [lake-manifest.json](lake-manifest.json).

| Bundled source | Location and role |
| --- | --- |
| Matrix Bougerol | `vendor/matrixBougerol`, local Lake package providing finite-dimensional Brownian and Itô infrastructure. |
| Laguerre intertwinings | `vendor/laguerrePilot`, local Lake package providing stochastic integrals, localization, moments and supporting analytic results. |
| Cauchy moments | `vendor/cauchyMoments`, local Lake package inherited by Matrix Bougerol. |
| Circular beta ensembles | `vendor/PhaseCorrelations/CBetaE`, Dyson and Selberg evaluations and circular-ensemble lemmas. |
| Orbital beta and random entire functions | `vendor/PhaseCorrelations/OrbitalBeta`, `OrbitalBetaRandomEntire` and `OV`, coherent finite laws and the actual bulk limit. |
| Sine beta DLR | `vendor/PhaseCorrelations/SineBetaDLR`, ordinary law, simplicity, stationarity and reduced Palm convergence. |
| Sine beta moments | `vendor/PhaseCorrelations/SineBetaMom`, phase construction and correlation-density inputs. |
| Integration adapters | Top-level modules in `vendor/PhaseCorrelations`, including `Integrated`, transport the same objects to the BKT interfaces. |

The phase and correlation sources form an in-project Lean library because the integration adapters import the BKT definitions. Their import paths are retained. The three other companion libraries are local Lake dependencies. Public dependencies may be fetched from their fixed public revisions. All companion Lean source needed for the imports is included.

The bundled source includes the established compatibility proofs for Lean 4.35.0. The import inventory and lexical content contracts are in `verification/lean-sources.json`. [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) describes licensing.
