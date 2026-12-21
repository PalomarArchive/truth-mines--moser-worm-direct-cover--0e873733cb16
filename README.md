# Moser's Worm Problem: Mirror-Symmetric Kite `SE(2)` Universal Cover and Chirality Obstruction

Standalone Lean 4.35.0 formalization over Mathlib proving two unconditional results on **Moser's worm problem** (1966) — the minimum area of a planar region that covers every curve of length $1$ (`1`-Lipschitz maps $[0, 1] \to \mathbb{R}^2$) — with explicit separation between **orientation-preserving direct rigid motions** $\mathrm{SE}(2)$ (`DirectCovers`, $\det = 1$, matching `FormalConjectures/Wikipedia/MoserWorm.lean` and Terence Tao's constant `C13a`) and **full Euclidean isometries** $\mathrm{E}(2)$ (`CongruentCovers`, permitting reflections):

1. **Machine-Checked `SE(2)` Universal Cover Upper Bound Below Cited Benchmarks**:
   The explicit mirror-symmetric 4-sided convex kite `symKite` with rational stereographic outward normal slopes $\sigma \in \{-46/17, 46/17, -11/190, 11/190\}$ and support offsets $(0, 0, 4973/10000, 4973/10000)$ is convex, covers every unit-length planar curve under direct rigid motions $\mathrm{SE}(2)$, and has exact planar Lebesgue area
   $$\mathrm{Area}(\mathrm{symKite}) = \frac{6586486847528767067}{25548294529600000000} \approx 0.257805343519.$$
   Hence both the convex (`C13a`) and unrestricted $\mathrm{SE}(2)$ worm cover constants satisfy
   $$\mu^{SE(2)} \le \mu_{\mathrm{conv}}^{SE(2)} \le \frac{6586486847528767067}{25548294529600000000} < \frac{11511821678274125}{44639604443512928} \approx 0.257883595112 < \frac{\pi}{12} \approx 0.2617993878,$$
   lying strictly below Deng's 2026 triangular convex $\mathrm{SE}(2)$ cover (`arXiv:2609.04591`) by $\approx 7.825 \times 10^{-5}$, as well as Panraksa–Wichiramala's convex $\mathrm{SE}(2)$ sector ($\pi/12$, 2021), Ploymaklam–Wichiramala's nonconvex $\mathrm{SE}(2)$ cover ($0.26007$, 2018), Norwood–Poole's nonconvex $\mathrm{SE}(2)$ cover ($0.260437$, 2003), and Wang's convex $\mathrm{SE}(2)$ cover ($0.270911861$, 2006). Priority relative to the full mathematical literature beyond these cited benchmarks is not claimed.

2. **Single-Worm Chirality Obstruction for `kellerQuad` under `SE(2)`**:
   Under full isometries $\mathrm{E}(2)$ (allowing reflections), Ethan Keller (`arXiv:2609.21968`, 2026) constructed an asymmetric 4-sided convex universal cover `kellerQuad` of area $\approx 0.24633224$. Here we prove unconditionally a single-worm obstruction showing that `kellerQuad` **does not belong to `DirectCovers`** (`kellerQuad_not_mem_directCovers`): an explicit rational 3-segment chiral unit curve `chiralWorm` (total length $993/1000 < 1$) is covered by `kellerQuad` under $\mathrm{E}(2)$ (via reflection across the $x$-axis), yet admits no orientation-preserving $\mathrm{SE}(2)$ placement into `kellerQuad` (`reflection_transfer_fails_for_kellerQuad`). Separating the universal cover classes (`CongruentCovers` vs. `DirectCovers`) combines Keller's external $\mathrm{E}(2)$ universality proof (`kellerQuad ∈ CongruentCovers`, which lies outside this Lean formalization) with this machine-checked single-worm $\mathrm{SE}(2)$ obstruction.

All 12 theorems in [`Challenge.lean`](Challenge.lean) are proved unconditionally in [`Solution.lean`](Solution.lean) with **zero external unproved hypotheses**, **zero `sorry`** outside `Challenge.lean`, **zero `native_decide`**, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Context: `SE(2)` vs. `E(2)` Universal Worm Covers

| Cover / Bound | Motion Group | Convexity | Area | Reference |
| --- | --- | --- | --- | --- |
| Classical convex lower bound | $\mathrm{E}(2)$ & $\mathrm{SE}(2)$ | Convex | $\ge 0.232239$ | Khandhawit, Pagonakis & Sriswasdi (2013) |
| Chiral 4-sided convex cover (`kellerQuad`) | **$\mathrm{E}(2)$ only** (fails $\mathrm{SE}(2)$!) | Convex | $\approx 0.24633224$ | Keller (2026, `arXiv:2609.21968`) — **obstructed in $\mathrm{SE}(2)$ here** |
| **Mirror-symmetric kite (`symKite`)** | **$\mathrm{SE}(2)$** (and $\mathrm{E}(2)$) | **Convex** | **$\frac{6586486847528767067}{25548294529600000000} \approx 0.257805343519$** | **This formalization (Lean 4.35.0)** |
| Triangular convex cover | $\mathrm{SE}(2)$ | Convex | $\frac{11511821678274125}{44639604443512928} \approx 0.257883595112$ | Deng (2026, `arXiv:2609.04591`) |
| Nonconvex cover | $\mathrm{SE}(2)$ | Nonconvex | $\approx 0.26007$ | Ploymaklam & Wichiramala (2018) |
| Nonconvex cover | $\mathrm{SE}(2)$ | Nonconvex | $\approx 0.260437$ | Norwood & Poole (2003) |
| Wetzel's circular sector | $\mathrm{SE}(2)$ | Convex | $\pi / 12 \approx 0.2617993878$ | Panraksa & Wichiramala (2021) |
| Convex cover | $\mathrm{SE}(2)$ | Convex | $\approx 0.270911861$ | Wang (2006) |
| Early convex cover | $\mathrm{SE}(2)$ | Convex | $\approx 0.2887$ | Gerriets & Poole (1974) |

Note on `FormalConjectures` parity: `Worms`, `DirectCovers`, and `convexDirectCoverConstant` in [`Challenge.lean`](Challenge.lean) match `Worms`, `WormCovers` (`det = 1`, `SE(2)`), and `convexWormCoverConstant` in `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/MoserWorm.lean`) verbatim.

---

## Headline Theorems (`Challenge.lean` / `comparator.json`)

All declarations live in `namespace MoserWormProblem`:

| Theorem | Statement |
| --- | --- |
| `symKite_convex` | `symKite` is a convex subset of $\mathbb{R}^2$. |
| `symKite_mem_directCovers` | `symKite` covers every unit curve $w \in \mathrm{Worms}$ under direct rigid motions $\mathrm{SE}(2)$. |
| `volume_symKite` | Exact planar Lebesgue area $\mathrm{volume}(\mathrm{symKite}) = \mathrm{ENNReal.ofReal}(6586486847528767067 / 25548294529600000000)$. |
| `convexDirectCoverConstant_le_symKite` | $\mu_{\mathrm{conv}}^{SE(2)} \le \mathrm{ENNReal.ofReal}(6586486847528767067 / 25548294529600000000)$. |
| `directCoverConstant_le_convexDirectCoverConstant` | $\mu^{SE(2)} \le \mu_{\mathrm{conv}}^{SE(2)}$. |
| `convexCongruentCoverConstant_le_convexDirectCoverConstant` | $\mu_{\mathrm{conv}}^{E(2)} \le \mu_{\mathrm{conv}}^{SE(2)}$. |
| `directCoverConstant_le_symKite` | $\mu^{SE(2)} \le \mathrm{ENNReal.ofReal}(6586486847528767067 / 25548294529600000000)$. |
| `convexDirectCoverConstant_lt_deng_bound` | $\mu_{\mathrm{conv}}^{SE(2)} < \mathrm{ENNReal.ofReal}(11511821678274125 / 44639604443512928)$ (improves Deng 2026). |
| `convexDirectCoverConstant_lt_pi_div_twelve` | $\mu_{\mathrm{conv}}^{SE(2)} < \mathrm{ENNReal.ofReal}(\pi / 12)$ (improves Panraksa–Wichiramala 2021). |
| `directCoverConstant_lt_general_record` | $\mu^{SE(2)} < \mathrm{ENNReal.ofReal}(26007 / 100000)$ (improves Ploymaklam–Wichiramala 2018 in $\mathrm{SE}(2)$). |
| `kellerQuad_not_mem_directCovers` | Keller's chiral quadrilateral `kellerQuad` (`arXiv:2609.21968`) is NOT in `DirectCovers` ($\mathrm{SE}(2)$). |
| `reflection_transfer_fails_for_kellerQuad` | `kellerQuad` is convex and measurable, yet admits an explicit unit curve $w \in \mathrm{Worms}$ covered under $\mathrm{E}(2)$ with no $\mathrm{SE}(2)$ covering placement. |

---

## Proof Architecture

| Module | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | Clean, self-contained specification (Mathlib-only imports, shared public definitions, 12 target theorems). |
| [`MoserWormDirectCover/ChallengeDefs.lean`](MoserWormDirectCover/ChallengeDefs.lean) | Exact shared public definitions (`Plane`, `pt`, `Worms`, `DirectCovers`, `CongruentCovers`, cover constants, `halfplanePolygon`, `unitVec`, `symKite`, `kellerQuad`). |
| [`MoserWormDirectCover/Defs.lean`](MoserWormDirectCover/Defs.lean) | Core lemmas on `halfplanePolygon`, `reflectX`, $\det(e) \in \{1, -1\}$, and mirror-symmetry transfer `mirrorSymmetric_directCovers_of_congruentCovers`. |
| [`MoserWormDirectCover/KellerQuadChirality.lean`](MoserWormDirectCover/KellerQuadChirality.lean) | Explicit rational 3-segment chiral worm `chiralWorm` (length $993/1000 < 1$), $\mathrm{E}(2)$ placement into `kellerQuad`, exhaustive 15-arc Weierstrass orientation exclusion under $\mathrm{SE}(2)$, and `kellerQuad_not_mem_directCovers`. |
| [`MoserWormDirectCover/FiniteWitnessAndNormalForm.lean`](MoserWormDirectCover/FiniteWitnessAndNormalForm.lean) | Support function `suppFun`, two-ray conic `escape_criterion`, and Abel-summation / Cauchy–Schwarz `prefix_length_bound`. |
| [`MoserWormDirectCover/NormalFormReduction.lean`](MoserWormDirectCover/NormalFormReduction.lean) | Finite polygonal sampling and sequential compactness of the rigid-motion parameters (using the `1`-Lipschitz bound on the fixed worm and closedness of `symKite`), convex-hull pruning, non-crossing shortest visiting paths, and unconditional `normal_form_contact_reduction`. |
| [`MoserWormDirectCover/SymmetricKiteData.lean`](MoserWormDirectCover/SymmetricKiteData.lean) | Zero-Mathlib pure-kernel `BinTrie` structures, `symKite` contact/orientation/Farkas-row tries (123 directions, 86 orientations, 421 primitive integer rows), and `checkTree` branch-and-partition evaluator. |
| [`MoserWormDirectCover/SymmetricKiteEvaluator.lean`](MoserWormDirectCover/SymmetricKiteEvaluator.lean) | Soundness linking the pure-kernel tries and `checkTree` evaluator to `normal_form_contact_reduction`, proving `symKite_congruentCovers_of_root_branches`. |
| `MoserWormDirectCover/SymmetricKite*Certs.lean` (7 modules) | Pure-kernel `rfl`-checked sparse Farkas branch-and-partition certificate subtrees (**3,367 leaves total**: `UpperWest` 718, `UpperCentral` 603, `UpperEast` 408, `LowerFarWestSouth` 329, `LowerFarWestNorth` 474, `LowerCentral` 199, `LowerEast` 636). |
| [`MoserWormDirectCover/DirectCoverBound.lean`](MoserWormDirectCover/DirectCoverBound.lean) | Root certificate assembly, compactness/unit-segment/`reflectX` proofs, exact Fubini/FTC Lebesgue area `volume_symKite`, and all headline upper-bound and chirality theorems. |
| [`Solution.lean`](Solution.lean) | Palomar Comparator solution entrypoint re-exporting `MoserWormDirectCover`. |

---

## Trust Boundary

* **Kernel & Toolchain**: Lean `v4.35.0` with Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
* **Axioms**: Every theorem in `comparator.json` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
* **Computation**: All 3,367 sparse Farkas certificate leaves and the Weierstrass orientation-exclusion certificate for `kellerQuad` execute strictly inside Lean's kernel via `rfl` / `decide`; `native_decide` is never used.
* **Unconditional Statements**: Zero external unproved hypotheses are assumed in any theorem.

---

## Verification

```bash
# Build Challenge and Solution
lake build Challenge Solution

# Run Palomar Comparator
lake comparator --config=comparator.json
```

---

## References

1. Z. Deng, *Balanced Support Calibrations for Moser's Worm Problem: Exact Certificate and Bound of Triangular Cover*, [arXiv:2609.04591](https://arxiv.org/abs/2609.04591) (2026), doi:[10.48550/arXiv.2609.04591](https://doi.org/10.48550/arXiv.2609.04591).
2. E. Keller, *Improved bounds for universal convex covers of unit arcs*, [arXiv:2609.21968](https://arxiv.org/abs/2609.21968) (2026), doi:[10.48550/arXiv.2609.21968](https://doi.org/10.48550/arXiv.2609.21968).
3. C. Panraksa and W. Wichiramala, *Wetzel's sector covers unit arcs*, Periodica Mathematica Hungarica **82**(2) (2021), 213–222, doi:[10.1007/s10998-020-00354-x](https://doi.org/10.1007/s10998-020-00354-x).
4. N. Ploymaklam and W. Wichiramala, *A smaller cover of the moser's worm problem*, Chiang Mai Journal of Science **45**(6) (2018), 2528–2533.
5. T. Khandhawit, D. Pagonakis, and S. Sriswasdi, *Lower Bound for Convex Hull Area and Universal Cover Problems*, International Journal of Computational Geometry & Applications **23**(3) (2013), 197–212, doi:[10.1142/S0218195913500076](https://doi.org/10.1142/S0218195913500076) ([arXiv:1101.5638](https://arxiv.org/abs/1101.5638)).
6. W. Wang, *An improved upper bound for the worm problem*, Acta Mathematica Sinica (Chinese Series) **49**(4) (2006), 835–846 (MR2264090).
7. R. Norwood and G. Poole, *An Improved Upper Bound for Leo Moser's Worm Problem*, Discrete & Computational Geometry **29**(3) (2003), 409–417, doi:[10.1007/s00454-002-0774-3](https://doi.org/10.1007/s00454-002-0774-3).
8. R. Norwood, G. Poole, and M. Laidacker, *The Worm Problem of Leo Moser*, Discrete & Computational Geometry **7**(2) (1992), 153–162, doi:[10.1007/BF02187832](https://doi.org/10.1007/BF02187832).
9. J. Gerriets and G. Poole, *Convex Regions which Cover Arcs of Constant Length*, The American Mathematical Monthly **81**(1) (1974), 36–41, doi:[10.1080/00029890.1974.11993494](https://doi.org/10.1080/00029890.1974.11993494).
10. G. Poole and J. Gerriets, *Minimum covers for arcs of constant length*, Bulletin of the American Mathematical Society **79**(2) (1973), 462–463, doi:[10.1090/s0002-9904-1973-13215-x](https://doi.org/10.1090/s0002-9904-1973-13215-x).
11. L. Moser, *Poorly formulated unsolved problems of combinatorial geometry*, mimeographed problem list (1966).
