module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Challenge: Moser's Worm Problem — Mirror-Symmetric Kite `SE(2)` Cover and Chirality Obstruction

This file specifies the public definitions and 12 target theorems for the standalone Lean 4
formalization of universal covers for unit-length planar curves (Moser's worm problem, 1966)
under direct rigid motions `SE(2)` (`DirectCovers`, `det = 1`, no reflections) and full Euclidean
isometries `E(2)` (`CongruentCovers`).

Core definitions (`Worms`, `DirectCovers`, `convexDirectCoverConstant`) match
`FormalConjectures/Wikipedia/MoserWorm.lean` verbatim (`det = 1`, `SE(2)` orientation-preserving
rigid motions; Terence Tao's constant `C13a`).

Headline results:
* `symKite_convex`, `symKite_mem_directCovers`, `volume_symKite`: the explicit mirror-symmetric
  4-sided convex kite `symKite` is a universal `SE(2)` worm cover of exact planar Lebesgue area
  `6586486847528767067 / 25548294529600000000 ≈ 0.257805343519`.
* `convexDirectCoverConstant_le_symKite`, `directCoverConstant_le_symKite`: upper bounds on both
  the convex (`C13a`) and unrestricted `SE(2)` universal worm cover constants.
* `convexDirectCoverConstant_lt_deng_bound`, `convexDirectCoverConstant_lt_pi_div_twelve`,
  `directCoverConstant_lt_general_record`: strict improvements over Deng (2026,
  `11511821678274125 / 44639604443512928 ≈ 0.257883595112`), Panraksa–Wichiramala (2021, `π / 12`),
  and Ploymaklam–Wichiramala (2018, `0.26007`).
* `kellerQuad_not_mem_directCovers`, `reflection_transfer_fails_for_kellerQuad`: chirality
  obstruction proving that Ethan Keller's asymmetric convex `E(2)` quadrilateral (`arXiv:2609.21968`,
  area `≈ 0.24633224`) fails to belong to `DirectCovers` (`SE(2)`), witnessed by an explicit
  unit-length curve covered under `E(2)` but not under `SE(2)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace MoserWormProblem

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

/-- Unit curves of length at most 1, formalized as ranges of 1-Lipschitz maps `[0, 1] → ℝ²`. -/
def Worms : Set (Set Plane) :=
  {s | ∃ f : Set.Icc (0 : ℝ) 1 → Plane, LipschitzWith 1 f ∧ Set.range f = s}

/-- Sets covering every unit curve under direct rigid motions `SE(2)` (`det = 1`, no reflections). -/
def DirectCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' X}

/-- Sets covering every unit curve under general isometries `E(2)` (rotations, translations, reflections). -/
def CongruentCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    w ⊆ (fun x => e x + v) '' X}

/-- Infimal area of a convex direct rigid-motion (`SE(2)`) universal worm cover (Tao's constant `C13a`). -/
noncomputable def convexDirectCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, Convex ℝ X ∧ volume X = v}

/-- Infimal area of a (not necessarily convex) direct rigid-motion (`SE(2)`) universal worm cover. -/
noncomputable def directCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, volume X = v}

/-- Infimal area of a convex full-isometry (`E(2)`) universal worm cover. -/
noncomputable def convexCongruentCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ CongruentCovers, Convex ℝ X ∧ volume X = v}

/-- Convex polygon defined as a finite intersection of closed half-planes `{x | ⟪n_i, x⟫ ≤ h_i}`. -/
def halfplanePolygon {k : ℕ} (normals : Fin k → Plane) (offsets : Fin k → ℝ) : Set Plane :=
  {x | ∀ i : Fin k, inner ℝ (normals i) x ≤ offsets i}

/-- Rational Weierstrass unit vector `n(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`. -/
def unitVec (t : ℝ) : Plane :=
  pt ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))

/-- Outward unit normal vectors of the mirror-symmetric kite `symKite`, corresponding to
rational stereographic slopes `σ ∈ {-46/17, 46/17, -11/190, 11/190}`. -/
def symKiteNormals : Fin 4 → Plane
  | ⟨0, _⟩ => pt (-1827 / 2405) (-1564 / 2405)
  | ⟨1, _⟩ => pt (-1827 / 2405) (1564 / 2405)
  | ⟨2, _⟩ => pt (35979 / 36221) (-4180 / 36221)
  | ⟨3, _⟩ => pt (35979 / 36221) (4180 / 36221)

/-- Support offsets of `symKite`. -/
def symKiteOffsets : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 4973 / 10000
  | ⟨3, _⟩ => 4973 / 10000

/-- The mirror-symmetric 4-sided convex kite `symKite ⊆ ℝ²`. -/
def symKite : Set Plane :=
  halfplanePolygon symKiteNormals symKiteOffsets

/-- Side normal parameters of Keller's quadrilateral (`arXiv:2609.21968`). -/
def kellerSigmas : Fin 4 → ℚ
  | 0 => -631 / 58
  | 1 => -1
  | 2 => 7 / 16
  | 3 => 37 / 56

/-- Outward unit normals of Keller's quadrilateral. -/
def kellerNormals (i : Fin 4) : Plane := unitVec (kellerSigmas i : ℝ)

/-- Half-plane offsets of Keller's quadrilateral. -/
def kellerOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 130783 / 250000
  | 3 => 446199 / 1000000

/-- Keller's asymmetric quadrilateral (`arXiv:2609.21968`). -/
def kellerQuad : Set Plane := halfplanePolygon kellerNormals kellerOffsets

/-- The mirror-symmetric kite `symKite` is convex. -/
theorem symKite_convex : Convex ℝ symKite := by
  sorry

/-- `symKite` is a universal direct rigid-motion (`SE(2)`) worm cover. -/
theorem symKite_mem_directCovers : symKite ∈ DirectCovers := by
  sorry

/-- Exact planar Lebesgue area of `symKite`:
`volume symKite = ENNReal.ofReal (6586486847528767067 / 25548294529600000000)`. -/
theorem volume_symKite :
    volume symKite = ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

/-- Upper bound on the convex direct rigid-motion (`SE(2)`) worm cover constant (`C13a`):
`convexDirectCoverConstant ≤ 6586486847528767067 / 25548294529600000000 ≈ 0.257805343519`. -/
theorem convexDirectCoverConstant_le_symKite :
    convexDirectCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

/-- General (not necessarily convex) direct cover constant is bounded above by the convex constant. -/
theorem directCoverConstant_le_convexDirectCoverConstant :
    directCoverConstant ≤ convexDirectCoverConstant := by
  sorry

/-- Convex full-isometry (`E(2)`) cover constant is bounded above by the convex direct (`SE(2)`)
cover constant. -/
theorem convexCongruentCoverConstant_le_convexDirectCoverConstant :
    convexCongruentCoverConstant ≤ convexDirectCoverConstant := by
  sorry

/-- Upper bound on the general (not necessarily convex) direct rigid-motion (`SE(2)`) worm cover
constant: `directCoverConstant ≤ 6586486847528767067 / 25548294529600000000`. -/
theorem directCoverConstant_le_symKite :
    directCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

/-- Strict improvement over Deng's 2026 `SE(2)` convex universal cover upper bound
`11511821678274125 / 44639604443512928 ≈ 0.257883595112` (`arXiv:2609.04591`). -/
theorem convexDirectCoverConstant_lt_deng_bound :
    convexDirectCoverConstant <
      ENNReal.ofReal (11511821678274125 / 44639604443512928) := by
  sorry

/-- Strict improvement over the `SE(2)` convex sector bound
`π / 12 ≈ 0.2617993878` (Panraksa and Wichiramala 2021). -/
theorem convexDirectCoverConstant_lt_pi_div_twelve :
    convexDirectCoverConstant < ENNReal.ofReal (Real.pi / 12) := by
  sorry

/-- Comparison with the nonconvex cover of area `0.26007` constructed by
Ploymaklam and Wichiramala (2018). -/
theorem directCoverConstant_lt_general_record :
    directCoverConstant < ENNReal.ofReal (26007 / 100000) := by
  sorry

/-- Keller's quadrilateral is NOT a direct rigid-motion (`SE(2)`) universal worm cover. -/
theorem kellerQuad_not_mem_directCovers : kellerQuad ∉ DirectCovers := by
  sorry

/-- Failure of reflection transfer from `E(2)` to `SE(2)`: Keller's chiral convex quadrilateral
`kellerQuad` fails to belong to `DirectCovers` (`SE(2)`), witnessed by an explicit unit curve
`w ∈ Worms` covered by `kellerQuad` under `E(2)` that admits no direct rigid-motion placement
into `kellerQuad`. -/
theorem reflection_transfer_fails_for_kellerQuad :
    Convex ℝ kellerQuad ∧ MeasurableSet kellerQuad ∧ kellerQuad ∉ DirectCovers ∧
      ∃ w ∈ Worms,
        (∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), w ⊆ (fun x => e x + v) '' kellerQuad) ∧
        ¬∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
          e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' kellerQuad := by
  sorry

end MoserWormProblem
