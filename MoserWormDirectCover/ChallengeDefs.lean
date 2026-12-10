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
# Shared Public Definitions for Moser's Worm Problem

This module contains the exact public definitions shared with `Challenge.lean`:
`Plane`, `pt`, `Worms`, `DirectCovers`, `CongruentCovers`, `convexDirectCoverConstant`,
`directCoverConstant`, `convexCongruentCoverConstant`, `halfplanePolygon`, `unitVec`,
`symKiteNormals`, `symKiteOffsets`, `symKite`, `kellerSigmas`, `kellerNormals`,
`kellerOffsets`, and `kellerQuad`.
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

end MoserWormProblem
