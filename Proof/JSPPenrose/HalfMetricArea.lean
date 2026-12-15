import JSPPenrose.CollarAreaComparison
import JSPPenrose.PreparedMinimalHalf

/-! Transfer of the area radius through compression and the physical metric. No mass inequality is used in these estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

variable [T2Space M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
  {r₁ r₂ rate ε η : ℝ} {S : ClosedSurface M}

variable [T2Space N] {D' : SmoothInitialData M} {f' : M → N} {C : ℝ≥0}

theorem IntrinsicComparison.half_radius (h : IntrinsicComparison data D' J c b rate ε η)
    (hΩ : SmoothHalf J Ω S c) :
    penroseAreaRadius (halfArea data Ω) ≤
      Real.exp (2*ε) * penroseAreaRadius (halfArea D' Ω) := by
  rw [← radius_mul_sq (Real.exp_pos _).le]
  apply penroseAreaRadius_mono
  refine minimumEnclosingArea_comparison (original:={T | HalfCut Ω T})
    (modified:={T | HalfCut Ω T}) (originalArea:=fun T => T.realArea data)
    (modifiedArea:=fun T => T.realArea D') (by positivity)
    (fun T _ => T.realArea_nonneg _) ⟨_,halfCut_seam hΩ.isOpen hΩ.boundary⟩ ?_
  intro T ht
  refine ⟨T,ht,?_⟩
  refine le_trans (b:=Real.exp (2*ε)^2 * (Real.exp (-4*ε)*T.realArea data)) ?_
    (mul_le_mul_of_nonneg_left (h.area T) (sq_nonneg _))
  rw [← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  rw [show 2*(2*ε) + -(4*ε) = 0 by ring,Real.exp_zero,one_mul]

theorem Compression.comparison (hc : Compression data base Ω f' C)
    (h : IntrinsicComparison data D' J c b rate ε η)
    (hΩ : SmoothHalf J Ω S c) :
    penroseAreaRadius base.minimumSmoothEnclosingArea ≤
      (C:ℝ) * (Real.exp (2*ε) * penroseAreaRadius (halfArea D' Ω)) :=
  (hc.radius hΩ.isOpen hΩ.boundary).trans
    (mul_le_mul_of_nonneg_left (h.half_radius hΩ) C.property)

end JSPPenrose.FixedProfileJet.ExhaustionData
