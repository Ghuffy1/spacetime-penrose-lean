import JSPPenrose.PhysicalIntrinsicMetric
import JSPPenrose.ConformalArea

/-! The height margin bounds intrinsic length distance and Hausdorff area of every smooth closed surface and transfers completeness. -/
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
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {P} {ε : ℝ}

theorem LocalLimit.warped_dominates (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (p : M) (v : SpatialTangent p) :
    data.tangentNorm p v ≤ (G.warped hp).tangentNorm p v :=
  Real.sqrt_le_sqrt (warpedInner_le data G.F (profileLapse P.n ∘ P.height G.F G.Z) p v)

theorem LocalLimit.warped_distance (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (x y : M) :
    data.riemannianEDist x y ≤ (G.warped hp).riemannianEDist x y := by
  have h := data.riemannianEDist_le_mul_of_tangentNorm_le (G.warped hp) 1 zero_lt_one
    (fun p v => by rw [one_mul]; exact G.warped_dominates hp p v) x y
  simpa only [ENNReal.ofReal_one,one_mul] using h

theorem LocalLimit.deformed_distance (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hh : ∀ p, -ε < P.height G.F G.Z p) (x y : M) :
    data.riemannianEDist x y ≤ ENNReal.ofReal (Real.exp (2*ε)) *
      (G.deformed hp).riemannianEDist x y := by
  have h : (Real.exp (-ε)^2)⁻¹ = Real.exp (2*ε) := by
    rw [Real.exp_neg,inv_pow,inv_inv,← Real.exp_nat_mul]
    norm_num
  rw [← h]
  exact (G.warped_distance hp x y).trans
    ((G.warped hp).conformal_riemannianEDist_lower (Real.exp ∘ P.height G.F G.Z)
      (Real.contDiff_exp.comp_contMDiff (G.smooth_height hp)) (fun _ => Real.exp_pos _)
      (Real.exp (-ε)) (Real.exp_pos _) (fun p => Real.exp_le_exp.mpr (hh p).le) x y)

theorem LocalLimit.deformed_complete (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hh : ∀ p, -ε < P.height G.F G.Z p) (hc : data.IsComplete) : (G.deformed hp).IsComplete :=
  data.isComplete_of_riemannianEDist_le (G.deformed hp) _ (Real.exp_pos _)
    (G.deformed_distance hp hh) hc

theorem LocalLimit.deformed_area (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hh : ∀ p, -ε < P.height G.F G.Z p) (S : SmoothClosedSurface M) :
    Real.exp (-4*ε) * S.realArea data ≤ S.realArea (G.deformed hp) := by
  have h := S.realArea_le_of_riemannianEDist_le data (G.deformed hp) _
    (Real.exp_pos _).le (G.deformed_distance hp hh)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  rw [show -(4*ε) + 2*(2*ε) = 0 by ring,Real.exp_zero,one_mul]

end JSPPenrose.FixedProfileJet.ExhaustionData
