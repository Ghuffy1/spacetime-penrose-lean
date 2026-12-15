import JSPPenrose.DeformationDifference

/-! The geometric quadratic term is precisely the finite-jet source, including at zero gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

open FixedProfileJet (tensorPairing)
variable {S : System} {x : SpatialPoint}

theorem mixed_reverse (g T : TensorField) (s : SpatialPoint → CartesianPoint)
    (t : SpatialPoint → ℝ) (x : SpatialPoint) :
    mixed g (traceReverse g T) s t x =
      tensorPairing (T x) (s x) (coordinateGradient g t x) -
        tensorTrace g T x * mixed g g s t x := by
  simp only [mixed,traceReverse,tensorPairing,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem System.Matches.quadratic_eq (h : S.Matches x) :
    S.Q x = quadraticForm S.g S.B S.l S.f S.t S.F (S.p x) x := by
  dsimp only [System.Q,FixedProfileJet.quadratic]
  rw [h.jet_difference,h.height,h.covector,h.slope_eq,h.trace]
  change defect (S.g x) (S.B x) / 2 +
    2 * (tensorPairing (S.B x) (S.s x) (coordinateGradient S.g S.t x) -
      tensorTrace S.g S.B x * (S.v x ⬝ᵥ coordinateGradient S.g S.t x)) +
    4 * (S.p x+1) * (gradientPairing S.g S.t S.t x -
      (S.v x ⬝ᵥ coordinateGradient S.g S.t x) ^ 2) +
    S.F x * (S.F x + S.axial x * tensorPairing (S.sum x) (S.s x) (S.s x) +
        2 * (S.p x+1) * (S.v x ⬝ᵥ coordinateGradient S.g S.t x)) = _
  rw [h.height_pairing,← h.graph_pairing]
  unfold quadraticForm
  rw [mixed_reverse,h.patch.metric_mixed]
  change _ = defect (S.g x) (S.B x) / 2 +
    2 * (tensorPairing (S.B x) (S.s x) (coordinateGradient S.g S.t x) -
      tensorTrace S.g S.B x * along S.s S.t x) +
    4 * (S.p x+1) * gradientPairing S.G S.t S.t x +
      S.F x * (tensorTrace S.g S.B x + 2 * along S.s S.t x)
  rw [h.trace_difference,h.trace_sum]
  ring

theorem System.Matches.capillary_eq (h : S.Matches x) :
    along S.s S.F x = S.τ * S.b x * FixedProfileJet.slopeNormSq (S.inv x) (S.jet x) := by
  have der (i : SpatialIndex) : partialDerivative i S.F x = S.τ * partialDerivative i S.f x := by
    unfold partialDerivative System.F
    rw [((h.patch.f₂.differentiableAt (by norm_num)).hasFDerivAt.const_mul S.τ).fderiv]
    rfl
  rw [h.slope_sq]
  unfold along gradientPairing
  rw [h.s_normal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [der,Pi.smul_apply,smul_eq_mul]
  ring

theorem System.Matches.capillary_nonneg (h : S.Matches x) (hτ : 0 ≤ S.τ) :
    0 ≤ along S.s S.F x := by
  rw [h.capillary_eq,h.flux_weight,h.slope_sq]
  exact mul_nonneg (mul_nonneg hτ (div_nonneg (profileLapse_pos _ _).le
    (weight_pos _ _ _ h.patch.positive).le))
      (coordinateSquaredSlope_nonneg S.g S.f h.patch.positive)

end JSPPenrose.Deformation
