import JSPPenrose.DeformationSystem

/-! Rank-one inverse, response, and height contractions for the normalized slope. No division by its length is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def System.axial (S : System) (x : SpatialPoint) := (S.p x+4) / S.r x

variable {S : System} {x : SpatialPoint}

theorem System.Matches.s_normal (h : S.Matches x) :
    S.s x = S.b x • coordinateGradient S.g S.f x := h.slope_eq.symm

theorem System.Matches.lapse_derivative (h : S.Matches x) (i : SpatialIndex) :
    partialDerivative i S.l x = S.l x * S.p x * partialDerivative i S.t x :=
  lapse_partial h.patch.t₁ S.n i

theorem System.Matches.correction_eq (h : S.Matches x) :
    S.c x = S.axial x * S.b x ^ 2 := by
  unfold System.c FixedProfileJet.correction
  rw [h.height]
  rfl

theorem System.Matches.squared_weight (h : S.Matches x) :
    S.b x ^ 2 = S.l x ^ 2 / S.D x := by
  rw [h.flux_weight,div_pow]
  exact congrArg (fun y => S.l x ^ 2 / y)
    (Real.sq_sqrt (denominator_pos S.g S.l S.f h.patch.positive).le)

theorem vector_product_square (r : ℝ) (v : CartesianPoint) :
    Matrix.vecMulVec (r • v) (r • v) = r ^ 2 • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem System.Matches.inverse (h : S.Matches x) :
    (S.G x)⁻¹ = S.inv x - Matrix.vecMulVec (S.s x) (S.s x) := by
  rw [h.s_normal,vector_product_square,h.squared_weight]
  exact metric_inverse S.g S.l S.f h.patch.positive

theorem System.Matches.norm (h : S.Matches x) :
    S.v x ⬝ᵥ S.s x = 1 - (S.D x)⁻¹ := by
  have hp : 0 < S.D x := denominator_pos S.g S.l S.f h.patch.positive
  have he : S.D x = 1 + S.l x ^ 2 * (differential S.f x ⬝ᵥ coordinateGradient S.g S.f x) :=
    rfl
  rw [h.s_normal,System.v,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,h.squared_weight]
  field_simp
  linarith only [he]

theorem System.Matches.response_eq (h : S.Matches x) :
    S.r x = 4 + S.p x * (S.v x ⬝ᵥ S.s x) := by
  unfold System.r FixedProfileJet.response normSquareResponse
  rw [logarithmicSlope_profileLapse,h.height,h.slope_sq,h.norm]
  rfl

theorem System.response_positive (S : System) (x : SpatialPoint) : 0 < S.r x :=
  FixedProfileJet.response_pos _ _ _ _

theorem System.axial_response (S : System) (x : SpatialPoint) :
    S.axial x * S.r x = S.p x + 4 := div_mul_cancel₀ _ (S.response_positive x).ne'

theorem System.Matches.height_pairing (h : S.Matches x) :
    S.v x ⬝ᵥ coordinateGradient S.g S.t x = along S.s S.t x := by
  rw [gradient_as_vector,pull_gradient h.patch.positive]
  change (S.inv x *ᵥ S.v x) ⬝ᵥ differential S.t x = _
  rw [h.raised,dotProduct_comm]
  rfl

theorem System.Matches.graph_pairing (h : S.Matches x) :
    gradientPairing S.G S.t S.t x =
      gradientPairing S.g S.t S.t x - along S.s S.t x ^ 2 := by
  change differential S.t x ⬝ᵥ ((S.G x)⁻¹ *ᵥ differential S.t x) = _
  rw [h.inverse,Matrix.sub_mulVec,dotProduct_sub,Matrix.vecMulVec_mulVec,
    dotProduct_smul,dotProduct_comm (S.s x)]
  change gradientPairing S.g S.t S.t x - along S.s S.t x * along S.s S.t x = _
  rw [pow_two]

end JSPPenrose.Deformation
