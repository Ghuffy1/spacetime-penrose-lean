module

public import JSPPenrose.LocalNeumannFluxReflection
public import ProfileEstimates.InteriorHeightComparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.NeumannReflection

open MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem local_signed_integral {n : ℕ} (normal : Fin n) (σ : ℝ)
    (base : CoordinateSpace n) (hbase : base normal = 0) (radius : ℝ)
    {f test : CoordinateSpace n → ℝ} (hf : IntegrableOn f (ball base radius ∩ upperHalfSpace normal))
    (ht : Continuous test) (hc : HasCompactSupport test) :
    (∫ x in ball base radius, signedExtension normal σ f x * test x) =
      ∫ x in ball base radius ∩ upperHalfSpace normal, f x * (test x + σ * test (reflection normal x)) := by
  let U := ball base radius
  have hm : MeasurableSet U := measurableSet_ball
  have hl : IntegrableOn (U.indicator f) (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hm.nullMeasurableSet).mpr hf
  have hi (u w : CoordinateSpace n → ℝ) :
      (fun x => U.indicator u x * w x) = U.indicator (fun x => u x * w x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have h := integral_signedExtension_mul normal σ hl ht hc
  rw [signedExtension_indicator_ball normal σ radius base hbase f,hi,integral_indicator hm,hi,
    integral_indicator hm,Measure.restrict_restrict hm] at h
  exact h

/-- Folding a one-sided weak equation counts a surface load on the
fixed plane with factor `1 + σ`. Even reflection doubles that load;
odd reflection cancels it. Local coefficients need only be integrable. -/
theorem signed_transmission_with_face_load {n : ℕ} (normal : Fin n)
    (base : CoordinateSpace n) (hbase : base normal = 0) (radius σ : ℝ)
    (flux : Fin n → CoordinateSpace n → ℝ) (source : CoordinateSpace n → ℝ)
    {B : Type*} [MeasurableSpace B] (ν : Measure B) (loc : B → CoordinateSpace n)
    (hface : ∀ b, loc b normal = 0) (load : B → ℝ)
    (hf : ∀ k, IntegrableOn (flux k) (ball base radius ∩ upperHalfSpace normal))
    (hs : IntegrableOn source (ball base radius ∩ upperHalfSpace normal))
    (heq : ∀ test : CoordinateSpace n → ℝ, IsTest (ball base radius) test →
      (∑ k, ∫ x in ball base radius ∩ upperHalfSpace normal, flux k x * partialDerivative k test x) =
        (∫ x in ball base radius ∩ upperHalfSpace normal, source x * test x) -
          ∫ b, test (loc b) * load b ∂ν)
    (test : CoordinateSpace n → ℝ) (ht : IsTest (ball base radius) test) :
    (∑ k, ∫ x in ball base radius, signedExtension normal (σ * reflectionSign normal k) (flux k) x *
      partialDerivative k test x) =
      (∫ x in ball base radius, signedExtension normal σ source x * test x) -
        (1 + σ) * ∫ b, test (loc b) * load b ∂ν := by
  let U := ball base radius
  let reflectTest := fun x => test (reflection normal x)
  have hinv (x : CoordinateSpace n) : reflection normal x ∈ U → x ∈ U := by
    simp only [U,mem_ball,reflection_dist_center normal base hbase]
    exact id
  have hr : IsTest U reflectTest := isTest_reflected normal hinv ht
  let multiple := fun x => σ * reflectTest x
  have hm : IsTest U multiple :=
    ⟨contDiff_const.mul hr.1,hr.2.1.mul_left,tsupport_mul_subset_right.trans hr.2.2⟩
  let folded := test + multiple
  have hfold : IsTest U folded := isTest_add ht hm
  have hdt := ht.1.differentiable (by simp)
  have hdr := hr.1.differentiable (by simp)
  have hdm := hm.1.differentiable (by simp)
  have hder (k : Fin n) (x : CoordinateSpace n) : partialDerivative k folded x =
      partialDerivative k test x + (σ * reflectionSign normal k) * partialDerivative k test (reflection normal x) := by
    change fderiv ℝ (test + multiple) x _ = _
    rw [fderiv_add (hdt x) (hdm x)]
    change partialDerivative k test x + fderiv ℝ (fun y => σ * reflectTest y) x _ = _
    rw [fderiv_const_mul (hdr x) σ]
    change partialDerivative k test x + σ * partialDerivative k (fun y => test (reflection normal y)) x = _
    rw [partialDerivative_comp_reflection hdt normal k x,mul_assoc]
  have hcol (k : Fin n) :
      (∫ x in U, signedExtension normal (σ * reflectionSign normal k) (flux k) x * partialDerivative k test x) =
        ∫ x in U ∩ upperHalfSpace normal, flux k x * partialDerivative k folded x := by
    dsimp only [U]
    rw [local_signed_integral normal (σ * reflectionSign normal k) base hbase radius
      (test := partialDerivative k test) (hf k)
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (ht.2.1.fderiv_apply ℝ (EuclideanSpace.single k 1))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => congrArg (fun t => flux k x * t) (hder k x).symm
  have hsurface : (∫ b, folded (loc b) * load b ∂ν) = (1 + σ) * ∫ b, test (loc b) * load b ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun b => by
      change (test (loc b) + σ * test (reflection normal (loc b))) * load b = _
      rw [reflection_fix_of_normal_zero normal (loc b) (hface b)]
      ring
  change (∑ k, ∫ x in U, signedExtension normal (σ * reflectionSign normal k) (flux k) x *
    partialDerivative k test x) = _
  simp_rw [hcol]
  dsimp only [U]
  rw [heq folded hfold, hsurface, local_signed_integral normal σ base hbase radius hs ht.1.continuous ht.2.1]
  rfl

end JSPPenrose.NeumannReflection

namespace JSPPenrose.FixedProfileJet

open MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold

/-- At a minimal product face with vanishing prepared tensor and zero
first trace, the physical boundary weight is the sole remaining load. -/
theorem boundary_load_on_prepared_join (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (s N : ℝ) (normal : CartesianPoint) (switch : ℝ → ℝ) (j : Input)
    (htrace : traceValue G 0 scale hs j = 0) :
    boundaryLoad G 0 scale hs s normal 0 0 N switch j =
      min 1 (4 - s) * conformalWeight G scale hs j *
        (1 - (1 - max (1-s) 0) * switch (height G scale hs j)) *
        (-(N * (denominator G scale hs j)⁻¹)) := by
  simp [boundaryLoad,htrace,tensorPairing]

theorem zero_boundary_load_on_prepared_join (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (s : ℝ) (normal : CartesianPoint) (switch : ℝ → ℝ) (j : Input)
    (htrace : traceValue G 0 scale hs j = 0) :
    boundaryLoad G 0 scale hs s normal 0 0 0 switch j = 0 := by
  rw [boundary_load_on_prepared_join G scale hs s 0 normal switch j htrace]
  simp

/-- At the physical endpoint the switch drops out, so zero load on a
prepared join is equivalent to zero physical boundary weight. -/
theorem endpoint_prepared_join_load_eq_zero_iff (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (N : ℝ) (normal : CartesianPoint) (switch : ℝ → ℝ) (j : Input)
    (htrace : traceValue G 0 scale hs j = 0) :
    boundaryLoad G 0 scale hs 0 normal 0 0 N switch j = 0 ↔ N = 0 := by
  have hu : 0 < conformalWeight G scale hs j := by
    unfold conformalWeight
    exact mul_pos (mul_pos (Real.exp_pos _) (CoupledWarp.profileLapse_pos _ _))
      (Real.sqrt_pos.mpr (denominator_pos G scale hs j))
  rw [boundary_load_on_prepared_join G scale hs 0 N normal switch j htrace]
  norm_num [hu.ne', (denominator_pos G scale hs j).ne']

open NeumannReflection

/-- On an even scalar fixed-point branch, a homogeneous physical load
and the actual bulk/flux reflection laws turn the half-ball conormal
equation into the estimate's full chart weak balance across the join. -/
theorem canonical_balance_across_prepared_join {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (scale s δ τ ε size : ℝ)
    (hs : 0 < scale) (f z : SpatialPoint → ℝ) (K : TensorField)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (n : SpatialIndex)
    (base : SpatialPoint) (hbase : base n = 0) (radius : ℝ)
    {B : Type*} [MeasurableSpace B] (ν : Measure B) (loc : B → SpatialPoint)
    (hface : ∀ b, loc b n = 0) (load : B → ℝ)
    (hzero : ∀ᵐ b ∂ν, loc b ∈ ball base radius → load b = 0) :
    let U := ball base radius
    let half := U ∩ upperHalfSpace n
    let flux := canonicalCoordinateFlux c data scale s hs f z K
    let bulk := canonicalCoordinateBulk c data scale s δ τ ε size hs f z K ρ P₀ P₁ penalty
    (∀ k, IntegrableOn (flux k) half) → IntegrableOn bulk half →
    (∀ x ∈ U, x n < 0 → ∀ k, flux k x = reflectionSign n k * flux k (reflection n x)) →
    (∀ x ∈ U, x n < 0 → bulk x = bulk (reflection n x)) →
    (∀ test : SpatialPoint → ℝ, IsTest U test →
      (∑ k, ∫ x in half, flux k x * NeumannReflection.partialDerivative k test x) =
        (∫ x in half, -bulk x * test x) - ∫ b, test (loc b) * load b ∂ν) →
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z K ρ P₀ P₁ penalty := by
  intro U half flux bulk hf hb hflux hbulk heq test ht hc hsup
  have htest : IsTest U test := ⟨ht,hc,hsup⟩
  have htrans := signed_transmission_with_face_load n base hbase radius 1 flux (fun x => -bulk x)
    ν loc hface load hf hb.neg heq test htest
  have hfaceIntegral : (∫ b, test (loc b) * load b ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with b h
    change test (loc b) * load b = 0
    by_cases hb : loc b ∈ U
    · simp [h hb]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hb (hsup h)),zero_mul]
  simp only [one_mul,hfaceIntegral,mul_zero,sub_zero] at htrans
  have halmost : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem measurableSet_ball
  have hcol (k : SpatialIndex) : (∫ x in U, flux k x * JSPPenrose.partialDerivative k test x) =
      ∫ x in U, signedExtension n (reflectionSign n k) (flux k) x * NeumannReflection.partialDerivative k test x := by
    apply integral_congr_ae
    filter_upwards [halmost] with x hx
    by_cases hn : 0 ≤ x n
    · rw [signedExtension_of_nonneg n _ _ hn]
      rfl
    · rw [signedExtension_of_neg n _ _ (lt_of_not_ge hn),← hflux x hx (lt_of_not_ge hn) k]
      rfl
  change (∑ k, ∫ x in U, flux k x * JSPPenrose.partialDerivative k test x) = ∫ x in U, -bulk x * test x
  simp_rw [hcol]
  refine htrans.trans (integral_congr_ae ?_)
  filter_upwards [halmost] with x hx
  by_cases hn : 0 ≤ x n
  · rw [signedExtension_of_nonneg n _ _ hn]
  · rw [signedExtension_of_neg n _ _ (lt_of_not_ge hn),one_mul,hbulk x hx (lt_of_not_ge hn)]

end JSPPenrose.FixedProfileJet

namespace JSPPenrose.FixedProfileJet
open Matrix NeumannReflection
open scoped Matrix.Norms.Elementwise

/-- Component transformation in the physical product chart, whose normal
coordinate is the first coordinate. The prefactor records field parity. -/
def reflectedComponents (s : ℝ) (v : CartesianPoint) : CartesianPoint :=
  fun i => s * reflectionSign 0 i * v i

def reflectedTensorComponents (s : ℝ) (T : CovariantTensor) : CovariantTensor :=
  fun i k => s * reflectionSign 0 i * reflectionSign 0 k * T i k

def reflectedProfileJet (j : Input) : Input :=
  (j.1, reflectedComponents 1 j.2.1, reflectedComponents (-1) j.2.2.1,
    reflectedTensorComponents (-1) j.2.2.2)

private theorem reflected_z_partial (j : Input) : (reflectedProfileJet j).2.1 = reflectedComponents 1 j.2.1 := rfl
private theorem reflected_f_partial (j : Input) : (reflectedProfileJet j).2.2.1 = reflectedComponents (-1) j.2.2.1 := rfl
private theorem reflected_f_hessian (j : Input) : (reflectedProfileJet j).2.2.2 = reflectedTensorComponents (-1) j.2.2.2 := rfl

private theorem reflect_smul (a b : ℝ) (v : CartesianPoint) :
    a • reflectedComponents b v = reflectedComponents b (a • v) := by
  funext i
  simp only [reflectedComponents,Pi.smul_apply,smul_eq_mul]
  ring

private theorem reflection_dot (a b : ℝ) (v w : CartesianPoint) :
    (reflectedComponents a v ⬝ᵥ reflectedComponents b w) = a*b*(v ⬝ᵥ w) := by
  simp [dotProduct,reflectedComponents,Fin.sum_univ_three,reflectionSign]
  ring

private theorem reflection_mv (a b : ℝ) (G : CovariantTensor) (v : CartesianPoint) :
    (reflectedTensorComponents a G *ᵥ reflectedComponents b v) = reflectedComponents (a*b) (G *ᵥ v) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,reflectedComponents,reflectedTensorComponents,
    Fin.sum_univ_three,reflectionSign] <;> ring

private theorem reflection_pairing (a b c : ℝ) (G : CovariantTensor) (v w : CartesianPoint) :
    tensorPairing (reflectedTensorComponents a G) (reflectedComponents b v) (reflectedComponents c w) =
      a*b*c*tensorPairing G v w := by
  simp [tensorPairing,reflectedComponents,reflectedTensorComponents,Fin.sum_univ_three,reflectionSign]
  ring

private theorem reflection_trace (a : ℝ) (G T : CovariantTensor) :
    tensorTrace (reflectedTensorComponents 1 G) (reflectedTensorComponents a T) =
      a*tensorTrace G T := by
  simp [tensorTrace,reflectedTensorComponents,Fin.sum_univ_three,reflectionSign]
  ring

private theorem reflection_tensor_norm (a : ℝ) (G T : CovariantTensor) :
    tensorNormSq (reflectedTensorComponents 1 G) (reflectedTensorComponents a T) =
      a^2*tensorNormSq G T := by
  unfold tensorNormSq
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [reflectedTensorComponents]
  have normSign (r : SpatialIndex) : reflectionSign 0 r ^ 2 = 1 := by
    simpa only [sq] using reflectionSign_mul_self (0 : SpatialIndex) r
  ring_nf
  simp only [normSign,mul_one,one_mul]

private theorem reflection_transpose (s : ℝ) (K : CovariantTensor) :
    (reflectedTensorComponents s K).transpose = reflectedTensorComponents s K.transpose := by
  ext i k
  simp only [reflectedTensorComponents,Matrix.transpose_apply]
  ring

private theorem reflection_gradient (G : CovariantTensor) (j : Input) :
    gradient (reflectedTensorComponents 1 G) (reflectedProfileJet j) = reflectedComponents (-1) (gradient G j) := by
  simpa only [gradient, reflectedProfileJet, one_mul] using reflection_mv 1 (-1) G j.2.2.1

private theorem reflection_slope (G : CovariantTensor) (j : Input) :
    slopeNormSq (reflectedTensorComponents 1 G) (reflectedProfileJet j) = slopeNormSq G j := by
  unfold slopeNormSq reflectedProfileJet
  dsimp only
  rw [reflection_mv,one_mul,reflection_dot]
  norm_num

private theorem reflection_height (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    height (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = height G scale hs j := by
  simp only [height,reflection_slope]
  rfl

private theorem reflection_denominator (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    denominator (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = denominator G scale hs j := by
  simp only [denominator,reflection_slope,reflection_height]

private theorem reflection_response (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    response (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = response G scale hs j := by
  simp only [response,reflection_slope,reflection_height]

private theorem reflection_fluxWeight (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    fluxWeight (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = fluxWeight G scale hs j := by
  simp only [fluxWeight,reflection_height,reflection_denominator]

private theorem reflection_correction (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    correction (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = correction G scale hs j := by
  simp only [correction,reflection_height,reflection_fluxWeight,reflection_response]

private theorem reflection_weight (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    conformalWeight (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) = conformalWeight G scale hs j := by
  simp only [conformalWeight,reflection_height,reflection_denominator]

private theorem reflection_slope_vector (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    slopeVector (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) =
      reflectedComponents (-1) (slopeVector G scale hs j) := by
  simp only [slopeVector,reflection_gradient,reflection_fluxWeight]
  funext i
  simp only [reflectedComponents,Pi.smul_apply,smul_eq_mul]
  ring

private theorem reflection_height_covector (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    heightCovector (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) =
      reflectedComponents 1 (heightCovector G scale hs j) := by
  simp only [heightCovector,reflection_response,reflection_fluxWeight,reflection_gradient,reflected_z_partial, reflected_f_hessian,
    reflection_mv,neg_mul_neg,one_mul]
  funext i
  simp only [reflectedComponents,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

private theorem reflection_sum_tensor (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    sumTensor (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs (reflectedProfileJet j) =
      reflectedTensorComponents (-1) (sumTensor G K scale hs j) := by
  simp only [sumTensor,reflection_fluxWeight,reflected_f_hessian]
  ext i k
  simp only [reflectedTensorComponents,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

private theorem reflection_difference_tensor (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    differenceTensor (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs (reflectedProfileJet j) =
      reflectedTensorComponents (-1) (differenceTensor G K scale hs j) := by
  simp only [differenceTensor,reflection_sum_tensor,reflection_height,reflection_height_covector,reflection_fluxWeight,
    reflected_f_partial]
  ext i k
  simp only [reflectedTensorComponents,reflectedComponents,Matrix.smul_apply,Matrix.add_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem odd_finite_trace_under_reflection (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    traceValue (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs (reflectedProfileJet j) =
      -traceValue G K scale hs j := by
  simp only [traceValue,reflection_gradient,reflection_sum_tensor,reflection_correction,reflection_trace,
    reflection_pairing]
  ring

theorem vector_load_under_reflection (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (s : ℝ) (j : Input) :
    vectorLoad (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs s (reflectedProfileJet j) =
      reflectedComponents 1 (vectorLoad G K scale hs s j) := by
  simp only [vectorLoad, tensorDrift,reflection_weight,reflection_slope_vector,reflection_correction,
    reflection_gradient,reflection_transpose,reflection_mv,reflection_pairing,neg_mul_neg,one_mul]
  funext k
  simp only [reflectedComponents,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem even_quadratic_under_reflection (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    quadratic (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs (reflectedProfileJet j) =
      quadratic G K scale hs j := by
  simp only [quadratic,reflection_sum_tensor,reflection_difference_tensor,reflection_slope_vector,
    reflection_height_covector,reflection_mv,odd_finite_trace_under_reflection,
    reflection_fluxWeight,reflection_height,reflection_response, reflected_f_partial, reflect_smul,
    reflection_dot,reflection_pairing,reflection_trace,reflection_tensor_norm,one_mul]
  ring

/-- With even source and penalty weights, the scalar load of the odd
tensor and graph field and the even prescribed field is even everywhere. -/
theorem even_scalar_load_under_reflection (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input)
    (s δ τ ε sz ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) :
    scalarLoad (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) scale hs
      s δ τ ε sz ρ P₀ P₁ penalty (reflectedProfileJet j) =
      scalarLoad G K scale hs s δ τ ε sz ρ P₀ P₁ penalty j := by
  simp only [scalarLoad,reflection_weight,reflection_height,reflection_slope,reflection_denominator,
    even_quadratic_under_reflection]

private theorem reflection_trace_principal (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    tracePrincipal (reflectedTensorComponents 1 G) scale hs (reflectedProfileJet j) =
      reflectedTensorComponents 1 (tracePrincipal G scale hs j) := by
  simp only [tracePrincipal,reflection_correction,reflection_gradient]
  ext i k
  simp only [reflectedComponents,reflectedTensorComponents,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.vecMulVec_apply,smul_eq_mul]
  ring

private theorem even_tensor_determinant (g : CovariantTensor) :
    (reflectedTensorComponents 1 g).det = g.det := by
  simp [Matrix.det_fin_three,reflectedTensorComponents,reflectionSign]

private theorem even_tensor_inverse (g : CovariantTensor) (hg : g.PosDef) :
    (reflectedTensorComponents 1 g)⁻¹ = reflectedTensorComponents 1 g⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hprod : reflectedTensorComponents 1 g * reflectedTensorComponents 1 g⁻¹ =
      reflectedTensorComponents 1 (g * g⁻¹) := by
    ext i k
    simp only [Matrix.mul_apply,reflectedTensorComponents,one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hsign := reflectionSign_mul_self (0 : SpatialIndex) r
    calc
      _ = (reflectionSign 0 r * reflectionSign 0 r) *
          ((reflectionSign 0 i * reflectionSign 0 k) * (g i r * g⁻¹ r k)) := by ring
      _ = _ := by rw [hsign,one_mul]
  rw [hprod,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
  ext i k
  by_cases he : i = k
  · subst k
    simp [reflectedTensorComponents,reflectionSign_mul_self]
  · simp [reflectedTensorComponents, he]

private theorem reflection_finite_flux (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (s d : ℝ) (j : Input) (k : SpatialIndex) :
    let F := fun (G K : CovariantTensor) (j : Input) => d * (conformalWeight G scale hs j *
      (∑ i, tracePrincipal G scale hs j i k * (4*j.2.1 i)) + vectorLoad G K scale hs s j k)
    F (reflectedTensorComponents 1 G) (reflectedTensorComponents (-1) K) (reflectedProfileJet j) =
      reflectionSign 0 k * F G K j := by
  intro F
  dsimp only [F]
  simp only [reflection_weight,reflection_trace_principal,vector_load_under_reflection,reflected_z_partial]
  change d * (conformalWeight G scale hs j * (∑ i, (1 * reflectionSign 0 i * reflectionSign 0 k *
    tracePrincipal G scale hs j i k) * (4 * (1 * reflectionSign 0 i * j.2.1 i))) +
    (1 * reflectionSign 0 k * vectorLoad G K scale hs s j k)) = _
  have hsum : (∑ i, (1 * reflectionSign 0 i * reflectionSign 0 k * tracePrincipal G scale hs j i k) *
      (4 * (1 * reflectionSign 0 i * j.2.1 i))) =
        reflectionSign 0 k * (∑ i, tracePrincipal G scale hs j i k * (4*j.2.1 i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (reflectionSign 0 i * reflectionSign 0 i) *
        (reflectionSign 0 k * (tracePrincipal G scale hs j i k * (4*j.2.1 i))) := by ring
      _ = _ := by rw [reflectionSign_mul_self,one_mul]
  rw [hsum]
  ring

open Manifold
open scoped Manifold ContDiff

/-- Parity of actual coordinate metric, prepared tensor, covariant jet
and scalar weights implies the bulk and all three flux parities needed
for the transmission test, including at points away from the join. -/
theorem canonical_fields_parity_of_reflected_jet {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (scale s δ τ ε size : ℝ)
    (hs : 0 < scale) (f z : SpatialPoint → ℝ) (K : TensorField)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (x y : SpatialPoint) (hy : y ∈ c.chart.target)
    (hg : c.metricInCoordinates data x = reflectedTensorComponents 1 (c.metricInCoordinates data y))
    (hK : K x = reflectedTensorComponents (-1) (K y))
    (hj : joinChartJet (c.metricInCoordinates data) f z x =
      reflectedProfileJet (joinChartJet (c.metricInCoordinates data) f z y))
    (hρ : ρ x = ρ y) (h₀ : P₀ x = P₀ y) (h₁ : P₁ x = P₁ y) :
    (∀ k, canonicalCoordinateFlux c data scale s hs f z K k x =
      reflectionSign 0 k * canonicalCoordinateFlux c data scale s hs f z K k y) ∧
    canonicalCoordinateBulk c data scale s δ τ ε size hs f z K ρ P₀ P₁ penalty x =
      canonicalCoordinateBulk c data scale s δ τ ε size hs f z K ρ P₀ P₁ penalty y := by
  let g := c.metricInCoordinates data y
  let J := joinChartJet (c.metricInCoordinates data) f z y
  have hG : (c.metricInCoordinates data x)⁻¹ = reflectedTensorComponents 1 g⁻¹ :=
    hg ▸ even_tensor_inverse g (c.metricInCoordinates_posDef data hy)
  have hd : c.volumeDensity data x = c.volumeDensity data y := by
    unfold SmoothCoordinateChart.volumeDensity
    rw [hg,even_tensor_determinant]
  constructor
  · intro k
    have hflux (w : SpatialPoint) :
        canonicalCoordinateFlux c data scale s hs f z K k w = _ :=
      show _ = c.volumeDensity data w * (conformalWeight (c.metricInCoordinates data w)⁻¹ scale hs
        (joinChartJet (c.metricInCoordinates data) f z w) *
        (∑ i, tracePrincipal (c.metricInCoordinates data w)⁻¹ scale hs (joinChartJet (c.metricInCoordinates data) f z w) i k *
          (4 * (joinChartJet (c.metricInCoordinates data) f z w).2.1 i)) +
        vectorLoad (c.metricInCoordinates data w)⁻¹ (K w) scale hs s (joinChartJet (c.metricInCoordinates data) f z w) k) from rfl
    rw [hflux x, hflux y,hd,hG,hK,hj]
    exact reflection_finite_flux g⁻¹ (K y) scale hs s (c.volumeDensity data y) J k
  · simp only [canonicalCoordinateBulk,hd,hG,hK,hj,hρ,h₀,h₁,even_scalar_load_under_reflection,g]

end JSPPenrose.FixedProfileJet
