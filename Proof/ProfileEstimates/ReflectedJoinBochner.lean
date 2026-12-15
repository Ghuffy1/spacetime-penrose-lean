module

public import ProfileEstimates.ProductJoinDifferential

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold
open scoped Topology Manifold ContDiff

/-- Actual first derivatives and covariant Hessian used in a chart. -/
def joinChartJet (g : TensorField) (f Z : SpatialPoint → ℝ) (x : SpatialPoint) : Input :=
  (Z x, fun i => partialDerivative i Z x, fun i => partialDerivative i f x,
    jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x))

theorem joinChartJet_of_odd_product (g : TensorField) (f Z : SpatialPoint → ℝ) (x : SpatialPoint)
    (hx : x 0 = 0) (hg : g x = 1) (hc : ProductCollarAt g x) (hf : ContDiff ℝ 2 f)
    (hodd : (fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y)) :
    OddJoinJet (joinChartJet g f Z x) := by
  have hh : coordinateHessian g f x = jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) := by
    funext i k
    unfold coordinateHessian jetHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hf.contDiffAt i k]
    rfl
  have h := oddJoinJet_of_product_metric g f hf x hx hodd hg hc.normalRow hc.normalColumn
    (fun i k => (hc.stationary i k).self_of_nhds) (Z x) (fun i => partialDerivative i Z x)
  unfold joinChartJet
  rwa [← hh]

/-- Local regularity in the coordinate patch suffices for the reflected jet. -/
theorem joinChartJet_of_local_odd_product (g : TensorField) (f Z : SpatialPoint → ℝ)
    {U : Set SpatialPoint} (ho : IsOpen U) (x : SpatialPoint) (hx : x ∈ U) (hjoin : x 0 = 0)
    (hg : g x = 1) (hc : ProductCollarAt g x) (hf : ContDiffOn ℝ 2 f U)
    (hodd : (fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y)) :
    OddJoinJet (joinChartJet g f Z x) := by
  obtain ⟨η,hη,_,hsupp,hone⟩ := exists_smooth_cutoff_on_compact (isCompact_singleton (x := x)) ho
    (singleton_subset_iff.mpr hx)
  let F := fun y => η y * f y
  have hF : ContDiff ℝ 2 F := contDiff_of_contDiffOn_of_tsupport_subset ho
    (((hη.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffOn).mul hf) (tsupport_mul_subset_left.trans hsupp)
  have hnear : F =ᶠ[𝓝 x] f := by
    filter_upwards [hone x (mem_singleton _)] with y hy
    change η y = 1 at hy
    simp [F,hy]
  have hfix : NeumannReflection.reflection 0 x = x := by
    ext i
    rw [NeumannReflection.reflection_apply]
    by_cases hi : i = 0
    · subst i; simp [hjoin]
    · simp [NeumannReflection.reflectionSign,hi]
  have hrefl : Tendsto (NeumannReflection.reflection 0) (𝓝 x) (𝓝 x) := by
    have h := ((NeumannReflection.reflection 0).continuous.continuousAt (x := x)).tendsto
    rwa [hfix] at h
  have hoddF : (fun y => F (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -F y) := by
    filter_upwards [hnear.comp_tendsto hrefl,hodd,hnear] with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg Neg.neg h3.symm))
  have h := joinChartJet_of_odd_product g F Z x hjoin hg hc hF hoddF
  have hd := hnear.fderiv (𝕜 := ℝ)
  simpa only [joinChartJet,partialDerivative,hnear.fderiv_eq,hd.fderiv_eq] using h

private theorem scaled_bochner_tensor (H : CovariantTensor) (v : CartesianPoint) (b : ℝ)
    (hsym : ∀ k i, H k i = H i k) :
    b^2 * (tensorNormSq 1 H - (tensorTrace 1 H)^2 -
      b^2 * ∑ k, ((∑ i, v i * H i k) - tensorTrace 1 H * v k) * (∑ i, v i * H k i)) =
      criticalBochnerTensor (b • H) (b • v) 0 := by
  simp only [criticalBochnerTensor, tensorNormSq_one, tensorTrace_one, tensorPairing, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    zero_mul, add_zero]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- Ricci evaluated on the indicated contravariant coordinate direction. -/
def ricciAlong (g : TensorField) (x : SpatialPoint) (v : CartesianPoint) : ℝ :=
  ∑ i, ∑ k, v i * v k * coordinateRicci g x i k

/-- At arbitrary slope the critical Bochner divergence retains the
directional Ricci curvature, even with nonflat tangential geometry. -/
theorem normalized_interior_bochner_contraction (g : TensorField) (f : SpatialPoint → ℝ)
    (x : SpatialPoint) (hg : g x = 1)
    (density u b : ℝ) :
    let first := fderiv ℝ f x
    let second := fderiv ℝ (fderiv ℝ f) x
    let v := jetGradient g x first
    let H := jetHessian g x first second
    (∀ i k, H i k = H k i) →
    (u*b^2) * (density * bochnerDivergence g x first second -
      b^2 * ∑ k, (density * bochnerFluxComponent g x first second k) * (∑ i, v i * H k i)) =
      density*u*(criticalBochnerTensor (b • H) (b • v) 0 + ricciAlong g x (b • v)) := by
  intro first second v H hsym
  have hRic : ricciAlong g x (b • v) = b^2 * ricciAlong g x v := by
    simp only [ricciAlong,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have htr : JSPPenrose.tensorTrace g (fun _ => H) x = tensorTrace 1 H := by
    simp [JSPPenrose.tensorTrace, tensorTrace, hg]
  have hn : JSPPenrose.tensorNormSq g (fun _ => H) x = tensorNormSq 1 H := by
    simp [JSPPenrose.tensorNormSq, tensorNormSq, hg]
  have hdiv : bochnerDivergence g x first second = tensorNormSq 1 H - (tensorTrace 1 H)^2 + ricciAlong g x v := by
    change JSPPenrose.tensorNormSq g (fun _ => H) x - (JSPPenrose.tensorTrace g (fun _ => H) x)^2 + _ = _
    rw [hn,htr]; rfl
  have hflux (k : SpatialIndex) : bochnerFluxComponent g x first second k =
      (∑ i, v i * H i k) - tensorTrace 1 H * v k := by
    change (∑ i, ∑ m, v i * H i m * (g x)⁻¹ m k) - JSPPenrose.tensorTrace g (fun _ => H) x * v k = _
    rw [hg,inv_one,htr]
    simp [Matrix.one_apply]
  rw [hdiv,hRic, ← scaled_bochner_tensor H v b hsym]
  simp_rw [hflux]
  rw [show (∑ k, (density * _) * (∑ i, v i * H k i)) =
      density * ∑ k, ((∑ i, v i * H i k) - tensorTrace 1 H * v k) * (∑ i, v i * H k i) from
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
  ring

/-- The critical weighted Bochner density, written using the actual coordinate
Ricci and Bochner expressions, at a normalized product point. -/
theorem normalized_join_bochner_contraction (g : TensorField) (f Z : SpatialPoint → ℝ)
    (x : SpatialPoint) (hg : g x = 1) (hc : ProductCollarAt g x)
    (density u b : ℝ) :
    let first := fderiv ℝ f x
    let second := fderiv ℝ (fderiv ℝ f) x
    let j := joinChartJet g f Z x
    let v := jetGradient g x first
    let H := jetHessian g x first second
    OddJoinJet j → (∀ i k, H i k = H k i) →
    (u*b^2) * (density * bochnerDivergence g x first second -
      b^2 * ∑ k, (density * bochnerFluxComponent g x first second k) * (∑ i, v i * H k i)) =
      density*u*criticalBochnerTensor (b • H) (b • v) 0 := by
  intro first second j v H hodd hsym
  have ha := (oddJoin_jet_components j hodd).1
  have hv (i : SpatialIndex) : v i = j.2.2.1 i := by
    simp [v, jetGradient, hg, Matrix.one_apply, first, j, joinChartJet, partialDerivative]
  have hRic : (∑ i, ∑ k, v i * v k * coordinateRicci g x i k) = 0 := by
    simp only [Fin.sum_univ_three, hv, ha 1 (by decide), ha 2 (by decide),
      product_ricci_normal g x hc, mul_zero, zero_mul, add_zero]
  have hr : ricciAlong g x (b • v) = 0 := by
    unfold ricciAlong
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _ = b^2 * ∑ i, ∑ k, v i * v k * coordinateRicci g x i k := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hRic,mul_zero]
  have h := normalized_interior_bochner_contraction g f x hg density u b hsym
  change _ = density*u*(criticalBochnerTensor (b • H) (b • v) 0 + ricciAlong g x (b • v)) at h
  simpa only [hr,add_zero] using h

end JSPPenrose.FixedProfileJet
