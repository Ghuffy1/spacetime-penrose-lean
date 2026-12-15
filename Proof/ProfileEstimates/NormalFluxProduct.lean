module

public import ProfileEstimates.InteriorProfileFlux
public import ProfileEstimates.InteriorTensorError

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp Matrix Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

/-- A derivative in one coordinate direction, together with differentiability
at the point so that the ordinary product rule applies. -/
private def HasPartial (k : SpatialIndex) (x : SpatialPoint) (f : SpatialPoint → ℝ) (d : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ partialDerivative k f x = d

private theorem HasPartial.const (k : SpatialIndex) (x : SpatialPoint) (c : ℝ) :
    HasPartial k x (fun _ => c) 0 := ⟨differentiableAt_const _, by simp [partialDerivative]⟩

private theorem HasPartial.mul {k : SpatialIndex} {x : SpatialPoint} {f g : SpatialPoint → ℝ}
    {p q : ℝ} (hf : HasPartial k x f p) (hg : HasPartial k x g q) :
    HasPartial k x (fun y => f y * g y) (p*g x + f x*q) :=
  ⟨hf.1.mul hg.1, by rw [partialDerivative_mul hf.1 hg.1 k,hf.2,hg.2]⟩

private theorem HasPartial.add {k : SpatialIndex} {x : SpatialPoint} {f g : SpatialPoint → ℝ}
    {p q : ℝ} (hf : HasPartial k x f p) (hg : HasPartial k x g q) :
    HasPartial k x (fun y => f y + g y) (p+q) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [← hf.2, ← hg.2]
  unfold partialDerivative
  rw [fderiv_fun_add hf.1 hg.1]; rfl

private theorem HasPartial.sub {k : SpatialIndex} {x : SpatialPoint} {f g : SpatialPoint → ℝ}
    {p q : ℝ} (hf : HasPartial k x f p) (hg : HasPartial k x g q) :
    HasPartial k x (fun y => f y - g y) (p-q) :=
  ⟨hf.1.sub hg.1, by rw [partialDerivative_sub hf.1 hg.1 k,hf.2,hg.2]⟩

private theorem HasPartial.sum {k : SpatialIndex} {x : SpatialPoint} {F : SpatialIndex → SpatialPoint → ℝ}
    {d : SpatialIndex → ℝ} (h : ∀ i, HasPartial k x (F i) (d i)) :
    HasPartial k x (fun y => ∑ i, F i y) (∑ i, d i) := by
  refine ⟨DifferentiableAt.fun_sum fun i _ => (h i).1, ?_⟩
  rw [partialDerivative_sum Finset.univ (fun i _ => (h i).1) k]
  exact Finset.sum_congr rfl fun i _ => (h i).2

private theorem pointwise_regular_flux_contraction
    (W denU b τ a γ slope χ F : ℝ) (K H A : CovariantTensor)
    (dK dA : SpatialIndex → CovariantTensor) (v df : CartesianPoint) (dv : CovariantTensor)
    (hb : 0 < b) (hW : W = denU*b)
    (hv : ∀ i, b*v i = axisEntry slope i)
    (hdv : ∀ k i, b*dv k i = H k i)
    (hA : ∀ i k, A i k = if i = k then (if i = 0 then χ else 1) else 0)
    (hdA : ∀ k i m, slope*dA k i m = scaledProjectionDerivative χ H k i m) :
    (∑ k, ((W*(τ*df k-a*(∑ i, ∑ m, (dA k i m*K i m+A i m*dK k i m)))*v k+W*F*dv k k) +
      ∑ i, (W*γ*(∑ m, (dA k m k*K i m+A m k*dK k i m))*v i +
        W*γ*(∑ m, A m k*K i m)*dv k i))) =
    denU*(τ*(∑ k, df k*axisEntry slope k)+F*tensorTrace 1 H+
      normalTensorError a γ slope χ K H dK) := by
  have v_eq (i : SpatialIndex) : v i = axisEntry slope i/b := (eq_div_iff hb.ne').mpr (by rw [mul_comm,hv])
  have dv_eq (k i : SpatialIndex) : dv k i = H k i/b := (eq_div_iff hb.ne').mpr (by rw [mul_comm,hdv])
  simp only [hW,v_eq,dv_eq,normalTensorError,← hdA,tensorTrace_one,hA,Fin.sum_univ_three]
  simp [axisEntry]
  field_simp [hb.ne']
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Product-rule evaluation of the actual chart trace and tensor drift
fluxes in a normal frame. The first derivatives of the background tensor
appear in the directional contraction with the first-profile slope. -/
theorem chart_regular_flux_divergence_normal (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (hK : ∀ y ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun z => K z i k) y)
    (x : SpatialPoint) (hx : x ∈ U) (b slope χ u : ℝ) (H : CovariantTensor) (hb : 0 < b) :
    let v := fun y i => jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i
    let A := chartHeightAxial c data scale hs Z f
    let W := chartTraceMultiplier c data scale hs Z f
    W x = c.volumeDensity data x*u*b → (∀ k, partialDerivative k W x = 0) →
    (∀ i, b*v x i = axisEntry slope i) →
    (∀ k i, b*partialDerivative k (fun y => v y i) x = H k i) →
    (∀ i k, A x i k = if i=k then (if i=0 then χ else 1) else 0) →
    (∀ k i m, slope*partialDerivative k (fun y => A y i m) x = scaledProjectionDerivative χ H k i m) →
    (∑ k, partialDerivative k (chartRegularFlux c data scale s τ a hs Z f K k) x) =
      c.volumeDensity data x*u*(τ*(∑ k, partialDerivative k f x*axisEntry slope k) +
        (τ*f x-a*chartTensorTrace c data scale hs Z f K x)*tensorTrace 1 H +
        normalTensorError a (max (1-s) 0) slope χ (K x) H (fun k i m => partialDerivative k (fun y => K y i m) x)) := by
  intro v A W hW hdW hv hdv hA hdA
  let dA := fun k i m => partialDerivative k (fun y => A y i m) x
  let dK := fun k i m => partialDerivative k (fun y => K y i m) x
  let dv := fun k i => partialDerivative k (fun y => v y i) x
  let df := fun k => partialDerivative k f x
  let T := chartTensorTrace c data scale hs Z f K
  let F := fun y => τ*f y-a*T y
  let γ := max (1-s) 0
  let S := fun i k y => ∑ m, A y m k*K y i m
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).contDiffAt (ho.mem_nhds hx)
  have hl := ((profileLapse_contDiff scale).contDiffAt.of_le (m := 1) (by simp)).comp x ht
  have hWc : ContDiffAt ℝ 1 W x :=
    (((c.volumeDensity_contDiffAt data (hu hx)).of_le (m := 1) (by simp)).mul
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul ht))).mul (hl.pow 2)
  have hfc := hf.contDiffAt (ho.mem_nhds hx)
  have Wj (k : SpatialIndex) : HasPartial k x W 0 := ⟨hWc.differentiableAt_one,hdW k⟩
  have fj (k : SpatialIndex) : HasPartial k x f (df k) := ⟨hfc.differentiableAt (by norm_num),rfl⟩
  have vj (k i : SpatialIndex) : HasPartial k x (fun y => v y i) (dv k i) :=
    ⟨(chart_raised_gradient_regular c data f x (hu hx) hfc i).differentiableAt_one,rfl⟩
  have Aj (k i m : SpatialIndex) : HasPartial k x (fun y => A y i m) (dA k i m) :=
    ⟨(chart_height_coefficients_regular c data scale hs ho hu f Z hz hf x hx i m).1.differentiableAt_one,rfl⟩
  have Kj (k i m : SpatialIndex) : HasPartial k x (fun y => K y i m) (dK k i m) :=
    ⟨(hK x hx i m).differentiableAt_one,rfl⟩
  have Tj (k : SpatialIndex) : HasPartial k x T (∑ i, ∑ m, (dA k i m*K x i m + A x i m*dK k i m)) :=
    HasPartial.sum fun i => HasPartial.sum fun m => (Aj k i m).mul (Kj k i m)
  have Sj (k i j : SpatialIndex) : HasPartial k x (S i j) (∑ m, (dA k m j*K x i m + A x m j*dK k i m)) :=
    HasPartial.sum fun m => (Aj k m j).mul (Kj k i m)
  have Fp (k : SpatialIndex) : HasPartial k x F (τ*df k-a*(∑ i, ∑ m, (dA k i m*K x i m + A x i m*dK k i m))) := by
    simpa only [zero_mul,zero_add] using (((HasPartial.const k x τ).mul (fj k)).sub ((HasPartial.const k x a).mul (Tj k)))
  have dflux (k : SpatialIndex) : partialDerivative k (chartRegularFlux c data scale s τ a hs Z f K k) x =
      (W x*(τ*df k-a*(∑ i, ∑ m, (dA k i m*K x i m+A x i m*dK k i m)))*v x k+W x*F x*dv k k) +
      ∑ i, (W x*γ*(∑ m, (dA k m k*K x i m+A x m k*dK k i m))*v x i + W x*γ*(S i k x)*dv k i) := by
    have lead := ((Wj k).mul (Fp k)).mul (vj k k)
    have drift := HasPartial.sum fun i => ((((Wj k).mul (HasPartial.const k x γ)).mul (Sj k i k)).mul (vj k i))
    have hfun : chartRegularFlux c data scale s τ a hs Z f K k =
        fun y => W y*F y*v y k + ∑ i, W y*γ*S i k y*v y i := by
      funext y
      rfl
    rw [hfun]
    simpa only [zero_mul,mul_zero,zero_add,add_zero] using (lead.add drift).2
  simp_rw [dflux]
  exact pointwise_regular_flux_contraction (W x) (c.volumeDensity data x*u) b τ a γ slope χ (F x)
    (K x) H (A x) dK dA (v x) df dv hb hW hv hdv hA hdA

end JSPPenrose.FixedProfileJet
