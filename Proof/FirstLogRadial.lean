import FirstCutLogFlux
import JSPPenrose.CoupledDenominatorGrowth
import JSPPenrose.CoupledInverseFluxBound

/-! Uniform control of the radial second-derivative term of the logarithmic
barrier, for the actual viscous profile flux and all nonnegative viscosities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.CoupledWarp
open scoped RealInnerProductSpace

theorem viscous_flux_radial_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (n m l : ℝ) (hn : 4 ≤ n) (hm : 0 ≤ m) (hl : 0 < l)
    (z : ℝ) (hz : |z| ≤ m) (p : V) (hp : l ≤ ‖p‖) (ν : ℝ) (hν : 0 ≤ ν) :
    let J := fun v : V => scalarFlux (profileLapse n) (profileHeight n (by linarith)) (z,v) + ν • v
    (4/((4+n)*(1+Real.exp (8*m))))/(inverseFluxBound n m) * (l/(1+l))^2 ≤ inner ℝ (fderiv ℝ J p p) p := by
  intro J
  have hn' : 0 < n := by linarith
  let A := 4 / ((4+n)*(1+Real.exp (8*m)))
  let I := inverseFluxBound n m
  have ha : 0 < A := by dsimp [A]; positivity
  have hi : 0 < I := inverseFluxBound_pos _ _
  let r := ‖p‖
  let L := profileLapse n
  let t := profileHeight n hn' (z,p)
  let w := fluxWeight L t p
  let a := axialCoefficient L t p
  have hr : 0 < r := hl.trans_le hp
  have hw : 0 < w := fluxWeight_pos L (profileLapse_pos n) _ _
  have inv : 1/w ≤ I*(1+r) := profileHeight_inverse_flux_le hn' hm (z,p) (abs_le.mp hz).1
  have axial : A/(1+r) ≤ a := profileHeight_axial_lower_bound hn hm (z,p) (abs_le.mp hz).2
  have weight : 1/(I*(1+r)) ≤ w := by
    apply (div_le_iff₀ (by positivity : 0 < I*(1+r))).mpr
    simpa only [mul_comm w] using (div_le_iff₀ hw).mp inv
  have coeff := mul_le_mul weight axial (by positivity : 0 ≤ A/(1+r)) hw.le
  have ratio : l/(1+l) ≤ r/(1+r) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hp]
  have linear := hasFDerivAt_viscousScalarFlux_slope L (profileLapse_contDiff n)
    (profileLapse_pos n) (profileLapse_monotone hn'.le) (profileHeight n hn') (profileHeight_equation n hn') z p ν
  calc
    A/I * (l/(1+l))^2 ≤ A/I * (r/(1+r))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio 2) (by positivity)
    _ = (1/(I*(1+r)) * (A/(1+r))) * r^2 := by
      field_simp [hi.ne', show 1+r ≠ 0 by positivity]
      <;> ring
    _ ≤ (w*a)*r^2 := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
    _ ≤ (w*a+ν)*r^2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hν) (sq_nonneg _)
    _ = inner ℝ (fderiv ℝ J p p) p := by
      rw [show fderiv ℝ J p = _ from linear.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        coupledPrincipal_slope L (profileLapse_pos n) (profileLapse_monotone hn'.le), inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [w, a, t, r]
      ring

end JSPPenrose.CoupledWarp

namespace JSPPenrose.FixedProfileJet
open Bundle Set Manifold OuterAtlas ManifoldMixedGraph CoupledWarp
open scoped Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem prepared_first_log_radial (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧
      (∀ x, x ∈ frontier D ↔ d x = 0) ∧ ∃ e > (0 : ℝ),
      ∀ (n m B : ℝ) (hn : 4 ≤ n), 0 ≤ m → 0 ≤ B → ∃ k > (0 : ℝ), ∀ x ∈ D, d x ≤ e →
        ∀ s : ℝ, 1 ≤ s → ∀ z : ℝ, |z| ≤ m → ∀ ν : ℝ, 0 ≤ ν →
          let p := s • data.gradient d x
          let J := fun v : SpatialTangent x => scalarFlux (profileLapse n) (profileHeight n (by linarith only [hn])) (z,v) + ν • v
          k * inner ℝ (fderiv ℝ J p p) p ≥ B+1 := by
  intro D
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  obtain ⟨d, hd, sign, edge, _, reg⟩ := two_end_defining_function c b R T hR hT geom.disjoint
    compact (geom.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT)))
  let N := fun x => data.tangentNorm x (data.gradient d x)
  have positive (x) (hx : x ∈ D) : 0 < d x + N x := by
    have dx := (sign x).mp hx
    rcases eq_or_lt_of_le dx with h | h
    · rw [← h, zero_add]
      exact data.gradient_norm_pos (reg x ((edge x).mpr h.symm))
    · exact add_pos_of_pos_of_nonneg h (data.tangentNorm_nonneg _ _)
  obtain ⟨low, pos, order⟩ := compact.exists_forall_le'
    (hd.continuous.add (data.gradientNorm_continuous d hd)).continuousOn positive
  have half : 0 < low/2 := by positivity
  refine ⟨d,hd,sign,edge,low/2,half,?_⟩
  intro n m B hn hm hB
  -- Every tangent fiber is the same finite-dimensional model with its metric at x.
  let A := 4 / ((4+n)*(1+Real.exp (8*m)))
  let I := inverseFluxBound n m
  let l := low/2
  let C := A/I*(l/(1+l))^2
  have hc : 0 < C := by
    have hp : 0 < I := inverseFluxBound_pos _ _
    dsimp only [C,A,l]
    positivity
  refine ⟨(B+1)/C, by positivity, ?_⟩
  intro x hx small s hs z hz ν hν p J
  have normLower : l ≤ ‖p‖ := by
    rw [show p = s • data.gradient d x from rfl, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h : low ≤ d x + N x := order x hx
    have bound : l ≤ N x := by dsimp [l]; linarith only [h,small]
    rw [←data.tangentNorm_eq_bundle_norm x (data.gradient d x)]
    exact bound.trans (le_mul_of_one_le_left (data.tangentNorm_nonneg _ _) hs)
  have radial : C ≤ inner ℝ (fderiv ℝ J p p) p :=
    viscous_flux_radial_estimate n m l hn hm half z hz p normLower ν hν
  calc
    B+1 = ((B+1)/C)*C := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left radial (by positivity)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.CoupledWarp.viscous_flux_radial_estimate
#print axioms JSPPenrose.FixedProfileJet.prepared_first_log_radial
