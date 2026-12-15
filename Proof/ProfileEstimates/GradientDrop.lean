module

public import ProfileEstimates.UniformProfileRegularity

@[expose] public section

noncomputable section

namespace JSPPenrose.GradientDrop

open MeasureTheory Set Filter
open scoped Topology

/-- The constant for a fixed cutoff and ellipticity pair. -/
def flatEnergyConstant (κ Λ L : ℝ) : ℝ := 4*L+2+(4*L*Λ+1)^2/(2*κ)

private theorem rational_test_bound {κ Λ L b s η d u v e E : ℝ}
    (hk : 0 < κ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hb : 0 < b)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hη' : η ≤ 1) (hd : 0 ≤ d)
    (hu : u ≤ L*(Λ*d+b)) (hv : κ*d^2-b*d ≤ v)
    (he : e ≤ b) (hE : 0 ≤ E) :
    E*η^2-(E-e)*(η^2*(1+b/(b+s))) +
      (2*η*(1+b/(b+s))*u-η^2*b/(b+s)^2*v) ≤
        flatEnergyConstant κ Λ L*(b+s^2/b) := by
  let w := b+s
  let X := η*d/w
  let p := 4*L*Λ+1
  have hw : 0 < w := by dsimp [w]; positivity
  have hbw : b ≤ w := by dsimp [w]; linarith
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hratio : b/w ≤ 1 := (div_le_one hw).2 hbw
  have hfac : 0 ≤ 1+b/w := by positivity
  have heta : η^2 ≤ 1 := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη')]
  have hload : E*η^2-(E-e)*(η^2*(1+b/w)) ≤ 2*b := by
    have hle : e*(η^2*(1+b/w)) ≤ b*2 := mul_le_mul he
      (calc η^2*(1+b/w) ≤ 1*(1+b/w) := mul_le_mul_of_nonneg_right heta hfac
            _ ≤ 2 := by linarith) (by positivity) hb.le
    nlinarith [mul_nonneg (mul_nonneg hE (sq_nonneg η)) (show 0 ≤ b/w by positivity)]
  have hcut : 2*η*(1+b/w)*u ≤ 4*η*L*(Λ*d+b) :=
    calc 2*η*(1+b/w)*u ≤ 2*η*(1+b/w)*(L*(Λ*d+b)) := by gcongr
         _ ≤ 2*η*2*(L*(Λ*d+b)) := by gcongr; linarith
         _ = _ := by ring
  have hneg : -(η^2*b/w^2*v) ≤ -(η^2*b/w^2*(κ*d^2-b*d)) := by
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have heq₁ : 4*η*L*(Λ*d+b)-η^2*b/w^2*(κ*d^2-b*d) =
      4*L*Λ*w*X+4*η*L*b-b*κ*X^2+(η*b/w)*(b*X) := by
    dsimp [X]; field_simp; ring
  have herr : (η*b/w)*(b*X) ≤ w*X := by
    have hηb : η*b/w ≤ 1 := (div_le_one hw).2 ((mul_le_of_le_one_left hb.le hη').trans hbw)
    calc (η*b/w)*(b*X) ≤ 1*(b*X) := mul_le_mul_of_nonneg_right hηb (by positivity)
         _ ≤ w*X := by rw [one_mul]; gcongr
  have hcut' : 4*η*L*b ≤ 4*L*b := by gcongr; linarith
  have hsquare : p*w*X-b*κ*X^2 ≤ p^2*w^2/(4*b*κ) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (2*b*κ*X-p*w)]
  have hww : w^2 ≤ 2*(b^2+s^2) := by dsimp [w]; nlinarith [sq_nonneg (b-s)]
  have hconst : p^2*w^2/(4*b*κ) ≤ p^2/(2*κ)*(b+s^2/b) := by
    calc p^2*w^2/(4*b*κ) ≤ p^2*(2*(b^2+s^2))/(4*b*κ) := by gcongr
         _ = _ := by field_simp; ring
  have hpos : 0 ≤ (4*L+2)*(s^2/b) := by positivity
  change E*η^2-(E-e)*(η^2*(1+b/w)) + (2*η*(1+b/w)*u-η^2*b/w^2*v) ≤ _
  change _ ≤ (4*L+2+p^2/(2*κ))*(b+s^2/b)
  dsimp only [p] at hsquare
  linarith only [hload,hcut,hneg,heq₁,herr,hcut',hsquare,hconst,hpos]

private def rationalTest (b : ℝ) (s η : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  η y^2*(1+b/(b+s y))

private theorem rational_test_derivative {s η : SpatialPoint → ℝ} {b : ℝ} {y : SpatialPoint}
    (hs : DifferentiableAt ℝ s y) (hη : DifferentiableAt ℝ η y) (hb : b+s y ≠ 0)
    (v : SpatialPoint) :
    fderiv ℝ (rationalTest b s η) y v = 2*η y*(1+b/(b+s y))*(fderiv ℝ η y v) -
      η y^2*b/(b+s y)^2*(fderiv ℝ s y v) := by
  have h' : HasDerivAt (fun t : ℝ => 1+b/(b+t)) (-(b/(b+s y)^2)) (s y) := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ))+(fun _ => b)/((fun _ => b)+id)) _ _
    simpa only [Pi.add_apply, id_eq, zero_add, zero_mul, zero_sub, mul_one, neg_div] using
      (hasDerivAt_const (s y) (1 : ℝ)).add
        ((hasDerivAt_const (s y) b).div ((hasDerivAt_const (s y) b).add (hasDerivAt_id (s y))) hb)
  have h := (hη.hasFDerivAt.pow 2).mul (h'.comp_hasFDerivAt y hs.hasFDerivAt)
  change fderiv ℝ ((fun x => η x^2)*((fun t : ℝ => 1+b/(b+t)) ∘ s)) y v = _
  rw [h.fderiv]
  simp
  ring

private theorem continuousOn_derivative_flux {U : Set SpatialPoint} {φ : SpatialPoint → ℝ}
    {F : SpatialPoint → SpatialPoint} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hF : ContinuousOn F U) : ContinuousOn (fun y => fderiv ℝ φ y (F y)) U := by
  intro y hy
  have h := (hφ.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0) (by norm_num)
  exact (h.continuousAt.continuousWithinAt.clm_apply (hF y hy))

/-- A quantitative interior Hessian-flattening estimate for the normalized slope
deficit supersolution. The unweighted mean-square slope deficit controls the
nonnegative Hessian energy. The test differentiates no coefficient, requires
no a priori Hessian moment, and uses only the elliptic lower bound on the flux,
its linear growth with drift of size b, and a load bounded from above by b. -/
theorem near_maximal_slope_energy {U K : Set SpatialPoint} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (κ Λ L b : ℝ)
    (hk : 0 < κ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hb : 0 < b)
    (s η E e : SpatialPoint → ℝ) (F : SpatialPoint → SpatialPoint)
    (hs : ContDiffOn ℝ 1 s U) (hη : ContDiffOn ℝ 1 η U)
    (hF : ContinuousOn F U) (hE : ContinuousOn E U) (he : ContinuousOn e U)
    (hηc : HasCompactSupport η) (hηK : tsupport η ⊆ interior K)
    (hs₀ : ∀ y ∈ U, 0 ≤ s y)
    (hη₀ : ∀ y ∈ K, 0 ≤ η y) (hη₁ : ∀ y ∈ K, η y ≤ 1)
    (hηL : ∀ y ∈ K, ‖fderiv ℝ η y‖ ≤ L)
    (hE₀ : ∀ y ∈ K, 0 ≤ E y) (he₁ : ∀ y ∈ K, e y ≤ b)
    (hcoercive : ∀ y ∈ K, κ*‖fderiv ℝ s y‖^2-b*‖fderiv ℝ s y‖ ≤ fderiv ℝ s y (F y))
    (hgrowth : ∀ y ∈ K, ‖F y‖ ≤ Λ*‖fderiv ℝ s y‖+b)
    (hweak : ∀ φ : SpatialPoint → ℝ, ContDiffOn ℝ 1 φ U → HasCompactSupport φ →
      tsupport φ ⊆ interior K → (∀ y ∈ K, 0 ≤ φ y) →
      (∫ y in K, (E y-e y)*φ y) ≤ ∫ y in K, fderiv ℝ φ y (F y)) :
    (∫ y in K, E y*η y^2) ≤ flatEnergyConstant κ Λ L*
      (volume.real K*b+(∫ y in K, s y^2)/b) := by
  let φ := rationalTest b s η
  have hn (y : SpatialPoint) (hy : y ∈ U) : b+s y ≠ 0 := (add_pos_of_pos_of_nonneg hb (hs₀ y hy)).ne'
  have hφ : ContDiffOn ℝ 1 φ U := (hη.pow 2).mul
    (contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.add hs) hn))
  have hsub : tsupport φ ⊆ tsupport η := by
    apply closure_mono
    intro y hy hy'
    exact hy (by simp [φ,rationalTest,hy'])
  have hφc : HasCompactSupport φ := hηc.of_isClosed_subset (isClosed_tsupport _) hsub
  have hh := hweak φ hφ hφc (hsub.trans hηK) (fun y hy => by
    dsimp [φ,rationalTest]; have := hs₀ y (hKU hy); positivity)
  let T := fun y => fderiv ℝ φ y (F y)
  let H := fun y => E y*η y^2
  let J := fun y => (E y-e y)*φ y
  have hT : IntegrableOn T K := ((continuousOn_derivative_flux hU hφ hF).mono hKU).integrableOn_compact hK
  have hH : IntegrableOn H K := (((hE.mul (hη.continuousOn.pow 2)).mono hKU)).integrableOn_compact hK
  have hJ : IntegrableOn J K := ((((hE.sub he).mul hφ.continuousOn).mono hKU)).integrableOn_compact hK
  have hS : IntegrableOn (fun y => s y^2) K := ((hs.continuousOn.pow 2).mono hKU).integrableOn_compact hK
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hR : IntegrableOn (fun y => flatEnergyConstant κ Λ L*(b+s y^2/b)) K :=
    (integrable_const b |>.add (hS.div_const b)).const_mul _
  have hp (y : SpatialPoint) (hy : y ∈ K) :
      H y-J y+T y ≤ flatEnergyConstant κ Λ L*(b+s y^2/b) := by
    have hd (f : SpatialPoint → ℝ) (h : ContDiffOn ℝ 1 f U) :
        DifferentiableAt ℝ f y := (h.contDiffAt (hU.mem_nhds (hKU hy))).differentiableAt one_ne_zero
    have hcut : fderiv ℝ η y (F y) ≤ L*(Λ*‖fderiv ℝ s y‖+b) :=
      calc _ ≤ ‖fderiv ℝ η y (F y)‖ := le_abs_self _
           _ ≤ ‖fderiv ℝ η y‖*‖F y‖ := (fderiv ℝ η y).le_opNorm _
           _ ≤ _ := mul_le_mul (hηL y hy) (hgrowth y hy) (norm_nonneg _) hL
    dsimp only [T,H,J,φ]
    rw [rational_test_derivative (hd s hs) (hd η hη) (hn y (hKU hy))]
    exact rational_test_bound hk hΛ hL hb (hs₀ y (hKU hy)) (hη₀ y hy) (hη₁ y hy) (norm_nonneg _)
      hcut (hcoercive y hy) (he₁ y hy) (hE₀ y hy)
  have hi := integral_mono_ae ((hH.sub hJ).add hT) hR
    (ae_restrict_mem hK.measurableSet |>.mono hp)
  change (∫ y in K, (H y-J y)+T y) ≤ ∫ y in K, flatEnergyConstant κ Λ L*(b+s y^2/b) at hi
  have hHJ : IntegrableOn (fun y => H y-J y) K := hH.sub hJ
  have hSb : IntegrableOn (fun y => s y^2/b) K := hS.div_const b
  rw [integral_add hHJ hT,integral_sub hH hJ,integral_const_mul,integral_add (integrable_const b) hSb,
    integral_div,integral_const,smul_eq_mul] at hi
  change (∫ y in K, J y) ≤ ∫ y in K, T y at hh
  rw [measureReal_restrict_apply_univ] at hi
  change (∫ y in K, H y) ≤ _
  linarith only [hi,hh]

open Manifold SmoothCoordinateChart
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The signed chart Bochner flux for the deficit Q minus squared slope. Its
components already include the coordinate volume density. -/
def deficitFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f : SpatialPoint → ℝ) (y : SpatialPoint) : SpatialPoint :=
  -(∑ i, c.bochnerFluxDensity data f i y • spatialDirection i)

private theorem bochner_deficit_weak_on_compact [T2Space M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    {U K : Set SpatialPoint} (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hu : U ⊆ c.chart.target) {f φ : SpatialPoint → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (ht : ContDiffOn ℝ 1 φ U) (htc : HasCompactSupport φ) (hts : tsupport φ ⊆ interior K) :
    (∫ y in K, c.bochnerDivergenceDensity data f y*φ y) =
      ∫ y in K, fderiv ℝ φ y (deficitFlux c data f y) := by
  have htK := hts.trans interior_subset
  have h := c.integral_weighted_bochnerFlux_eq_neg_divergence data hinterior hU hu hf
    (weight := fun _ => 1) contDiffOn_const ht htc (htK.trans hKU)
  have hconst (i : SpatialIndex) (x : SpatialPoint) : partialDerivative i (fun _ => 1) x = 0 := by
    simp [partialDerivative]
  simp only [one_mul,hconst,mul_zero,Finset.sum_const_zero,add_zero] at h
  have hcut₁ (i : SpatialIndex) (x : SpatialPoint) (hx : x ∈ U \ K) :
      c.bochnerFluxDensity data f i x*partialDerivative i φ x=0 := by
    have hn : x ∉ tsupport φ := fun z => hx.2 (htK z)
    simp [partialDerivative,fderiv_of_notMem_tsupport ℝ hn]
  have hcut₂ (x : SpatialPoint) (hx : x ∈ U \ K) :
      -(c.bochnerDivergenceDensity data f x)*φ x=0 := by
    have hn : x ∉ tsupport φ := fun z => hx.2 (htK z)
    simp [image_eq_zero_of_notMem_tsupport hn]
  simp_rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hKU (hcut₁ _)] at h
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hKU hcut₂] at h
  simp_rw [neg_mul] at h
  rw [integral_neg] at h
  have hi (i : SpatialIndex) (_ : i ∈ Finset.univ) : IntegrableOn
      (fun y => c.bochnerFluxDensity data f i y*partialDerivative i φ y) K := by
    have hder := continuousOn_derivative_flux (F := fun _ => spatialDirection i) hU ht continuousOn_const
    exact (((c.bochnerFluxDensity_continuousOn data hU hu hf i).mul hder).mono hKU).integrableOn_compact hK
  calc (∫ y in K, c.bochnerDivergenceDensity data f y*φ y) =
        -(∑ i, ∫ y in K, c.bochnerFluxDensity data f i y*partialDerivative i φ y) := by linarith only [h]
       _ = -(∫ y in K, ∑ i, c.bochnerFluxDensity data f i y*partialDerivative i φ y) := by
         rw [integral_finsetSum Finset.univ hi]
       _ = ∫ y in K, fderiv ℝ φ y (deficitFlux c data f y) := by
         rw [← integral_neg]
         apply setIntegral_congr_fun hK.measurableSet
         intro y _
         simp [deficitFlux,partialDerivative]

/-- Specialization to the actual squared gradient and volume-weighted Bochner
flux of a classical spatial profile. The pointwise coercive quantity E is
arbitrary below the Bochner density plus b, hence can be the positive multiple
of the squared covariant Hessian supplied by the first trace equation. -/
theorem chart_near_maximal_gradient_energy [T2Space M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    {U K : Set SpatialPoint} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : U ⊆ c.chart.target) (f η E : SpatialPoint → ℝ) (Q κ Λ L b : ℝ)
    (hk : 0 < κ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hb : 0 < b)
    (hf : ContDiffOn ℝ 2 f U) (hη : ContDiffOn ℝ 1 η U) (hE : ContinuousOn E U)
    (hηc : HasCompactSupport η) (hηK : tsupport η ⊆ interior K)
    (hη₀ : ∀ y ∈ K, 0 ≤ η y) (hη₁ : ∀ y ∈ K, η y ≤ 1)
    (hηL : ∀ y ∈ K, ‖fderiv ℝ η y‖ ≤ L)
    (hE₀ : ∀ y ∈ K, 0 ≤ E y)
    (hbochner : ∀ y ∈ K, E y-b ≤ c.bochnerDivergenceDensity data f y)
    (hQ : ∀ y ∈ U, c.profileSlopeSquareInChart data f y ≤ Q) :
    let s := fun y => Q-c.profileSlopeSquareInChart data f y
    let F := deficitFlux c data f
    (∀ y ∈ K, κ*‖fderiv ℝ s y‖^2-b*‖fderiv ℝ s y‖ ≤ fderiv ℝ s y (F y)) →
    (∀ y ∈ K, ‖F y‖ ≤ Λ*‖fderiv ℝ s y‖+b) →
    (∫ y in K, E y*η y^2) ≤ flatEnergyConstant κ Λ L*
      (volume.real K*b+(∫ y in K, s y^2)/b) := by
  intro s F hcoer hgrowth
  have hsc : ContDiffOn ℝ 1 s U := contDiffOn_const.sub (fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (hu hy) (hf.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
  have hF : ContinuousOn F U := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    exact (c.bochnerFluxDensity_continuousOn data hU hu hf i).smul continuousOn_const
  apply near_maximal_slope_energy hU hK hKU κ Λ L b hk hΛ hL hb s η E (fun _ => b) F hsc hη hF hE
    continuousOn_const hηc hηK (fun y hy => sub_nonneg.mpr (hQ y hy)) hη₀ hη₁ hηL hE₀
    (fun _ _ => le_rfl) hcoer hgrowth
  intro φ ht htc hts ht₀
  rw [← bochner_deficit_weak_on_compact c data hinterior hU hKU hK hu hf ht htc hts]
  apply integral_mono_ae ((((hE.sub continuousOn_const).mul ht.continuousOn).mono hKU).integrableOn_compact hK)
    ((((c.bochnerDivergenceDensity_continuousOn data hU hu hf).mul ht.continuousOn).mono hKU).integrableOn_compact hK)
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact mul_le_mul_of_nonneg_right (hbochner y hy) (ht₀ y hy)

/-- An exceptional low-slope set of volume at most b² suffices for the
quantitative estimate. This step uses just the normalized range 0 ≤ s ≤ 1
and the level bound off that set. -/
theorem deficit_square_of_small_exception {K A : Set SpatialPoint} (hK : IsCompact K)
    (hA : MeasurableSet A) (hAK : A ⊆ K) {s : SpatialPoint → ℝ} (hs : ContinuousOn s K)
    {b : ℝ} (hs₀ : ∀ y ∈ K, 0 ≤ s y) (hs₁ : ∀ y ∈ K, s y ≤ 1)
    (hsmall : ∀ y ∈ K, y ∉ A → s y ≤ b) (hvol : volume.real A ≤ b^2) :
    (∫ y in K, s y^2) ≤ (volume.real K+1)*b^2 := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hSq := (hs.pow 2).integrableOn_compact hK (μ := volume)
  have hI : Integrable (A.indicator (fun _ : SpatialPoint => (1:ℝ))) (volume.restrict K) :=
    (integrable_const 1).indicator hA
  have hi := integral_mono_ae hSq ((integrable_const (b^2)).add hI)
    (ae_restrict_mem hK.measurableSet |>.mono (fun y hy => by
      change s y^2 ≤ b^2+A.indicator (fun _ => 1) y
      by_cases ha : y ∈ A
      · rw [indicator_of_mem ha]
        have h := sq_le_sq' (by linarith only [hs₀ y hy] : -(1:ℝ) ≤ s y) (hs₁ y hy)
        nlinarith only [h,sq_nonneg b]
      · rw [indicator_of_notMem ha, add_zero]
        exact pow_le_pow_left₀ (hs₀ y hy) (hsmall y hy ha) 2))
  change (∫ y in K, s y^2) ≤ ∫ y in K, b^2+A.indicator (fun _ => 1) y at hi
  rw [integral_add (integrable_const (b^2)) hI,integral_const,integral_indicator_const _ hA,
    measureReal_restrict_apply_univ,measureReal_restrict_apply hA,inter_eq_left.mpr hAK,smul_eq_mul,smul_eq_mul,mul_one] at hi
  linarith only [hi,hvol]

/-- Ellipticity, an upper operator bound, and an additive drift bound imply
both pointwise flux estimates used by the rational test. The coefficient
may be merely measurable. -/
theorem deficit_flux_bounds_of_ellipticity (D : SpatialPoint →L[ℝ] ℝ)
    (A : (SpatialPoint →L[ℝ] ℝ) → SpatialPoint) (F : SpatialPoint) (κ Λ b : ℝ)
    (hκ : κ*‖D‖^2 ≤ D (A D)) (hΛ : ‖A D‖ ≤ Λ*‖D‖) (hd : ‖F-A D‖ ≤ b) :
    κ*‖D‖^2-b*‖D‖ ≤ D F ∧ ‖F‖ ≤ Λ*‖D‖+b := by
  have hlo : -(D (F-A D)) ≤ ‖D‖*b :=
    calc _ ≤ ‖D (F-A D)‖ := neg_le_abs _
         _ ≤ _ := (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [map_sub] at hlo
  refine ⟨by linarith only [hκ,hlo], ?_⟩
  calc ‖F‖ = ‖A D + (F-A D)‖ := by rw [add_sub_cancel]
       _ ≤ _ := (norm_add_le _ _).trans (add_le_add hΛ hd)

open FixedProfileJet CoupledWarp Matrix
open scoped Matrix.Norms.Elementwise

/-- Exact pointwise constitutive law for the deficit flux, including its
capillary and prepared-tensor drift. In particular its linear part acts on
the derivative of the deficit, not the derivative of the axial weight. -/
theorem chart_deficit_flux_representation
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale a τ Q : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U)
    (hu : U ⊆ c.chart.target) (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U)
    {y : SpatialPoint} (hy : y ∈ U) (hfirst : ChartTraceEquation c data scale τ a hs Z f K y) :
    let s := fun x => Q-c.profileSlopeSquareInChart data f x
    let A := chartHeightAxial c data scale hs Z f y
    let G := chartNormalizedFirstForcing c data scale τ a hs f Z K y
    let v := jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y)
    deficitFlux c data f y = ∑ k, (c.volumeDensity data y *
      ((∑ i, A i k*(partialDerivative i s y/2))+G*v k)) • spatialDirection k := by
  intro s A G v
  let g := c.metricInCoordinates data
  let q := c.profileSlopeSquareInChart data f
  let t := c.profileHeightInChart data scale hs Z f y
  let l := profileLapse scale t
  let corr := (profileSlope scale t+4)/normSquareResponse (profileLapse scale) t (q y) * (l^2/(1+l^2*q y))
  let H := jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y)
  let T := JSPPenrose.tensorTrace g (fun _ => H) y
  have hslope : 0 ≤ q y := c.profileSlopeSquareInChart_nonneg data f (hu hy)
  have hl : 0 < l := profileLapse_pos _ _
  have hw : 0 < 1+l^2*q y := by positivity
  have hG : chartProjectedTrace c data scale hs Z f y = G := by
    apply (eq_div_iff ((div_pos hl (Real.sqrt_pos.mpr hw)).ne')).mpr
    rw [mul_comm]; exact hfirst
  have hh (i m : SpatialIndex) : H i m = H m i := by
    have h := ((hf.contDiffAt (ho.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)).eq (spatialDirection i) (spatialDirection m)
    simp only [H,jetHessian,h,g,c.coordinateChristoffel_symmetric data y _ i m]
  have hd (i : SpatialIndex) : partialDerivative i s y/2 = -(∑ m, v m*H i m) := by
    have h := c.partialDerivative_profileSlopeSquareInChart data ho hu hf hy i
    change partialDerivative i q y = 2*∑ m, v m*H i m at h
    change fderiv ℝ (fun x => Q-q x) y (spatialDirection i)/2 = _
    rw [fderiv_const_sub]
    change -(partialDerivative i q y)/2=_
    rw [h]; ring
  unfold deficitFlux
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← neg_smul, ← hG]
  apply congrArg (fun z : ℝ => z • spatialDirection k)
  change -(c.volumeDensity data y*((∑ i, ∑ m, v i*H i m*(g y)⁻¹ m k)-T*v k)) =
    c.volumeDensity data y*((∑ i, ((g y)⁻¹ i k-corr*v i*v k)*(partialDerivative i s y/2))+
      (T-corr*(∑ i, ∑ m, v i*v m*H i m))*v k)
  simp only [hd,Fin.sum_univ_three,hh 1 0,hh 2 0,hh 2 1]
  ring

end JSPPenrose.GradientDrop
