module

public import JSPPenrose.DeGiorgiEssentialBound

/-!
Scalar rescaling preserves the measurable divergence equation and
removes the normalization on the L6 forcing in the local bound.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem vectorOfClasses_smul
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (scalar : ℝ) (components : Fin dimension → L2D region) :
    vectorOfClasses (fun index => scalar • components index) = scalar • vectorOfClasses components := by
  change (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm
    (scalar • WithLp.toLp 2 components) = _
  exact map_smul _ _ _

theorem scaled_weak_equation
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (graph : H1amb region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (scalar : ℝ) :
    ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
      =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => (scalar • graph) index.succ) point) -
        (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)) point) ∧
    (∀ test : H01 region,
      inner ℝ (scalar • flux) (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) := by
  have hgradient : vectorOfClasses (fun index => (scalar • graph) index.succ) =
      scalar • vectorOfClasses (fun index => graph index.succ) := by
    simpa only [PiLp.smul_apply] using vectorOfClasses_smul scalar
      (fun index => graph index.succ)
  constructor
  · rw [hgradient]
    filter_upwards [Lp.coeFn_smul scalar flux, Lp.coeFn_smul scalar forcing,
      Lp.coeFn_smul scalar (vectorOfClasses (fun index => graph index.succ)), hflux]
      with point hfluxScaled hforcingScaled hgradientScaled hpoint
    rw [hfluxScaled, hforcingScaled, hgradientScaled]
    simp only [Pi.smul_apply]
    rw [hpoint, map_smul, smul_sub]
  · intro test
    rw [real_inner_smul_left, hweak test, mul_zero]

theorem scaled_forcing_six
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hforcing : MemLp forcing 6 (volume.restrict region)) (scalar : ℝ) :
    MemLp (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
      6 (volume.restrict region) ∧
    (eLpNorm (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2
      (volume.restrict region)) 6 (volume.restrict region)).toReal =
      |scalar| * (eLpNorm forcing 6 (volume.restrict region)).toReal := by
  have hscaled := Lp.coeFn_smul scalar forcing
  refine ⟨(hforcing.const_smul scalar).ae_eq hscaled.symm, ?_⟩
  rw [eLpNorm_congr_ae hscaled, eLpNorm_const_smul, ENNReal.toReal_mul]
  simp only [toReal_eNorm, Real.norm_eq_abs]

theorem positive_part_scaled_integral
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (function scaled : X → ℝ) (amplitude : ℝ) (hamplitude : 0 < amplitude)
    (hscaled : scaled =ᵐ[measure] fun point => function point / amplitude) (region : Set X) :
    (∫ point in region, max (scaled point) 0 ^ 2 ∂measure) =
      amplitude⁻¹ ^ 2 * (∫ point in region, max (function point) 0 ^ 2 ∂measure) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hscaled] with point hpoint
  have hmax : max (function point / amplitude) 0 = amplitude⁻¹ * max (function point) 0 := by
    simpa only [div_eq_inv_mul, mul_zero] using
      (mul_max_of_nonneg (function point) 0 (inv_nonneg.mpr hamplitude.le)).symm
  rw [hpoint, hmax, mul_pow]

theorem locally_bounded_above
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (hforcing : MemLp forcing 6 (volume.restrict region))
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ bound > (0 : ℝ), ∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ bound := by
  obtain ⟨threshold, hthreshold, hestimate⟩ := exists_small_energy_essential_upper_bound hregion
    coefficient ellipticity coefficientBound hellipticity hcoefficientBound center innerRadius
    outerRadius hinnerRadius hradii hball
  let energy := ∫ point in ball center outerRadius, max (graph 0 point) 0 ^ 2 ∂volume.restrict region
  have henergy : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  let forcingNorm := (eLpNorm forcing 6 (volume.restrict region)).toReal
  have hforcingNorm : 0 ≤ forcingNorm := ENNReal.toReal_nonneg
  let amplitude := 1 + forcingNorm + energy / threshold
  have hamplitude : 0 < amplitude := by dsimp only [amplitude]; positivity
  have hone : 1 ≤ amplitude := by
    dsimp only [amplitude]
    linarith [div_nonneg henergy hthreshold.le]
  have hforceLe : forcingNorm ≤ amplitude := by
    dsimp only [amplitude]
    linarith [div_nonneg henergy hthreshold.le]
  have henergyRatio : energy / threshold ≤ amplitude := by
    dsimp only [amplitude]
    linarith
  have hsquareAmplitude : amplitude ≤ amplitude ^ 2 := by nlinarith
  have hscaledEnergy : amplitude⁻¹ ^ 2 * energy ≤ threshold := by
    have hproduct : energy ≤ threshold * amplitude ^ 2 := by
      have hratio := henergyRatio.trans hsquareAmplitude
      simpa only [mul_comm] using (div_le_iff₀ hthreshold).mp hratio
    rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hamplitude)]
    simpa only [mul_comm] using hproduct
  let scaledGraph : H1amb region := amplitude⁻¹ • graph
  let scaledFlux := amplitude⁻¹ • flux
  let scaledForcing := amplitude⁻¹ • forcing
  have hscaledGraph : scaledGraph ∈ W12 region := (W12 region).smul_mem _ hgraph
  obtain ⟨hscaledFlux, hscaledWeak⟩ := scaled_weak_equation graph coefficient flux forcing hflux hweak
    amplitude⁻¹
  obtain ⟨hscaledForcing, hscaledNorm⟩ := scaled_forcing_six forcing hforcing amplitude⁻¹
  have hnormalized : (eLpNorm scaledForcing 6 (volume.restrict region)).toReal ≤ 1 := by
    rw [hscaledNorm, abs_of_pos (inv_pos.mpr hamplitude)]
    change amplitude⁻¹ * forcingNorm ≤ 1
    rw [inv_mul_le_iff₀ hamplitude, mul_one]
    exact hforceLe
  have hscaledValue : ((scaledGraph 0 : L2D region) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict region] fun point => graph 0 point / amplitude := by
    change ((amplitude⁻¹ • graph 0 : L2D region) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[_] _
    exact (Lp.coeFn_smul amplitude⁻¹ (graph 0)).mono fun point hpoint => by
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hpoint
  have hinitial : (∫ point in ball center outerRadius,
      max (scaledGraph 0 point - 0) 0 ^ 2 ∂volume.restrict region) ≤ threshold := by
    simp only [sub_zero]
    rw [positive_part_scaled_integral (graph 0) (scaledGraph 0) amplitude
      hamplitude hscaledValue (ball center outerRadius)]
    exact hscaledEnergy
  have hupper := hestimate scaledGraph hscaledGraph scaledFlux scaledForcing hcoercive hbound
    hscaledFlux hscaledWeak hscaledForcing hnormalized 0 hinitial
  have hvalueInner := ae_mono (Measure.restrict_mono ((ball_subset_ball hradii.le).trans hball) le_rfl)
    hscaledValue
  refine ⟨amplitude, hamplitude, ?_⟩
  filter_upwards [hupper, hvalueInner] with point hpoint hvalue
  rw [hvalue] at hpoint
  have hdiv : graph 0 point / amplitude ≤ 1 := by simpa only [zero_add] using hpoint
  simpa only [one_mul] using (div_le_iff₀ hamplitude).mp hdiv

theorem locally_bounded
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (hforcing : MemLp forcing 6 (volume.restrict region))
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ bound > (0 : ℝ), ∀ᵐ point ∂volume.restrict (ball center innerRadius), |graph 0 point| ≤ bound := by
  obtain ⟨upper, hupper, hupperBound⟩ := locally_bounded_above hregion graph hgraph coefficient
    flux forcing ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound
    hflux hweak hforcing center innerRadius outerRadius hinnerRadius hradii hball
  obtain ⟨hnegativeFlux, hnegativeWeak⟩ := scaled_weak_equation graph coefficient flux forcing
    hflux hweak (-1)
  obtain ⟨hnegativeForcing, _⟩ := scaled_forcing_six forcing hforcing (-1)
  obtain ⟨lower, hlower, hlowerBound⟩ := locally_bounded_above hregion ((-1 : ℝ) • graph)
    ((W12 region).smul_mem _ hgraph) coefficient ((-1 : ℝ) • flux) ((-1 : ℝ) • forcing)
    ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound hnegativeFlux
    hnegativeWeak hnegativeForcing center innerRadius outerRadius hinnerRadius hradii hball
  have hnegativeValue : (((-1 : ℝ) • graph) 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict region] fun point => -(graph 0 point) := by
    change (((-1 : ℝ) • graph 0 : L2D region) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict region] _
    exact (Lp.coeFn_smul (-1 : ℝ) (graph 0)).mono fun point hpoint => by
      simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using hpoint
  have hnegativeInner := ae_mono
    (Measure.restrict_mono ((ball_subset_ball hradii.le).trans hball) le_rfl) hnegativeValue
  refine ⟨upper + lower, by positivity, ?_⟩
  filter_upwards [hupperBound, hlowerBound, hnegativeInner] with point hpos hneg hvalue
  rw [hvalue] at hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end JSPPenrose.DeGiorgi
