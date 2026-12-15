module

public import JSPPenrose.LocalClampedGraph
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.DeGiorgiEnergy

/-!
Caccioppoli's inequality bounds the actual local W12 norm of an
interval-clamped solution. The bound keeps the interval width explicit,
so adjacent upper-level bands can be normalized uniformly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

private theorem vector_square_integral
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (vector : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)) :
    (∫ point in region, ‖vector point‖ ^ 2) = ‖vector‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq vector, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem gradient_square_integral
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (graph : H1amb region) :
    (∫ point in region, ‖vectorOfClasses (fun index => graph index.succ) point‖ ^ 2) =
      ∑ index : Fin dimension, ‖graph index.succ‖ ^ 2 := by
  rw [vector_square_integral, ← real_inner_self_eq_norm_sq,
    vectorOfClasses_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem exists_clamped_energy_bound
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : IsOpen domain) [IsFiniteMeasure (volume.restrict domain)]
    (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict domain))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict domain, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict domain] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 domain,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb domain) index.succ)) = 0)
    (lower upper : ℝ) (hgap : lower < upper) (hlower : lower ≤ 1)
    (hupper : ∀ᵐ point ∂volume.restrict domain, graph 0 point ≤ 1)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : EqOn cutoff 1 region) (hcutoffBound : ∀ point, |cutoff point| ≤ 1)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound) :
    ∃ clamped : H1amb region, clamped ∈ W12 region ∧
      (clamped 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        (fun point => intervalClamp lower upper (graph 0 point)) ∧
      ‖clamped‖ ^ 2 ≤ (volume.restrict region).real univ +
        (upper - lower)⁻¹ ^ 2 * (2 / ellipticity) *
          ((4 * coefficientBound ^ 2 / ellipticity + 1) *
            ((1 - lower) ^ 2 * gradientBound ^ 2 * (volume.restrict domain).real univ) +
          (1 / ellipticity + 1) * ‖forcing‖ ^ 2) := by
  classical
  letI : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_of_le (volume.restrict domain) (Measure.restrict_mono hsubset le_rfl)
  obtain ⟨outerClamp, houterClamp, hvalue, hderivative⟩ :=
    exists_local_interval_clamp hdomain graph hgraph lower upper hgap
  let clamped := localGraphRestriction hdomain.measurableSet region outerClamp
  have hclamped : clamped ∈ W12 region :=
    localGraphRestriction_mem_W12 hdomain.measurableSet hregion hsubset outerClamp houterClamp
  have hvalueLocal := (localGraphRestriction_ae hdomain.measurableSet hregion hsubset outerClamp 0).trans
    (ae_restrict_of_ae_restrict_of_subset hsubset hvalue)
  refine ⟨clamped, hclamped, hvalueLocal, ?_⟩
  let rawGradient := vectorOfClasses (fun index => graph index.succ)
  let clampGradient := vectorOfClasses (fun index => clamped index.succ)
  let weightedEnergy := fun point => cutoff point ^ 2 *
    (if lower < graph 0 point then ‖rawGradient point‖ ^ 2 else 0)
  have hweightedIntegrable : Integrable weightedEnergy (volume.restrict domain) := by
    have htruncated : MemLp (fun point => if lower < graph 0 point then rawGradient point else 0)
        2 (volume.restrict domain) :=
      EllipticPdes.memLp_ite_lt_vec (Lp.memLp (graph 0)) (Lp.memLp rawGradient) lower
    have hcutoffTop : MemLp cutoff ⊤ (volume.restrict domain) :=
      memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hcutoffBound point)
    have hproduct : MemLp
        (fun point => cutoff point • (if lower < graph 0 point then rawGradient point else 0))
        2 (volume.restrict domain) := hcutoffTop.smul htruncated
    have h := (memLp_two_iff_integrable_sq_norm hproduct.aestronglyMeasurable).mp hproduct
    apply h.congr
    filter_upwards [] with point
    simp only [weightedEnergy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    split_ifs <;> simp
  have hlocalWeighted : Integrable weightedEnergy (volume.restrict region) :=
    hweightedIntegrable.mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hrestrictedRows : ∀ᵐ point ∂volume.restrict region, ∀ index : Fin dimension,
      clamped index.succ point = outerClamp index.succ point :=
    ae_all_iff.mpr (fun index : Fin dimension =>
      localGraphRestriction_ae hdomain.measurableSet hregion hsubset outerClamp index.succ)
  have hgradientPointwise : ∀ᵐ point ∂volume.restrict region,
      ‖clampGradient point‖ ^ 2 ≤ (upper - lower)⁻¹ ^ 2 * weightedEnergy point := by
    filter_upwards [ae_restrict_mem hregion,
      vectorOfClasses_ae (fun index => clamped index.succ),
      ae_restrict_of_ae_restrict_of_subset hsubset
        (vectorOfClasses_ae (fun index => graph index.succ)),
      hrestrictedRows,
      ae_restrict_of_ae_restrict_of_subset hsubset (ae_all_iff.mpr hderivative)]
      with point hpoint hclampVector hrawVector hrestriction hformula
    have hvector : clampGradient point =
        if lower < graph 0 point then
          if upper < graph 0 point then 0 else (upper - lower)⁻¹ • rawGradient point
        else 0 := by
      rw [hclampVector, hrawVector]
      ext index
      change clamped index.succ point = _
      rw [hrestriction index, hformula index]
      split_ifs <;> rfl
    rw [hvector]
    dsimp only [weightedEnergy]
    rw [show cutoff point = 1 from hone hpoint]
    split_ifs <;> simp only [norm_zero, zero_pow two_ne_zero, one_pow, one_mul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] <;> first | exact le_rfl | positivity
  have hclampIntegral : Integrable (fun point => ‖clampGradient point‖ ^ 2)
      (volume.restrict region) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp clampGradient).aestronglyMeasurable).mp
      (Lp.memLp clampGradient)
  have hgradientEnergy : (∫ point in region, ‖clampGradient point‖ ^ 2) ≤
      (upper - lower)⁻¹ ^ 2 * ∫ point in domain, weightedEnergy point := by
    calc
      _ ≤ ∫ point in region, (upper - lower)⁻¹ ^ 2 * weightedEnergy point :=
        integral_mono_ae hclampIntegral (hlocalWeighted.const_mul _) hgradientPointwise
      _ = (upper - lower)⁻¹ ^ 2 * ∫ point in region, weightedEnergy point := integral_const_mul _ _
      _ ≤ (upper - lower)⁻¹ ^ 2 * ∫ point in domain, weightedEnergy point := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
          (Eventually.of_forall fun point => by dsimp only [weightedEnergy]; split_ifs <;> positivity)
          hweightedIntegrable
  have hvalueEnergy : ‖clamped 0‖ ^ 2 ≤ (volume.restrict region).real univ := by
    rw [L2.norm_sq_eq_integral_sq]
    calc
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin dimension), (1 : ℝ) ∂volume.restrict region := by
        apply integral_mono_ae (Lp.memLp (clamped 0)).integrable_sq (integrable_const _)
        filter_upwards [hvalueLocal] with point hequal
        rw [hequal]
        obtain ⟨hlow, hhigh⟩ := intervalClamp_bounds (value := graph 0 point) hgap
        nlinarith
      _ = _ := by rw [integral_const, smul_eq_mul, mul_one]
  have htestValueBound : (∫ point in domain,
      max (graph 0 point - lower) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      (1 - lower) ^ 2 * gradientBound ^ 2 * (volume.restrict domain).real univ := by
    calc
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin dimension),
          ((1 - lower) ^ 2 * gradientBound ^ 2) ∂volume.restrict domain := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (integrable_const _)
        filter_upwards [hupper] with point hpoint
        have hpositive : max (graph 0 point - lower) 0 ≤ 1 - lower :=
          max_le (by linarith) (by linarith)
        exact mul_le_mul
          ((sq_le_sq₀ (le_max_right _ _) (by linarith)).mpr hpositive)
          ((sq_le_sq₀ (norm_nonneg _) hgradientBound).mpr (hgradient point))
          (sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  have htestForcingBound : (∫ point in domain, cutoff point ^ 2 *
      (if lower < graph 0 point then ‖forcing point‖ ^ 2 else 0)) ≤ ‖forcing‖ ^ 2 := by
    rw [← vector_square_integral forcing]
    apply integral_mono_of_nonneg (Eventually.of_forall fun point => by split_ifs <;> positivity)
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp forcing).aestronglyMeasurable).mp (Lp.memLp forcing))
    filter_upwards [] with point
    have hcutoffSquare : cutoff point ^ 2 ≤ 1 := by
      nlinarith [sq_abs (cutoff point), abs_nonneg (cutoff point), hcutoffBound point]
    split_ifs
    · exact mul_le_of_le_one_left (sq_nonneg _) hcutoffSquare
    · simp
  have hcaccioppoli := truncated_energy hdomain graph hgraph coefficient flux forcing
    ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound hflux hweak lower hcutoff
  have henergy : (∫ point in domain, weightedEnergy point) ≤ (2 / ellipticity) *
      ((4 * coefficientBound ^ 2 / ellipticity + 1) *
        ((1 - lower) ^ 2 * gradientBound ^ 2 * (volume.restrict domain).real univ) +
      (1 / ellipticity + 1) * ‖forcing‖ ^ 2) := by
    have hright := add_le_add
      (mul_le_mul_of_nonneg_left htestValueBound (by positivity : 0 ≤ 4 * coefficientBound ^ 2 / ellipticity + 1))
      (mul_le_mul_of_nonneg_left htestForcingBound (by positivity : 0 ≤ 1 / ellipticity + 1))
    have hboundEnergy := hcaccioppoli.trans hright
    have hscaled := mul_le_mul_of_nonneg_left hboundEnergy
      (by positivity : 0 ≤ 2 / ellipticity)
    have hcancel : (2 / ellipticity) * ((ellipticity / 2) *
        (∫ point in domain, weightedEnergy point)) =
          ∫ point in domain, weightedEnergy point := by
      field_simp [hellipticity.ne']
    rwa [hcancel] at hscaled
  simp only [H1amb.norm_sq_eq, H1amb.fn_def, H1amb.grad_def]
  have hgradientNorm : (∑ index : Fin dimension, ‖clamped index.succ‖ ^ 2) =
      ∫ point in region, ‖clampGradient point‖ ^ 2 :=
    (gradient_square_integral clamped).symm
  rw [hgradientNorm]
  exact add_le_add hvalueEnergy (hgradientEnergy.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left henergy (sq_nonneg ((upper - lower)⁻¹))))

end

end JSPPenrose.DeGiorgi
