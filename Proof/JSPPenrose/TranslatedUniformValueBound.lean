module

public import JSPPenrose.TranslatedForcingBound
public import JSPPenrose.InteriorDifferenceValueBound
public import JSPPenrose.DeGiorgiUniformBound

/-!
The actual translated nonlinear equation, its L6 forcing estimate and
its localized L2 value estimate give an essential bound uniform in
the translation step. The original gradient remains a weak gradient.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_uniform_interior_difference_bound
    {domain region controlled : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain) (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (hsubset : region ⊆ domain) (hcontrolled : region ⊆ controlled)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hflux : Measurable (Function.uncurry flux))
    (originalFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict domain))
    (horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point =>
      flux point (vectorOfClasses (fun index => graph index.succ) point))
    (source : EuclideanSpace ℝ (Fin 3) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourcePointwise : ∀ point, |source point| ≤ sourceBound)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin 3) → ℝ, IsTestFn domain test →
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point)
    (ellipticity bound spatialBound : ℝ) (hellipticity : 0 < ellipticity)
    (hbound : 0 ≤ bound) (hellipticityBound : ellipticity ≤ bound) (hspatialBound : 0 ≤ spatialBound)
    (margin : ℝ) (hmargin : 0 < margin)
    (hshiftInside : ∀ direction step, |step| < margin →
      ∀ point ∈ region, point + hshift direction step ∈ domain)
    (hshiftControlled : ∀ direction step, |step| < margin →
      ∀ point ∈ region, point + hshift direction step ∈ controlled)
    (hmonotone : ∀ direction step, |step| < margin → ∀ point ∈ region, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux (point + hshift direction step) first -
          flux (point + hshift direction step) second) (first - second))
    (hlipschitz : ∀ direction step, |step| < margin → ∀ point ∈ region, ∀ first second,
      ‖flux (point + hshift direction step) first - flux (point + hshift direction step) second‖ ≤
        bound * ‖first - second‖)
    (hspatial : ∀ direction step, |step| < margin → ∀ point ∈ region,
      ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖)
    (hgradientSix : MemLp (vectorOfClasses (fun index => graph index.succ)) 6 (volume.restrict region))
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ amplitude > (0 : ℝ), ∀ direction step, step ≠ 0 → |step| < margin →
      ∀ᵐ point ∂volume.restrict (ball center innerRadius),
        |interiorDifferenceGraph hdomain.measurableSet hregion.measurableSet direction step graph 0 point| ≤
          amplitude := by
  classical
  obtain ⟨threshold, hthreshold, hestimate⟩ := DeGiorgi.uniform_essential_bound hregion
    ellipticity (3 * bound) hellipticity (by positivity) center innerRadius outerRadius
    hinnerRadius hradii hball
  let gradientNorm := (eLpNorm (vectorOfClasses (fun index => graph index.succ)) 6
    (volume.restrict region)).toReal
  let forcingBound := spatialBound * gradientNorm +
    (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * sourceBound
  let valueBound := ∑ direction : Fin 3, ‖cutoffMul hcutoff graph direction.succ‖
  let amplitude := 1 + forcingBound + valueBound ^ 2 / threshold
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound, gradientNorm]; positivity
  have hamplitude : 0 < amplitude := by dsimp only [amplitude]; positivity
  have honeAmplitude : 1 ≤ amplitude := by
    dsimp only [amplitude]
    linarith [div_nonneg (sq_nonneg valueBound) hthreshold.le]
  have hforceAmplitude : forcingBound ≤ amplitude := by
    dsimp only [amplitude]
    linarith [div_nonneg (sq_nonneg valueBound) hthreshold.le]
  have hvalueAmplitude : valueBound ^ 2 ≤ threshold * amplitude ^ 2 := by
    have hratio : valueBound ^ 2 / threshold ≤ amplitude := by
      dsimp only [amplitude]
      linarith
    have hsquare : amplitude ≤ amplitude ^ 2 := by nlinarith
    have h := (div_le_iff₀ hthreshold).mp (hratio.trans hsquare)
    nlinarith
  have hextendedSource : Measurable (domain.indicator source) := hsource.indicator hdomain.measurableSet
  have hextendedBound (point : EuclideanSpace ℝ (Fin 3)) : |domain.indicator source point| ≤ sourceBound := by
    by_cases hpoint : point ∈ domain
    · rw [Set.indicator_of_mem hpoint]
      exact hsourcePointwise point
    · rw [Set.indicator_of_notMem hpoint, abs_zero]
      exact hsourceBound
  refine ⟨amplitude, hamplitude, ?_⟩
  intro direction step hstep hsmall
  obtain ⟨hdifference, hcoefficient, hcoercive, hcoefficientBound, forcing, resultingFlux,
    hforcing, hforcingAE, hresultingFlux, hresultingWeak⟩ := translated_elliptic_weak_model
    hdomain hregion hsubset graph hgraph flux hflux originalFlux horiginalFlux source hsource
    sourceBound hsourcePointwise hweak direction step hstep (hshiftInside direction step hsmall)
    ellipticity bound spatialBound hellipticity hbound hellipticityBound
    (hmonotone direction step hsmall) (hlipschitz direction step hsmall)
    (hspatial direction step hsmall) hgradientSix
  have hforcingNorm : (eLpNorm forcing 6 (volume.restrict region)).toReal ≤ forcingBound := by
    apply translated_forcing_six_norm_le flux hflux _ (Lp.stronglyMeasurable _).measurable
      hgradientSix (domain.indicator source) hextendedSource sourceBound hsourceBound hextendedBound
      direction step hstep spatialBound _ forcing hforcing hforcingAE
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      hspatial direction step hsmall point hpoint
  have hvalueNorm : ‖interiorDifferenceGraph hdomain.measurableSet hregion.measurableSet
      direction step graph 0‖ ≤ valueBound :=
    (interiorDifference_value_norm_le hdomain hregion.measurableSet hsubset graph hgraph
      hcutoff hcontrolled hone direction step (hshiftInside direction step hsmall)
        (hshiftControlled direction step hsmall)).trans
      (single_le_sum_fin (fun direction : Fin 3 => ‖cutoffMul hcutoff graph direction.succ‖)
        (fun _ => norm_nonneg _) direction)
  exact hestimate _ _ hdifference resultingFlux forcing hcoercive hcoefficientBound hresultingFlux
    hresultingWeak hforcing amplitude hamplitude (hforcingNorm.trans hforceAmplitude)
      ((pow_le_pow_left₀ (norm_nonneg _) hvalueNorm 2).trans hvalueAmplitude)

end

end JSPPenrose.NonlinearEvans
