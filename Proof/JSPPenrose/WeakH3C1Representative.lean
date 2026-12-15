module

public import JSPPenrose.ScalarH4C2

/-!
Genuine weak derivatives through order three in dimension three give a
C1 representative on a smaller ball. No continuous scalar or first
derivative representative is supplied as an input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_C1_representative_of_weak_H3
    (center : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn (ball center outerRadius) function first)
    (hfirstWeak : ∀ i, HasWeakGradOn (ball center outerRadius) (first i) (second i))
    (hsecondWeak : ∀ i j, HasWeakGradOn (ball center outerRadius) (second i j) (third i j))
    (hfunction : MemLp function 2 (volume.restrict (ball center outerRadius)))
    (hfirst : ∀ i, MemLp (first i) 2 (volume.restrict (ball center outerRadius)))
    (hsecond : ∀ i j, MemLp (second i j) 2 (volume.restrict (ball center outerRadius)))
    (hthird : ∀ i j k, MemLp (third i j k) 2 (volume.restrict (ball center outerRadius))) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center radius) ∧
      representative =ᵐ[volume.restrict (ball center radius)] function ∧
      ∀ i, (fun point => partialD i representative point)
        =ᵐ[volume.restrict (ball center radius)] first i := by
  obtain ⟨representative, hrepresentative, _constant, hholder⟩ :=
    exists_holder_representative_of_L2_second_weak_derivatives center hradius hradii
      function first second hweak hfirstWeak hfunction hfirst hsecond
  have hfirstRepresentative (i : SpatialIndex) : ∃ firstRepresentative : SpatialPoint → ℝ,
      firstRepresentative =ᵐ[volume.restrict (ball center radius)] first i ∧
        ContinuousOn firstRepresentative (ball center radius) := by
    obtain ⟨firstRepresentative, hequal, _constant, hholder⟩ :=
      exists_holder_representative_of_L2_second_weak_derivatives center hradius hradii
        (first i) (second i) (third i) (hfirstWeak i) (hsecondWeak i)
        (hfirst i) (hsecond i) (hthird i)
    exact ⟨firstRepresentative, hequal, hholder.continuousOn (by norm_num)⟩
  choose firstRepresentative hfirstEqual hfirstContinuous using hfirstRepresentative
  have hsubset : ball center radius ⊆ ball center outerRadius := ball_subset_ball hradii.le
  have hcontinuous : ContinuousOn representative (ball center radius) :=
    hholder.continuousOn (by norm_num)
  have hweakRepresentative : HasWeakGradOn (ball center radius) representative firstRepresentative :=
    (hweak.mono hsubset).congr_ae hrepresentative.symm (fun i => (hfirstEqual i).symm)
  have hfunctionIntegrable : IntegrableOn representative (ball center radius) volume :=
    ((hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable (by norm_num)).congr
      hrepresentative.symm
  have hgradientIntegrable (i : SpatialIndex) :
      IntegrableOn (firstRepresentative i) (ball center radius) volume :=
    (((hfirst i).mono_measure (Measure.restrict_mono hsubset le_rfl)).integrable (by norm_num)).congr
      (hfirstEqual i).symm
  have hderivative (point : SpatialPoint) (hpoint : point ∈ ball center radius) :
      HasFDerivAt representative (gradCLM firstRepresentative point) point :=
    hasFDerivAt_of_continuous_weak_gradient isOpen_ball representative firstRepresentative
      hfunctionIntegrable hgradientIntegrable hcontinuous hfirstContinuous hweakRepresentative hpoint
  have hC1 : ContDiffOn ℝ 1 representative (ball center radius) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun point hpoint => (hderivative point hpoint).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    apply (continuousOn_gradCLM hfirstContinuous).congr
    intro point hpoint
    exact (hderivative point hpoint).fderiv
  refine ⟨representative, hC1, hrepresentative, ?_⟩
  intro i
  filter_upwards [hfirstEqual i, ae_restrict_mem isOpen_ball.measurableSet] with point hequal hpoint
  change fderiv ℝ representative point (EuclideanSpace.single i 1) = first i point
  rw [(hderivative point hpoint).fderiv]
  simpa only [gradCLM_apply_single] using hequal

end

end JSPPenrose
