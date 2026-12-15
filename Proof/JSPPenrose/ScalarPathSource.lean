import JSPPenrose.PreparedHolderProblem
import JSPPenrose.UniformProfileWithinSourceBound

/-! A single source bound in the original energy space for all tensor parameters. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance pathUniformSourceMeasurableSpace : MeasurableSpace M := borel M
local instance pathUniformSourceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem uniform_homotopy_source_ae_bound
    (base : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region) (hinside : closure domain ⊆ region)
    (scale : ℝ) (hscale : 0 < scale) (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) :
    ∃ bound ≥ (0 : ℝ), ∀ s : ℝ, let data := ProfileHomotopy.dataAt base s
      ∀ (prescribed : M → ℝ)
      (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region),
      (∀ point ∈ region, data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) →
      ∀ function : IntrinsicH1 data domain hcompact, ∀ᵐ point ∂data.volume,
        |profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function point| ≤ bound := by
  obtain ⟨tensorBound, htensorBound, hbase⟩ := base.exists_compact_tensor_pair_bound (closure domain) hcompact
  let bound := 4 * tensorBound + scale * gradientBound
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  refine ⟨bound, hbound, ?_⟩
  intro s data
  have htensor (p : M) (hp : p ∈ closure domain) (v w : SpatialTangent p) :
      |data.secondFundamentalForm p v w| ≤ tensorBound * data.tangentNorm p v * data.tangentNorm p w := by
    change |ProfileHomotopy.tensorFactor s * base.secondFundamentalForm p v w +
      0 * base.metric.inner p v w| ≤ tensorBound * base.tangentNorm p v * base.tangentNorm p w
    rw [zero_mul,add_zero,abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ProfileHomotopy.tensorFactor_le_one s)).trans (hbase p hp v w)
  intro prescribed hprescribed hgradient
  have hgenerator (function : EnergyGenerator data domain hcompact) :
      ∀ᵐ point ∂data.volume,
        |EnergyGenerator.profileSourceWithin data hcompact region hregion hinside scale hscale
          prescribed hprescribed function point| ≤ (closure domain).indicator (fun _ : M => bound) point := by
    filter_upwards [EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside
      scale hscale prescribed hprescribed function] with point hsource
    rw [hsource]
    by_cases hpoint : point ∈ closure domain
    · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have hgradientAt : ‖data.gradientWithin region prescribed point‖ ≤ gradientBound := by
        simpa only [data.tangentNorm_eq_bundle_norm] using hgradient point (hinside hpoint)
      have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
        change Module.finrank ℝ SpatialPoint = 3
        simp [SpatialPoint]
      have h := profileTensorSource_pair_bound scale hscale (prescribed point)
        (data.secondFundamentalForm point) (data.gradientWithin region prescribed point)
        tensorBound gradientBound htensorBound.le
        (fun first second => by
          simpa only [data.tangentNorm_eq_bundle_norm] using (htensor point hpoint first second)) hgradientAt
        (data.gradient (EnergyGenerator.toSmooth data hcompact function) point)
      norm_num only [hdimension, Nat.cast_ofNat] at h
      exact h
    · simp only [indicator_of_notMem hpoint, abs_zero, le_refl]
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => bound) continuous_const
  have hmajorant : (majorant : M → ℝ) =ᵐ[data.volume]
      (closure domain).indicator (fun _ : M => bound) :=
    compactRestrictionLp_ae data (closure domain) hcompact _ _
  have hupper (function : IntrinsicH1 data domain hcompact) :
      profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function ≤ majorant := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le
        (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed)
        continuous_const
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hgenerator generator, hmajorant] with point hsource hmajorantPoint
      simpa only [profileSourceWithin_coe, hmajorantPoint] using (le_abs_self _).trans hsource
  have hlower (function : IntrinsicH1 data domain hcompact) :
      -majorant ≤ profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed function := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le continuous_const
        (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed)
    · intro generator
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hgenerator generator, hmajorant, Lp.coeFn_neg majorant]
        with point hsource hmajorantPoint hnegative
      rw [hnegative, Pi.neg_apply, hmajorantPoint, profileSourceWithin_coe]
      exact (abs_le.mp hsource).1
  intro function
  filter_upwards [(Lp.coeFn_le _ _).mpr (hupper function), (Lp.coeFn_le _ _).mpr (hlower function),
    hmajorant, Lp.coeFn_neg majorant] with point hupperPoint hlowerPoint hmajorantPoint hnegative
  rw [hnegative, Pi.neg_apply, hmajorantPoint] at hlowerPoint
  rw [hmajorantPoint] at hupperPoint
  have hindicator : (closure domain).indicator (fun _ : M => bound) point ≤ bound := by
    by_cases hpoint : point ∈ closure domain
    · simp only [indicator_of_mem hpoint, le_refl]
    · simpa only [indicator_of_notMem hpoint] using hbound
  exact (abs_le.mpr ⟨hlowerPoint, hupperPoint⟩).trans hindicator

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1

