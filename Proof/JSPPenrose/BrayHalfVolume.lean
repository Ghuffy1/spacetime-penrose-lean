import JSPPenrose.BrayHalfConfinement
import JSPPenrose.ConformalData
import JSPPenrose.LocalMeasureComparison

/-! Change of the chart volume, variation and residual under a smooth conformal deformation. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfVolumeMeas : MeasurableSpace M := borel M
local instance BrayHalfVolumeBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable (D) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)

omit [T2Space M] in
theorem conformal_density (c : SmoothCoordinateChart M) (z : SpatialPoint) :
    c.volumeDensity (D.conformal U hu hp) z =
      U (c.chart.symm z) ^ 6 * c.volumeDensity D z := by
  have he : c.metricInCoordinates (D.conformal U hu hp) z =
      U (c.chart.symm z) ^ 4 • c.metricInCoordinates D z := rfl
  unfold SmoothCoordinateChart.volumeDensity
  rw [he,Matrix.det_smul,Fintype.card_fin,
    show (U (c.chart.symm z) ^ 4) ^ 3 = (U (c.chart.symm z) ^ 6) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem conformal_volume_local (c : SmoothCoordinateChart M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (W : Set M) (hW : MeasurableSet W) (hsub : W ⊆ c.chart.source) :
    (D.conformal U hu hp).volume W =
      D.volume.withDensity (fun x => ENNReal.ofReal (U x ^ 6)) W := by
  have h := Slice.volume_chart_lintegral (g:=fun _ => 1)
    (D.conformal U hu hp) hi hW hsub continuous_const
  simp only [setLIntegral_one,mul_one] at h
  rw [h,withDensity_apply _ hW,Slice.volume_chart_lintegral (g:=fun x => ENNReal.ofReal (U x ^ 6)) D hi hW hsub
    (ENNReal.continuous_ofReal.comp (hu.continuous.pow 6))]
  apply lintegral_congr
  intro z
  rw [conformal_density,ENNReal.ofReal_mul (show 0 ≤ U (c.chart.symm z) ^ 6 by positivity),mul_comm]

variable [SigmaCompactSpace M] (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)

include hi in
theorem conformal_volume :
    (D.conformal U hu hp).volume =
      D.volume.withDensity (fun x => ENNReal.ofReal (U x ^ 6)) := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 3) M
  apply Measure.ext
  intro W hW
  have h (x : M) := mem_interiorSmoothCoordinateChart_source (hi x)
  apply le_antisymm <;>
    apply GeometricMeasure.measure_le_of_locally_le _ _ hW (HereditarilyLindelofSpace.isLindelof _)
  · intro x _
    exact ⟨_,(interiorSmoothCoordinateChart x).chart.open_source.mem_nhds (h x),
      fun _ ht hs => (conformal_volume_local D hu hp _ (fun y _ => hi y) _ ht hs).le⟩
  · intro x _
    exact ⟨_,(interiorSmoothCoordinateChart x).chart.open_source.mem_nhds (h x),
      fun _ ht hs => (conformal_volume_local D hu hp _ (fun y _ => hi y) _ ht hs).ge⟩

include hi in
theorem integral_conformal (w : M → ℝ) :
    (∫ x, w x ∂(D.conformal U hu hp).volume) = ∫ x, U x ^ 6 * w x ∂D.volume := by
  rw [conformal_volume D hu hp hi,integral_withDensity_eq_integral_toReal_smul
    (hu.continuous.measurable.pow_const 6).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ U _ ^ 6)]

omit [T2Space M] [SigmaCompactSpace M] in
theorem conformal_speed (f : M → ℝ) (x : M) :
    speed (D.conformal U hu hp) f x = (U x ^ 2)⁻¹ * speed D f x := by
  unfold speed
  rw [D.conformal_gradient,D.conformal_tangentNorm,D.tangentNorm_smul,
    abs_of_pos (inv_pos.mpr (pow_pos (hp x) _))]
  field_simp [(hp x).ne']

include hi in
theorem conformal_cost (f : M → ℝ) :
    cost (D.conformal U hu hp) (fun _ => 1) f = cost D U f := by
  unfold cost
  rw [integral_conformal D hu hp hi]
  congr 1
  ext x
  rw [conformal_speed]
  field_simp [(hp x).ne']

include hi in
theorem conformal_area (Ω : Set M) :
    area (D.conformal U hu hp) Ω (fun _ => 1) = area D Ω U := by
  unfold area
  rw [funext (conformal_cost D hu hp hi)]

include hi in
theorem controlled_conformal (hw : Continuous w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ Ω \ enclosed (D.conformal U hu hp) Ω) :
    Controlled D Ω U w := by
  let v := fun x => (U x ^ 6)⁻¹ * w x
  have hv : Continuous v :=
    ((hu.continuous.pow 6).inv₀ (fun x => pow_ne_zero _ (hp x).ne')).mul hw
  have hsub : tsupport v ⊆ tsupport w := by
    apply closure_mono
    exact fun _ hx h => hx (mul_eq_zero_of_right _ h)
  obtain ⟨C,hC⟩ := (controlled_off_enclosed hv (hk.mul_left) (hsub.trans hs)).bound
  refine ⟨hw,hk,C,fun f hf => ?_⟩
  have hc := hC f hf
  rw [integral_conformal D hu hp hi,conformal_cost D hu hp hi,
    conformal_area D hu hp hi] at hc
  convert hc using 2
  ext x
  dsimp only [v]
  field_simp [(hp x).ne']
end Diffuse

end JSPPenrose.BrayHalf

