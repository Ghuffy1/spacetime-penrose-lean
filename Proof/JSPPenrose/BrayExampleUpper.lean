import JSPPenrose.BrayExampleRound
import JSPPenrose.BrayExampleDensity
import JSPPenrose.BrayExampleArea

/-! Exact area of the coordinate spheres and passage to the horizon.
The sphere area is computed independently of the Penrose inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


open Archimedes
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] [T2Space X]

namespace Base
variable (B : Base X) {r : ℝ}

theorem area_point (p : X) : B.d.surfaceAreaMeasure {p} = 0 := by
  let : EMetricSpace X := B.d.metricEMetricSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : NullSingletonClass (Measure.hausdorffMeasure ((2:ℕ):ℝ) : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num)
  change GeometricMeasure.ofDimension 2 X {p} = 0
  rw [GeometricMeasure.ofDimension,Measure.euclideanHausdorffMeasure_def,_root_.smul_apply,
    measure_singleton,smul_zero]

theorem round_measure (hr : 1 < r) :
    B.d.surfaceAreaMeasure (range (B.e.coordinateSphereMap r)) =
      ENNReal.ofReal ((1+r⁻¹)^4 * r^2 * (4 * Real.pi)) := by
  let j := fun z : V => B.e.chart.symm (r • z)
  let S := range (B.e.coordinateSphereMap r)
  let D := B.roundPatch r '' strip
  let N := B.roundPatch (-r) '' meridian ∪ ({j (pole 1)} ∪ {j (pole (-1))})
  have hp := zero_lt_one.trans hr
  have h₁ : 1 < |r| := by rwa [abs_of_pos hp]
  have h₂ : 1 < |-r| := by rwa [abs_neg]
  have hN : B.d.surfaceAreaMeasure N = 0 := by
    apply measure_union_null _ (measure_union_null (B.area_point _) (B.area_point _))
    rw [B.round_patch_area h₂ meridian_measurable inter_subset_left,meridian_zero,mul_zero]
  have hcover : S ⊆ D ∪ N := by
    rintro _ ⟨z,rfl⟩
    change j z.val ∈ D ∪ N
    rcases Archimedes.cover (norm_eq_of_mem_sphere z) with ⟨t,ht,he⟩|⟨t,ht,he⟩|he|he
    · rw [he]
      exact Or.inl ⟨t,ht,rfl⟩
    · rw [he]
      refine Or.inr (Or.inl ⟨t,ht,?_⟩)
      change B.e.chart.symm (-r • Archimedes.chart t) = B.e.chart.symm (r • -Archimedes.chart t)
      rw [neg_smul,smul_neg]
    · rw [he]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [he]
      exact Or.inr (Or.inr (Or.inr rfl))
  have hsub : D ⊆ S := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨⟨Archimedes.chart t,mem_sphere_zero_iff_norm.mpr (chart_norm ht)⟩,rfl⟩
  have he : B.d.surfaceAreaMeasure S = B.d.surfaceAreaMeasure D := by
    refine le_antisymm ((measure_mono hcover).trans ?_) (measure_mono hsub)
    exact (measure_union_le _ _).trans (by rw [hN,add_zero])
  rw [he,B.round_patch_area h₁ strip_open.measurableSet Subset.rfl,strip_volume,
    abs_of_pos hp,← ENNReal.ofReal_mul (by positivity)]

theorem area_le_round (hr : 1 < r) :
    B.d.minimumSmoothEnclosingArea ≤ (1+r⁻¹)^4 * r^2 * (4 * Real.pi) := by
  obtain ⟨S,hS,he⟩ := B.round_cut hr
  refine (B.d.minimumSmoothEnclosingArea_le S hS).trans_eq ?_
  rw [SmoothClosedSurface.realArea,SmoothClosedSurface.area,he,B.round_measure hr,
    ENNReal.toReal_ofReal (by positivity)]

theorem area_upper : B.d.minimumSmoothEnclosingArea ≤ 64 * Real.pi := by
  let f := fun r : ℝ => (1+r⁻¹)^4 * r^2 * (4 * Real.pi)
  have hc : ContinuousAt f 1 := by unfold f; fun_prop (disch := norm_num)
  have ht : Tendsto f (𝓝[>] 1) (𝓝 (64 * Real.pi)) := by
    rw [show 64 * Real.pi = f 1 by unfold f; norm_num; ring]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact B.area_le_round hr

theorem area_eq : B.d.minimumSmoothEnclosingArea = 64 * Real.pi :=
  le_antisymm B.area_upper B.area_lower

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
