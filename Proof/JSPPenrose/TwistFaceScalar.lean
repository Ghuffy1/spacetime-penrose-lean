import JSPPenrose.TwistHalfBound
import JSPPenrose.FiniteCoordinateLaplacian

/-! Intrinsic quadratic comparison at a manifold boundary, with only one-sided smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open BoundaryPoint
local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {f g : X → ℝ} {p : BoundaryPoint X}

def FlatJet (f : X → ℝ) (p : X) := f p = 0 ∧ δ f p = 0

def ControlledBy (f g : X → ℝ) (p : X) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 p, |f y| ≤ C * g y ^ 2

lemma flat_inside {y : E} (hy : y ∈ (extChartAt (𝓡∂ 3) p.val).target) :
    (extChartAt (𝓡∂ 3) p.val).symm y ∈ (𝓡∂ 3).boundary X ↔ y 0 = 0 := by
  rw [boundary_iff_chart_zero p.val _ (by
    rw [← extChartAt_source (I := 𝓡∂ 3)]
    exact (extChartAt (𝓡∂ 3) p.val).map_target hy)]
  change extChartAt (𝓡∂ 3) p.val ((extChartAt (𝓡∂ 3) p.val).symm y) 0 = 0 ↔ _
  rw [(extChartAt (𝓡∂ 3) p.val).right_inv hy]

lemma face_differential {y : E} (hy : y ∈ (extChartAt (𝓡∂ 3) p.val).target)
    (h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ((extChartAt (𝓡∂ 3) p.val).symm y)) :
    fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ 3) p.val).symm) U y =
      scalarDerivativeWithin p f y :=
  (hasFDerivWithinAt_scalar_of_mdifferentiableAt p f hy (h.mdifferentiableAt (by simp))).fderivWithin
    ((𝓡∂ 3).uniqueDiffOn _ (extChartAt_target_subset_range _ hy))

theorem face_control (hp : x ∈ (𝓡∂ 3).boundary X)
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g x) (hd : δ g x ≠ 0)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ 3).boundary X → g y = 0)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f y)
    (he : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ 3).boundary X → FlatJet f y) : ControlledBy f g x := by
  let p : BoundaryPoint X := ⟨x,hp⟩
  let c := extChartAt (𝓡∂ 3) x
  have hs : x ∈ c.source := mem_extChartAt_source _
  have ht := c.map_source hs
  have hz0 : c x 0 = 0 := (boundary_iff_chart_zero x x (mem_chart_source _ _)).mp hp
  have ht0 : Tendsto c.symm (𝓝[U] (c x)) (𝓝 x) := by
    have h : Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) := continuousAt_extChartAt_symm x
    rw [c.left_inv hs] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hm {k : X → ℝ} (h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ k x) :
      ContDiffWithinAt ℝ ∞ (k ∘ c.symm) U (c x) := by
    have h' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ k (c.symm (c x)) := by rwa [c.left_inv hs]
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact h'.comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_range x ht)
  have h0 : fderivWithin ℝ (g ∘ c.symm) U (c x) ≠ 0 := by
    have he' := face_differential (p := p) (f := g) ht (by
      change ContMDiffAt _ _ _ _ (c.symm (c x)); rwa [c.left_inv hs])
    intro hv
    have hu : scalarDerivativeWithin p g (c x) = 0 := he'.symm.trans hv
    have hl : δ g (c.symm (c x)) = 0 := by
      ext w
      rw [← scalarDerivativeWithin_chart_vector p g ht w,hu,zero_apply,zero_apply]
    rw [c.left_inv hs] at hl
    exact hd hl
  have hh : ∀ᶠ y in 𝓝[U] (c x), y 0 = 0 → FlatJet f (c.symm y) ∧ g (c.symm y) = 0 := by
    filter_upwards [ht0.eventually he,ht0.eventually hz,extChartAt_target_mem_nhdsWithin
      (I := 𝓡∂ 3) x] with y h h' hy h0'
    have hb := (flat_inside (p := p) hy).mpr h0'
    exact ⟨h hb,h' hb⟩
  have hd' : ∀ᶠ y in 𝓝[U] (c x), y 0 = 0 →
      (f ∘ c.symm) y = 0 ∧ fderivWithin ℝ (f ∘ c.symm) U y = 0 := by
    filter_upwards [hh,ht0.eventually hf,extChartAt_target_mem_nhdsWithin
      (I := 𝓡∂ 3) x] with y hh' hy ht' hy'
    obtain ⟨hv,hv'⟩ := (hh' hy').1
    refine ⟨hv,?_⟩
    rw [face_differential (p := p) ht' hy,scalarDerivativeWithin,hv',zero_comp]
  obtain ⟨C,hC,hf'⟩ := Half.comparison hz0 ((hm hg).of_le (by simp)) h0
    (hh.mono fun _ hy h => (hy h).2) ((hm hf.self_of_nhds).of_le (by simp)) hd'
  refine ⟨C,hC,?_⟩
  have hh' : Tendsto c (𝓝 x) (𝓝[U] (c x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt x,
      Eventually.of_forall fun y => ⟨(chartAt (EuclideanHalfSpace 3) x) y,rfl⟩⟩
  filter_upwards [hh'.eventually hf',extChartAt_source_mem_nhds (I := 𝓡∂ 3) x] with y hy hys
  simpa only [Function.comp_apply,c.left_inv hys] using hy

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
