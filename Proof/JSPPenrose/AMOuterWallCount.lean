import JSPPenrose.AMOuterWallPatch

/-! A finite Fubini count for sets with a lower bound on their sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem count_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P : X → Y → Prop} {U : Set X} {W : Set Y}
    (hu : MeasurableSet U) (hw : MeasurableSet W) (hu' : μ U ≠ ⊤) (hw' : ν W ≠ ⊤)
    (hm : MeasurableSet {p : X × Y | P p.1 p.2}) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hl : ∀ x ∈ U, α ≤ ν.real (W ∩ {y | P x y}))
    (hr : ∀ y ∈ W, μ.real (U ∩ {x | P x y}) ≤ β) :
    α * μ.real U ≤ β * ν.real W := by
  let Z := {p : X × Y | P p.1 p.2}
  have he : ENNReal.ofReal α * μ U ≤ ENNReal.ofReal β * ν W := by
    apply le_trans (b:=((μ.restrict U).prod (ν.restrict W)) Z)
    · rw [Measure.prod_apply hm,← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hu] with x hx
      rw [Measure.restrict_apply' hw,inter_comm]
      have hh := ENNReal.ofReal_le_ofReal (hl x hx)
      rw [Measure.real,ENNReal.ofReal_toReal
        ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hw')).ne] at hh
      exact hh
    rw [Measure.prod_apply_symm hm,← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hw] with y hy
    rw [Measure.restrict_apply' hu,inter_comm]
    have hh := ENNReal.ofReal_le_ofReal (hr y hy)
    rw [Measure.real,ENNReal.ofReal_toReal
      ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hu')).ne] at hh
    exact hh
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,Measure.real] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw') he

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
