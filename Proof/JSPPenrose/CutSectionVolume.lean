import JSPPenrose.CutSectionDensity
import JSPPenrose.ChartVolumeComparison

/-! Intrinsic volume on the exterior is the ambient volume restricted to the open positive side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel

theorem me : MeasurableEmbedding (Subtype.val : P.Outside → X) :=
  P.emb.measurableEmbedding

theorem volume_pos [SecondCountableTopology P.Outside] (d : SmoothInitialData X)
    (ha : MeasurableSet a) (hp : ∀ y ∈ a, 0 < P.f y.val) :
    (P.data d).volume a = d.volume (Subtype.val '' a) := by
  rw [← P.me.comap_apply]
  apply GeometricMeasure.measure_eq_of_locally_arbitrarily_close (P.data d).volume
    (d.volume.comap (Subtype.val : P.Outside → X)) ha
    (HereditarilyLindelofSpace.isLindelof a) 0
  intro C hC x hx
  refine ⟨(P.chart x).chart.source, (P.chart x).chart.open_source.mem_nhds
    (P.mem_chart (hp x hx)),?_⟩
  intro t ht hu
  rw [P.me.comap_apply,P.volume_local d x ht hu,pow_zero,one_mul]
  exact ⟨le_rfl,le_rfl⟩

theorem volume (e' : AsymptoticEnd P.Outside) (d : SmoothInitialData X)
    (ha : MeasurableSet a) :
    (P.data d).volume a = d.volume ((Subtype.val '' a) ∩ {x : X | 0 < P.f x}) := by
  let : SecondCountableTopology P.Outside := e'.secondCountableTopology
  let u : Set P.Outside := {y | 0 < P.f y.val}
  have he : a =ᵐ[(P.data d).volume] a ∩ u := by
    filter_upwards [ae_iff.mpr (show (P.data d).volume
      {x | ¬ x ∉ (𝓡∂ 3).boundary P.Outside} = 0 by
        simp only [not_not]
        exact (P.data d).volume_boundary e')] with x hx
    have hi : x ∈ u := (P.positive x).mp (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
    exact ⟨fun h => ⟨h,hi⟩,fun h => h.1⟩
  rw [measure_congr he]
  have hu : MeasurableSet u :=
    (isOpen_lt continuous_const (P.smooth.continuous.comp continuous_subtype_val)).measurableSet
  rw [P.volume_pos d (ha.inter hu) (fun _ h => h.2),← Set.image_inter_preimage]
  rfl

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
