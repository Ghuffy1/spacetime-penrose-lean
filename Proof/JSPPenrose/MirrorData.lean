import JSPPenrose.MirrorFields

/-! Smooth initial data on the actual double from the two matching local pullbacks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open SmoothMetricPullback

def branch (z : D.Double) := (D.port_cover z).choose

theorem branch_mem (z : D.Double) : z ∈ (D.port (D.branch z)).source :=
  (D.port_cover z).choose_spec

def even : IntrinsicTensorField D.Double := fun z => D.localMetric (D.branch z) z
def odd : IntrinsicTensorField D.Double := fun z => D.localTensor (D.branch z) z

theorem even_eq (hz : z ∈ (D.port s).source) : D.even z = D.localMetric s z :=
  (D.consistent hz (D.branch_mem z)).1

theorem odd_eq (hz : z ∈ (D.port s).source) : D.odd z = D.localTensor s z :=
  (D.consistent hz (D.branch_mem z)).2

theorem port_injective (hz : z ∈ (D.port s).source) :
    Function.Injective (mfderiv I₃ I₃ (D.port s) z) :=
  strip_chart_injective (D.port_smooth s) (D.port_back s) hz

def doubledMetric :
    ContMDiffRiemannianMetric I₃ ∞ SpatialPoint (SpatialTangent : D.Double → Type _) where
  inner := D.even
  symm _ _ _ := data.metric.symm _ _ _
  pos z v hv := data.metric.pos _ _ (by
    intro hzero
    apply hv
    apply D.port_injective (D.branch_mem z)
    rw [map_zero]
    exact hzero)
  isVonNBounded z := form_isVonNBounded data.metric (D.port (D.branch z)) z
    (D.port_injective (D.branch_mem z))
  contMDiff := by
    intro z
    obtain ⟨s,hz⟩ := D.port_cover z
    apply (tensor_smoothAt data.metric.inner (D.port s) z
      data.metric.contMDiff.contMDiffAt (D.port_at hz)).congr_of_eventuallyEq
    filter_upwards [(D.port s).open_source.eventually_mem hz] with y hy
    exact congrArg (TotalSpace.mk' _ y) (D.even_eq hy)

def doubled : SmoothInitialData D.Double where
  metric := D.doubledMetric
  secondFundamentalForm := D.odd
  tensor_symmetric z _ _ := (signData data (D.branch z)).tensor_symmetric _ _ _
  tensor_smooth := by
    intro z
    obtain ⟨s,hz⟩ := D.port_cover z
    apply (tensor_smoothAt (signData data s).secondFundamentalForm (D.port s) z
      (signData data s).tensor_smooth.contMDiffAt (D.port_at hz)).congr_of_eventuallyEq
    filter_upwards [(D.port s).open_source.eventually_mem hz] with y hy
    exact congrArg (TotalSpace.mk' _ y) (D.odd_eq hy)
  compact_boundary := by rw [D.no_boundary]; exact isCompact_empty

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
