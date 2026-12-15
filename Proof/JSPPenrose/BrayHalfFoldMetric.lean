import JSPPenrose.BrayHalfFoldManifold
import JSPPenrose.LocalSmoothMetricPullback

/-! Isometry and common patches on each smooth half.
Adapted from MirrorFields, MirrorData, MirrorIsometry, MirrorPatch, MirrorSideMap for open sets with arbitrary components. -/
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
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open SmoothMetricPullback

def signData (data : SmoothInitialData M) (s : Bool) : SmoothInitialData M :=
  if s then data.timeReverse else data

theorem sign_flip (data : SmoothInitialData M) (s : Bool) (p : M) :
    (signData data (!s)).secondFundamentalForm p =
      -(signData data s).secondFundamentalForm p := by
  cases s
  · rfl
  ext v w
  exact (neg_neg (data.secondFundamentalForm p v w)).symm

def localMetric (s : Bool) : IntrinsicTensorField D.Double :=
  form data.metric (D.port s)

def localTensor (s : Bool) : IntrinsicTensorField D.Double :=
  tensor (signData data s).secondFundamentalForm (D.port s)

theorem port_overlap (hz : z ∈ (D.port s).source) (ht : z ∈ (D.port (!s)).source) :
    D.port s z ∈ D.O ∧ (D.port (!s) : D.Double → M) =ᶠ[𝓝 z] D.R ∘ D.port s := by
  refine ⟨(D.overlap hz ht).1,?_⟩
  filter_upwards [(D.port s).open_source.eventually_mem hz,
    (D.port (!s)).open_source.eventually_mem ht] with w h₁ h₂
  exact (D.overlap h₁ h₂).2

theorem port_turn_deriv (hz : z ∈ (D.port s).source) (ht : z ∈ (D.port (!s)).source)
    (v : SpatialTangent z) :
    (mfderiv I₃ I₃ (D.port (!s)) z v : SpatialPoint) =
      mfderiv I₃ I₃ D.R (D.port s z) (mfderiv I₃ I₃ (D.port s) z v) := by
  obtain ⟨ho,he⟩ := D.port_overlap hz ht
  have h := he.mfderiv_eq (I:=I₃) (I':=I₃)
  rw [mfderiv_comp z ((D.smooth _ ho).mdifferentiableAt (by simp))
    ((D.port_at hz).mdifferentiableAt (by simp))] at h
  exact DFunLike.congr_fun h v

theorem metric_turn (hz : z ∈ (D.port s).source) (ht : z ∈ (D.port (!s)).source) :
    D.localMetric (!s) z = D.localMetric s z := by
  obtain ⟨ho,he⟩ := D.port_overlap hz ht
  let B : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
  ext v w
  exact (congr (congr (congrArg B he.self_of_nhds) (D.port_turn_deriv hz ht v))
    (D.port_turn_deriv hz ht w)).trans ((D.agreement _ ho).2 _ _)

theorem tensor_null (hz : z ∈ (D.port s).source) (ht : z ∈ (D.port (!s)).source) :
    D.localTensor s z = 0 := by
  have hh := (D.agreement _ (D.port_overlap hz ht).1).1
  have he : (signData data s).secondFundamentalForm (D.port s z) = 0 := by
    cases s
    · exact hh
    change -data.secondFundamentalForm (D.port true z) = _
    rw [hh]
    ext v w
    exact neg_zero (G:=ℝ)
  ext v w
  change (signData data s).secondFundamentalForm (D.port s z) _ _ = _
  rw [he]
  rfl

theorem consistent (hz : z ∈ (D.port s).source) (ht : z ∈ (D.port t).source) :
    D.localMetric t z = D.localMetric s z ∧ D.localTensor t z = D.localTensor s z := by
  by_cases he : s = t
  · subst t; exact ⟨rfl,rfl⟩
  have hh : t = !s := by cases s <;> cases t <;> simp_all
  subst t
  exact ⟨D.metric_turn hz ht,(D.tensor_null ht (by simpa only [Bool.not_not] using hz)).trans
    (D.tensor_null hz ht).symm⟩

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : D.Double} {x : closure U}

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

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem metric_value (hz : z ∈ (D.port s).source) (v w : SpatialTangent z) :
    D.doubled.metric.inner z v w = data.metric.inner (D.port s z)
      (mfderiv I₃ I₃ (D.port s) z v) (mfderiv I₃ I₃ (D.port s) z w) :=
  congrArg (fun h => h v w) (D.even_eq hz)

theorem tensor_value (hz : z ∈ (D.port s).source) (v w : SpatialTangent z) :
    D.doubled.secondFundamentalForm z v w = (signData data s).secondFundamentalForm (D.port s z)
      (mfderiv I₃ I₃ (D.port s) z v) (mfderiv I₃ I₃ (D.port s) z w) :=
  congrArg (fun h => h v w) (D.odd_eq hz)

theorem metric_even (z : D.Double) (v w : SpatialTangent z) :
    D.doubled.metric.inner (D.reflect z) (mfderiv I₃ I₃ D.reflect z v)
      (mfderiv I₃ I₃ D.reflect z w) = D.doubled.metric.inner z v w := by
  obtain ⟨s,hz⟩ := D.port_cover z
  rw [D.metric_value ((D.reflect_mem z s).mpr hz),D.metric_value hz]
  let B : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
  have he := congr (congr (congrArg B (D.port_at_reflect z s)) (D.port_derivative s z hz v))
    (D.port_derivative s z hz w)
  exact he

theorem tensor_odd (z : D.Double) (v w : SpatialTangent z) :
    D.doubled.secondFundamentalForm (D.reflect z) (mfderiv I₃ I₃ D.reflect z v)
      (mfderiv I₃ I₃ D.reflect z w) = -D.doubled.secondFundamentalForm z v w := by
  obtain ⟨s,hz⟩ := D.port_cover z
  rw [D.tensor_value ((D.reflect_mem z s).mpr hz),D.tensor_value hz,sign_flip]
  let B : M → SpatialPoint → SpatialPoint → ℝ :=
    fun p v w => (signData data s).secondFundamentalForm p v w
  exact congrArg Neg.neg (congr (congr (congrArg B (D.port_at_reflect z s))
    (D.port_derivative s z hz v)) (D.port_derivative s z hz w))

def reflection : SheetReflection D.doubled :=
  ⟨D.reflect,D.reflect_twice,D.reflect_smooth,D.metric_even,D.tensor_odd⟩

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem sign_metric (data : SmoothInitialData M) (s : Bool) :
    (signData data s).metric = data.metric := by cases s <;> rfl

theorem inverse_velocity (hp : p ∈ (D.port s).target) (v : SpatialTangent p) :
    (mfderiv I₃ I₃ (D.port s) ((D.port s).symm p)
      (mfderiv I₃ I₃ (D.port s).symm p v) : SpatialPoint) = v :=
  strip_chart_inverse (H:=(D.port s).symm) (D.port_back s) (D.port_smooth s) hp v

def patch (s : Bool) : CommonPatch D.doubled (signData data s) where
  map := D.port s
  smooth := D.port_smooth s
  back := D.port_back s
  metric := by
    intro p hp v w
    rw [D.metric_value ((D.port s).map_target hp),sign_metric]
    let B : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
    have he := congr (congr (congrArg B ((D.port s).right_inv hp)) (D.inverse_velocity hp v))
      (D.inverse_velocity hp w)
    exact he
  tensor := by
    intro p hp v w
    rw [D.tensor_value ((D.port s).map_target hp)]
    let B : M → SpatialPoint → SpatialPoint → ℝ :=
      fun p v w => (signData data s).secondFundamentalForm p v w
    have he := congr (congr (congrArg B ((D.port s).right_inv hp)) (D.inverse_velocity hp v))
      (D.inverse_velocity hp w)
    exact he

def original : CommonPatch D.doubled data := D.patch false
def opposite : CommonPatch D.doubled data.timeReverse := D.patch true

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem fold_mem (z : D.Double) : D.folded z ∈ closure U := project_mem z

theorem close_section (s : Bool) (hp : p ∈ closure U) :
    (D.port s).symm p ∈ closure (D.half s) := by
  rw [D.half_closure]
  change D.inject s p ∈ closedSide U s
  rw [D.inject_positive s hp]
  exact D.place_closed s p

theorem section_side (s : Bool) (hp : p ∈ U) : (D.port s).symm p ∈ D.half s := by
  change D.inject s p ∈ side U s
  rw [D.inject_positive s (subset_closure hp)]
  exact D.place_side s hp

theorem port_closure_iff (hz : z ∈ (D.port s).source) :
    z ∈ closure (D.half s) ↔ D.port s z ∈ closure U := by
  constructor
  · intro hh
    rw [D.half_port hh]
    exact D.fold_mem z
  intro hh
  have hi := D.close_section s hh
  rwa [(D.port s).left_inv hz] at hi

theorem port_side_iff (hz : z ∈ (D.port s).source) : z ∈ D.half s ↔ D.port s z ∈ U := by
  constructor
  · intro hh
    rw [D.half_port (subset_closure hh)]
    exact D.half_fold hh
  intro hh
  have hi := D.section_side s hh
  rwa [(D.port s).left_inv hz] at hi

theorem port_frontier_iff (hz : z ∈ (D.port s).source) :
    z ∈ frontier (D.half s) ↔ D.port s z ∈ frontier U := by
  rw [frontier,frontier,(D.half_open s).interior_eq,D.open_side.interior_eq,
    Set.mem_sdiff,Set.mem_sdiff,D.port_side_iff hz,D.port_closure_iff hz]

theorem port_fixed (hz : z ∈ frontier (D.half s)) : D.port s z ∈ frontier U :=
  (D.port_frontier_iff (D.half_source (frontier_subset_closure hz))).mp hz

theorem cover_closure (z : D.Double) (s : Bool) :
    z ∈ closure (D.half s) ∨ D.reflect z ∈ closure (D.half s) := by
  rcases D.half_split z s with h|h|h
  · exact Or.inl (subset_closure h)
  · exact Or.inr (subset_closure h)
  exact Or.inl (frontier_subset_closure h)

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData
