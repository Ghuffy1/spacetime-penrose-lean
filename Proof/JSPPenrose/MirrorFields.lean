import JSPPenrose.MirrorSmooth
import JSPPenrose.LocalSmoothMetricPullback

/-! Even metric and odd second fundamental form on the two open charts of the double. -/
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

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
