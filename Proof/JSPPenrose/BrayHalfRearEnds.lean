import JSPPenrose.BrayHalfRear
import JSPPenrose.BrayHalfCrop
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRearEndsMeas : MeasurableSpace M := borel M
local instance BrayHalfRearEndsBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRearEndsDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRearEndsDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


variable {A}

theorem Rear.coordinates (h : A.Rear θ) (he : Tail U c r) (s : Bool) (hx : r < ‖x‖) :
    (A.endChart s c).metricInCoordinates h.metric x =
      c.metricInCoordinates (h.target s) x :=
  (h.patch s).chart_metric (he.lift A s hx)

theorem Rear.zero (h : A.Rear θ) (he : Tail U c r) (hg : Axis.Flat data c r) (s : Bool)
    (hz : z ∈ chartOuterTail (A.endChart s c) r) : h.metric.secondFundamentalForm z = 0 := by
  rw [A.tail_eq _ he.inside] at hz
  have hh := subset_closure hz.1
  have hb : data.secondFundamentalForm (A.port s z) = 0 := by
    rw [A.half_port hh]
    exact hg.zero _ hz.2
  have ht : (signData data s).secondFundamentalForm (A.port s z) = 0 := by
    cases s
    · exact hb
    change -data.secondFundamentalForm (A.port true z) = _
    rw [hb]
    ext v w
    exact neg_zero (G:=ℝ)
  ext v w
  unfold metric
  rw [SmoothInitialData.conformal_secondFundamentalForm,A.tensor_value (A.half_source hh),ht]
  exact mul_zero _

theorem Rear.flat (h : A.Rear θ) (he : Tail U c r) (hg : Axis.Flat data c r) :
    Axis.Flat h.metric (A.endChart false c) r := by
  refine ⟨fun x hx => ?_,fun _ hz => h.zero he hg false hz⟩
  rw [h.coordinates he false hx]
  exact hg.metric x hx

theorem Rear.cylinder (h : A.Rear θ) (he : Tail U c r) (hg : Axis.Flat data c r)
    (hr : ∀ x : SpatialPoint, r < ‖x‖ → θ (c.chart.symm x)^4 = a / ‖x‖^2) :
    Inversion.Cylinder h.metric (A.endChart true c) r a := by
  refine ⟨fun x hx => ?_,fun _ hz => h.zero he hg true hz⟩
  rw [h.coordinates he true hx]
  change θ (c.chart.symm x)^4 • c.metricInCoordinates data x = _
  rw [hr x hx,hg.metric x hx]

theorem Rear.crop_test [T2Space M] [SigmaCompactSpace M] (h : A.Rear θ)
    (he : Tail U c r) (hg : Axis.Flat data c r)
    (hr : ∀ x : SpatialPoint, r < ‖x‖ → θ (c.chart.symm x)^4 = a / ‖x‖^2)
    (ht : 6*r < T) (hs : 6*r < S) : NonpositiveOn h.metric (A.crop c T S) := by
  obtain ⟨P⟩ := he.portal A false
  obtain ⟨Q⟩ := he.portal A true
  exact two_end_test A.all_inside P Q (h.flat he hg) (h.cylinder he hg hr)
    (A.end_disjoint he) ht hs
    (A.end_compact he (by linarith only [ht,he.positive]) (by linarith only [hs,he.positive]))

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
