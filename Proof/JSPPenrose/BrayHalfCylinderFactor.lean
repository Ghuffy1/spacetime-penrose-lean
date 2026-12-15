import JSPPenrose.BrayHalfCylinderRadial
import JSPPenrose.BrayHalfRearPair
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

local instance BrayHalfCylinderFactorMeas : MeasurableSpace M := borel M
local instance BrayHalfCylinderFactorBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfCylinderFactorDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfCylinderFactorDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

namespace Cylindrical
variable {A} {t : ℝ}


def factor (c : SmoothCoordinateChart M) (r : ℝ) :=
  extendEnd c 1 (fun z => profile r ‖z‖)

theorem factor_at (hp : p ∈ c.chart.source) (r : ℝ) :
    factor c r p = profile r ‖c.chart p‖ :=
  (extendEnd_source _ _ _ hp).self_of_nhds

theorem factor_pos (c : SmoothCoordinateChart M) (hr : 0 < r) (p : M) :
    0 < factor c r p := by
  unfold factor extendEnd
  split
  · exact profile_pos hr _
  exact zero_lt_one

theorem factor_one (hr : 0 < r) (hp : p ∉ chartOuterTail c r) :
    factor c r p = 1 := by
  unfold factor extendEnd
  split
  · rename_i hs
    have hh : ‖c.chart p‖ ≤ r := le_of_not_gt fun hq => hp ⟨hs,hq⟩
    exact profile_one hr (by linarith)
  rfl

theorem factor_near (he : Tail U c r) (hp : p ∉ chartOuterTail c r) :
    factor c r =ᶠ[𝓝 p] fun _ => 1 := by
  by_cases hs : p ∈ c.chart.source
  · have hh : ‖c.chart p‖ ≤ r := le_of_not_gt fun hq => hp ⟨hs,hq⟩
    filter_upwards [c.chart.open_source.eventually_mem hs,
      (c.chart.continuousAt hs).norm.eventually_lt_const
        (show ‖c.chart p‖ < 3*r by linarith only [he.positive,hh])] with y hy hy'
    rw [factor_at hy]
    exact profile_one he.positive hy'
  exact (he.proper _ hs).mono fun _ hy => factor_one he.positive hy

theorem factor_smooth (he : Tail U c r) : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (factor c r) := by
  intro p
  by_cases hp : p ∈ chartOuterTail c r
  · have hr : 0 < ‖c.chart p‖ := he.positive.trans hp.2
    have hc : ContDiffAt ℝ ∞ (fun z => profile r ‖z‖) (c.chart p) :=
      (profile_smooth he.positive).contDiffAt.comp _ (contDiffAt_norm ℝ (norm_pos_iff.mp hr))
    exact (hc.contMDiffAt.comp p (c.chart_smooth.contMDiffAt
      (c.chart.open_source.mem_nhds hp.1))).congr_of_eventuallyEq (extendEnd_source _ _ _ hp.1)
  exact contMDiffAt_const.congr_of_eventuallyEq (factor_near he hp)

theorem rear (he : Tail U c r) (ha : Disjoint A.O (chartOuterTail c r)) :
    A.Rear (factor c r) :=
  ⟨factor_smooth he,factor_pos _ he.positive,fun _ hp =>
    factor_one he.positive (Set.disjoint_left.mp ha hp)⟩

theorem factor_fourth (he : Tail U c r) (hx : 4*r < ‖x‖) :
    factor c r (c.chart.symm x) ^ 4 = radius r 0 ^ 2 / ‖x‖^2 := by
  have ht := he.target x (by linarith only [hx,he.positive])
  rw [factor_at (c.chart.map_target ht),c.chart.right_inv ht,profile_fourth he.positive hx.le]

theorem pair [T2Space M] [SigmaCompactSpace M] (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (hn : data.volume (frontier U) = 0)
    (he : Tail U c r) (ha : Disjoint A.O (chartOuterTail c r)) (hg : Axis.Flat data c r) :
    ∃ f g, PairTest data (data.conformal (factor c r) (factor_smooth he) (factor_pos c he.positive))
      U (cube c (25*r)) (ballSide c (25*r)) f g := by
  have hr : r ≤ 4*r := by linarith only [he.positive]
  have ht : 6*(4*r) < 25*r := by linarith only [he.positive]
  have hf : Axis.Flat data c (4*r) :=
    ⟨fun x hx => hg.metric x (hr.trans_lt hx),fun _ hp => hg.zero _ (tail_mono c hr hp)⟩
  exact (rear he ha).pair hi hn (he.mono hr) hf (fun _ hx => factor_fourth he hx) ht ht

end Cylindrical

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
