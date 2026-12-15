import JSPPenrose.BrayHalfFoldEnd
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

local instance BrayHalfRearMeas : MeasurableSpace M := borel M
local instance BrayHalfRearBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRearDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRearDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


structure Rear (θ : M → ℝ) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ θ
  positive : ∀ p, 0 < θ p
  collar : ∀ p ∈ A.O, θ p = 1

open scoped Classical in
def weight (θ : M → ℝ) (z : A.Double) := if z ∈ A.half true then θ (A.folded z) else 1

variable {A}

theorem Rear.front (h : A.Rear θ) (hz : z ∈ (A.port false).source) : A.weight θ z = 1 := by
  rw [weight]
  split_ifs with hh
  · have hm : z ∉ A.half false := fun hq => ((A.half_other false).symm.subset hh) (subset_closure hq)
    exact h.collar _ ((show z ∈ A.window false from hz).resolve_left hm)
  rfl

theorem Rear.back (h : A.Rear θ) (hz : z ∈ (A.port true).source) :
    A.weight θ z = θ (A.port true z) := by
  rw [weight]
  split_ifs with hh
  · rw [A.half_port (subset_closure hh)]
  have ho : A.folded z ∈ A.O := (show z ∈ A.window true from hz).resolve_left hh
  exact (h.collar _ ((A.room_port hz).mpr ho)).symm

theorem Rear.pos (h : A.Rear θ) (z : A.Double) : 0 < A.weight θ z := by
  unfold weight
  split_ifs
  · exact h.positive _
  exact zero_lt_one

theorem Rear.regular (h : A.Rear θ) : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (A.weight θ) := by
  intro z
  obtain ⟨s,hs⟩ := A.port_cover z
  cases s
  · apply (show ContMDiffAt I₃ 𝓘(ℝ,ℝ) ∞ (fun _ : A.Double => (1:ℝ)) z from
      contMDiffAt_const).congr_of_eventuallyEq
    exact ((A.port false).open_source.eventually_mem hs).mono fun _ hy => h.front hy
  exact ((h.smooth _).comp z (A.port_at hs)).congr_of_eventuallyEq
    (((A.port true).open_source.eventually_mem hs).mono fun _ hy => h.back hy)

def Rear.metric (h : A.Rear θ) : SmoothInitialData A.Double :=
  A.doubled.conformal (A.weight θ) h.regular h.pos

def Rear.target (h : A.Rear θ) (s : Bool) : SmoothInitialData M :=
  if s then data.timeReverse.conformal θ h.smooth h.positive else data

def Rear.patch (h : A.Rear θ) (s : Bool) : CommonPatch h.metric (h.target s) where
  map := A.port s
  smooth := A.port_smooth s
  back := A.port_back s
  metric := by
    intro p hp v w
    unfold metric
    rw [SmoothInitialData.conformal_metric_inner]
    have hm := (A.patch s).metric p hp v w
    change A.doubled.metric.inner ((A.port s).symm p)
      (mfderiv I₃ I₃ (A.port s).symm p v) (mfderiv I₃ I₃ (A.port s).symm p w) = _ at hm
    rw [hm]
    cases s
    · rw [h.front ((A.port false).map_target hp),one_pow,one_mul]
      rfl
    rw [h.back ((A.port true).map_target hp),(A.port true).right_inv hp]
    rfl
  tensor := by
    intro p hp v w
    unfold metric
    rw [SmoothInitialData.conformal_secondFundamentalForm]
    have hm := (A.patch s).tensor p hp v w
    change A.doubled.secondFundamentalForm ((A.port s).symm p)
      (mfderiv I₃ I₃ (A.port s).symm p v) (mfderiv I₃ I₃ (A.port s).symm p w) = _ at hm
    rw [hm]
    cases s
    · rw [h.front ((A.port false).map_target hp),one_pow,one_mul]
      rfl
    rw [h.back ((A.port true).map_target hp),(A.port true).right_inv hp]
    rfl

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
