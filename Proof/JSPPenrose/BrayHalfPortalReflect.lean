import JSPPenrose.BrayHalfPortalMetric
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

local instance BrayHalfPortalReflectMeas : MeasurableSpace M := borel M
local instance BrayHalfPortalReflectBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Portal
variable {P : Portal c r} {Q : Portal d R} {F : SpatialPoint → ℝ} {H : SpatialPoint → SpatialPoint}


structure Model (r : ℝ) (F : SpatialPoint → ℝ) (H : SpatialPoint → SpatialPoint) : Prop where
  smooth : ∀ x, r < ‖x‖ → ContDiffAt ℝ ∞ F x
  far : ∀ x, 1/2 ≤ |F x| → 2*r < ‖x‖
  regular : ∀ x, |F x| = 1 → fderiv ℝ F x ≠ 0
  mirror : ∀ x, wallBand (F x) → F (H x) = turn (F x)
  fixed : ∀ x, |F x| = 1 → H x = x
  involutive : ∀ x, wallBand (F x) → H (H x) = x
  reflect : ∀ x, wallBand (F x) → ContDiffAt ℝ ∞ H x

variable (P) (D : Model r F H)

include P in
theorem Model.target (h : Model r F H) (hx : wallBand (F x)) :
    H x ∈ c.chart.target := by
  have hv := hx.turn_mem
  rw [← h.mirror _ hx] at hv
  exact P.target _ ((by linarith only [P.positive] : r ≤ 2*r).trans_lt (h.far _ hv.1.le))

theorem Model.room (h : Model r F H) (hp : wallBand (P.value F p)) :
    p ∈ chartOuterTail c (2*r) ∧ wallBand (F (c.chart p)) := by
  have hs : p ∈ chartOuterTail c r := by
    by_contra hn
    exact hp.not_zero (P.value_zero hn F)
  have ht : p ∈ chartOuterTail c (2*r) :=
    ⟨hs.1,h.far _ (hp.1.le.trans (P.value_le p F))⟩
  rw [P.value_one ht] at hp
  exact ⟨ht,hp⟩

include P in
theorem Model.next (h : Model r F H) (hx : wallBand (F (c.chart p))) :
    move c H p ∈ chartOuterTail c (2*r) := by
  have ht := h.target P hx
  refine ⟨c.chart.map_target ht,?_⟩
  change 2*r < ‖c.chart (c.chart.symm (H (c.chart p)))‖
  rw [c.chart.right_inv ht]
  apply h.far
  rw [h.mirror _ hx]
  exact hx.turn_mem.1.le

def Agrees (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (F : SpatialPoint → ℝ) (H : SpatialPoint → SpatialPoint) : Prop :=
  ∀ p ∈ c.chart.source, wallBand (F (c.chart p)) → FlipAgreement data (move c H) p

def wall (ha : Agrees data c F H) : Wall data where
  v := P.value F
  R := move c H
  smooth := P.value_smooth D.smooth
  regular := by
    intro p hp
    have hm := D.room P (p:=p) (by unfold wallBand; rw [hp]; norm_num)
    rw [P.value_one hm.1] at hp
    exact regular_at hm.1.1 (P.value_smooth D.smooth) (P.value_local hm.1 F) (D.regular _ hp)
  mirror := by
    intro p hp
    obtain ⟨hs,hf⟩ := D.room P hp
    rw [P.value_one (D.next P hf),P.value_one hs]
    change F (c.chart (c.chart.symm (H (c.chart p)))) = _
    rw [c.chart.right_inv (D.target P hf),D.mirror _ hf]
  fixed := by
    intro p hp
    have hm := D.room P (p:=p) (by unfold wallBand; rw [hp]; norm_num)
    rw [P.value_one hm.1] at hp
    change c.chart.symm (H (c.chart p)) = _
    rw [D.fixed _ hp,c.chart.left_inv hm.1.1]
  involutive := by
    intro p hp
    obtain ⟨hs,hf⟩ := D.room P hp
    unfold move
    simp only [comp_apply,c.chart.right_inv (D.target P hf),D.involutive _ hf,c.chart.left_inv hs.1]
  reflect := by
    intro p hp
    obtain ⟨hs,hf⟩ := D.room P hp
    exact move_smooth hs.1 (D.target P hf) (D.reflect _ hf)
  agreement := by
    intro p hp
    obtain ⟨hs,hf⟩ := D.room P hp
    exact ha p hs.1 hf

end Portal

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
