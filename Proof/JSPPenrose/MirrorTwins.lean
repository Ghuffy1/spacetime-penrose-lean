import JSPPenrose.SelectedDouble

/-! Matched exterior charts supported on opposite sides of the double. -/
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

open AsymptoticEnd OuterAtlas
variable {e : AsymptoticEnd M} {r b m : ℝ} {y : SpatialPoint}

def tailChart (e : AsymptoticEnd M) {r : ℝ} (hr : e.radius ≤ r) : SmoothCoordinateChart M where
  chart := e.chart.restrOpen (e.outerTail r) (e.outerTail_isOpen hr)
  chart_smooth := e.chart_smooth.mono (fun _ hp => hp.1)
  inverse_smooth := e.inverse_smooth.mono (fun _ hp => hp.1)

theorem tail_source (hr : e.radius ≤ r) :
    (tailChart e hr).chart.source = e.outerTail r :=
  inter_eq_right.mpr (e.outerTail_subset_source hr)

theorem tail_target (hr : e.radius ≤ r) (hy : r < ‖y‖) :
    y ∈ (tailChart e hr).chart.target :=
  ⟨by rw [e.chart_target]; exact hr.trans_lt hy,y,hy,rfl⟩

variable (hr : e.radius ≤ r)
def twin (s : Bool) := (D.patch s).chart (tailChart e hr)

theorem twin_exchange :
    D.reflection.Exchanges (D.twin hr false) (D.twin hr true) := by
  constructor
  · intro z
    change (D.reflect z ∈ (D.port true).source ∧
      D.port true (D.reflect z) ∈ (tailChart e hr).chart.source) ↔
      (z ∈ (D.port false).source ∧ D.port false z ∈ (tailChart e hr).chart.source)
    exact and_congr (D.reflect_mem z false) (by rw [← D.port_at_reflect z false]; rfl)
  exact fun z _ => congrArg (tailChart e hr).chart (D.port_at_reflect z false)

theorem twin_source (s : Bool) (z : D.Double) :
    z ∈ (D.twin hr s).chart.source ↔ z ∈ (D.port s).source ∧ D.port s z ∈ e.outerTail r := by
  rw [← tail_source hr]
  rfl

variable (ht : e.outerTail r ⊆ U)
include ht

theorem twin_half (s : Bool) : (D.twin hr s).chart.source ⊆ D.half s := by
  intro z hz
  obtain ⟨hs,hm⟩ := (D.twin_source hr _ _).mp hz
  exact (D.port_side_iff hs).mpr (ht hm)

theorem twin_disjoint : Disjoint (D.twin hr false).chart.source (D.twin hr true).chart.source := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hh := (D.half_other false).symm.subset (D.twin_half hr ht true hz')
  exact hh (subset_closure (D.twin_half hr ht false hz))

theorem twin_target (s : Bool) (hy : r < ‖y‖) : y ∈ (D.twin hr s).chart.target :=
  ⟨tail_target hr hy,Or.inl (ht ⟨y,hy,rfl⟩)⟩

theorem twin_inverse (s : Bool) (hy : r < ‖y‖) :
    (D.twin hr s).chart.symm y = D.sectionMap s (e.chart.symm y) :=
  D.inject_positive s (subset_closure (ht ⟨y,hy,rfl⟩))

theorem twin_tail (s : Bool) (hy : r < ‖y‖) :
    (D.twin hr s).chart.symm y ∈ D.half s := D.section_side s (ht ⟨y,hy,rfl⟩)

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
