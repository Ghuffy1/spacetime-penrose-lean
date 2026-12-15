import JSPPenrose.TwinTensorSupport
import JSPPenrose.TwinFields
import JSPPenrose.TwinCompactness

/-! The two lifted ends have common decay, a compact core, and the same mass flux. -/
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

variable (hr : e.radius ≤ r) (ht : e.outerTail r ⊆ U)
include ht

variable {base : SmoothInitialData M}
    (hm : ∀ p ∈ e.outerTail r, SameNear data base p)
include hm

include hr in
theorem twin_far [T2Space M] (h : RestExterior base e m) :
    ∀ c ∈ ({D.twin hr false,D.twin hr true} : Set (SmoothCoordinateChart D.Double)),
      ∃ L > (0:ℝ), ∃ R : ℝ, ∀ y : SpatialPoint, R < ‖y‖ →
        L*‖y‖^(-(4:ℝ)) ≤ constraintMargin D.doubled (c.chart.symm y) := by
  obtain ⟨L,hL,R,hR⟩ := h.far
  have hh (s : Bool) (y : SpatialPoint) (hy : max r R < ‖y‖) :
      L*‖y‖^(-(4:ℝ)) ≤ constraintMargin D.doubled ((D.twin hr s).chart.symm y) := by
    rw [D.twin_margin hr ht hm s ((le_max_left _ _).trans_lt hy)]
    exact hR y ((le_max_right _ _).trans_lt hy)
  rintro c (rfl|hc)
  · exact ⟨L,hL,max r R,hh false⟩
  · rw [mem_singleton_iff.mp hc]
    exact ⟨L,hL,max r R,hh true⟩

theorem twin_geometry [T2Space M] [ConnectedSpace M] (h : RestExterior base e m) :
    ∃ R > r, ∃ a > (1/2:ℝ),
      PreparedHeightGeometry D.doubled (D.twin hr false) (D.twin hr true) R R a := by
  obtain ⟨R,hR,hc,hk⟩ := D.twin_room hr ht h
  obtain ⟨a,ha,hd,_⟩ := h.decay
  have hK := e.isCompact_compl_outerTail base h.decay (h.boundary.mono e.boundary_subset) hr
  have hu := ht
  have hm' := hm
  rw [← compl_compl (e.outerTail r)] at hu hm'
  exact ⟨R,hR,a,ha,D.twin_disjoint hr ht,by linarith,
    fun _ hy => D.twin_target hr ht false (hR.trans_le hy),
    fun _ hy => D.twin_target hr ht true (hR.trans_le hy),
    D.all_inside,hc,hk,D.twin_decay hr ht hm false hd,D.twin_decay hr ht hm true hd,
    D.twin_support hK hu hm' h.support⟩

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
