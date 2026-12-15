import JSPPenrose.MirrorTransition
import JSPPenrose.TwoChartSmooth

/-! The double is a connected smooth manifold modeled in interior three-dimensional charts. -/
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
variable (D : MirrorCollar data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

def Double (_D : MirrorCollar data U) := SheetDouble.Space U

instance doubleTopology : TopologicalSpace D.Double := inferInstanceAs (TopologicalSpace (SheetDouble.Space U))
instance doubleHausdorff [T2Space M] : T2Space D.Double := SheetDouble.t2 D.open_side

instance doubleConnected : ConnectedSpace D.Double := by
  have : ConnectedSpace (closure U) := isConnected_iff_connectedSpace.mp D.connected.closure
  obtain ⟨p,hp⟩ := D.nonempty
  exact ReflectedDouble.connected (B:=seam U)
    ⟨⟨p,frontier_subset_closure hp⟩,fun h => hp.2 (D.open_side.interior_eq.symm.subset h)⟩

instance doubleSigma [SigmaCompactSpace M] : SigmaCompactSpace D.Double := by
  have : SigmaCompactSpace (closure U) := isClosed_closure.sigmaCompactSpace
  change SigmaCompactSpace (SheetDouble.Space U)
  apply isSigmaCompact_univ_iff.mp
  rw [← side_closed_union U false]
  exact (isSigmaCompact_range (lift_continuous U false)).union
    (isSigmaCompact_range (lift_continuous U true))

def port (s : Bool) : OpenPartialHomeomorph D.Double M := D.chart s
def reflect : D.Double ≃ₜ D.Double := SheetDouble.flip U
def folded : ContinuousMap D.Double M := ⟨project U,project_continuous U⟩
def half (s : Bool) : Set D.Double := side U s

theorem transition_smooth (s t : Bool) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((D.port s).symm.trans (D.port t))
      ((D.port s).symm.trans (D.port t)).source := by
  intro p hp
  have hd : p ∈ (D.chart s).target := hp.1
  have hx := (D.chart s).map_target hd
  have hy : (D.chart s).symm p ∈ (D.chart t).source := hp.2
  by_cases ht : s = t
  · subst t
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_id (I:=𝓡∂ 3)).congr_of_eventuallyEq
    filter_upwards [(D.chart s).open_target.eventually_mem hd] with y h
    exact (D.chart s).right_inv h
  have hts : t = !s := by cases t <;> cases s <;> simp_all
  subst t
  have he := D.transition hx hy
  have ho := (D.overlap hx hy).1
  rw [(D.chart s).right_inv hd] at he ho
  exact ((D.smooth p ho).congr_of_eventuallyEq he).contMDiffWithinAt

def smoothCover : TwoChartCover M D.Double :=
  ⟨D.port,fun z => D.cover z,D.transition_smooth⟩

instance doubleCharted : ChartedSpace (EuclideanHalfSpace 3) D.Double := D.smoothCover.charts
instance doubleManifold : IsManifold (𝓡∂ 3) ∞ D.Double := D.smoothCover.manifold

theorem port_smooth (s : Bool) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (D.port s) (D.port s).source :=
  D.smoothCover.forward s

theorem port_back (s : Bool) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (D.port s).symm (D.port s).target :=
  D.smoothCover.backward s

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
