import JSPPenrose.BrayHalfFoldAtlas
import JSPPenrose.TwoChartSmooth

/-! The smooth atlas on the double.
Adapted from MirrorDouble, MirrorSmooth, MirrorHalf for open sets with arbitrary components. -/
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
variable (D : BrayFold data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

def Double (_D : BrayFold data U) := SheetDouble.Space U

instance doubleTopology : TopologicalSpace D.Double := inferInstanceAs (TopologicalSpace (SheetDouble.Space U))
instance doubleHausdorff [T2Space M] : T2Space D.Double := SheetDouble.t2 D.open_side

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

theorem port_cover (z : D.Double) : ∃ s, z ∈ (D.port s).source := D.cover z

theorem all_inside (z : D.Double) : (𝓡∂ 3).IsInteriorPoint z := by
  have hz := (D.smoothCover.cover z).choose_spec
  exact D.inside ((D.port _).map_source hz)

theorem no_boundary : (𝓡∂ 3).boundary D.Double = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).mp (D.all_inside z)

theorem reflect_twice (z : D.Double) : D.reflect (D.reflect z) = z := flip_twice z

theorem port_at_reflect (z : D.Double) (s : Bool) :
    D.port (!s) (D.reflect z) = D.port s z := D.flip_chart z s

theorem reflect_mem (z : D.Double) (s : Bool) :
    D.reflect z ∈ (D.port (!s)).source ↔ z ∈ (D.port s).source := D.flip_source z s

theorem port_at (hz : z ∈ (D.port s).source) : ContMDiffAt I₃ I₃ ∞ (D.port s) z :=
  (D.port_smooth s).contMDiffAt ((D.port s).open_source.mem_nhds hz)

theorem port_back_at (hp : p ∈ (D.port s).target) :
    ContMDiffAt I₃ I₃ ∞ (D.port s).symm p :=
  (D.port_back s).contMDiffAt ((D.port s).open_target.mem_nhds hp)

theorem reflect_smooth : ContMDiff I₃ I₃ ∞ D.reflect := by
  intro z
  obtain ⟨s,hz⟩ := D.port_cover z
  have ht : D.port s z ∈ (D.port (!s)).target := (D.port s).map_source hz
  apply ((D.port_back_at ht).comp z (D.port_at hz)).congr_of_eventuallyEq
  filter_upwards [(D.port s).open_source.eventually_mem hz] with w hw
  rw [Function.comp_apply,← D.port_at_reflect w s,
    (D.port (!s)).left_inv ((D.reflect_mem _ _).mpr hw)]

theorem port_derivative (s : Bool) (z : D.Double) (hz : z ∈ (D.port s).source)
    (v : SpatialTangent z) :
    (mfderiv I₃ I₃ (D.port (!s)) (D.reflect z) (mfderiv I₃ I₃ D.reflect z v) : SpatialPoint) =
      mfderiv I₃ I₃ (D.port s) z v := by
  have he : D.port (!s) ∘ D.reflect = D.port s := funext fun y => D.port_at_reflect y s
  have h := mfderiv_comp z ((D.port_at ((D.reflect_mem _ _).mpr hz)).mdifferentiableAt (by simp))
    (D.reflect_smooth.mdifferentiableAt (by simp))
  rw [he] at h
  exact DFunLike.congr_fun h.symm v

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

def sectionMap (s : Bool) : M → D.Double := D.place s
def closedHalf (s : Bool) : Set D.Double := closedSide U s

theorem section_continuous (s : Bool) : ContinuousOn (D.sectionMap s) (closure U) :=
  D.place_continuous s

theorem half_image (s : Bool) : D.half s = D.sectionMap s '' U := by
  ext z
  constructor
  · intro hz
    exact ⟨D.folded z,hz.2,D.place_project hz.1⟩
  rintro ⟨p,hp,rfl⟩
  exact D.place_side s hp

theorem half_open (s : Bool) : IsOpen (D.half s) := side_open D.open_side s
theorem half_closure (s : Bool) : closure (D.half s) = D.closedHalf s := by
  refine Subset.antisymm (closure_minimal (fun _ hz => hz.1) (side_closed D.open_side s)) ?_
  intro z hz
  have hc : D.folded z ∈ closure U := project_mem z
  have hh := ((D.section_continuous s _ hc).mono (subset_closure (s:=U))).mem_closure_image hc
  have he : D.sectionMap s (D.folded z) = z := D.place_project hz
  rwa [he,← D.half_image] at hh

theorem half_source (hz : z ∈ closure (D.half s)) : z ∈ (D.port s).source :=
  D.closed_in_window s ((D.half_closure s).subset hz)

theorem half_port (hz : z ∈ closure (D.half s)) : D.port s z = D.folded z :=
  D.read_pos ((D.half_closure s).subset hz)

theorem half_mem (hz : z ∈ closure (D.half s)) :
    z ∈ D.half s ↔ D.folded z ∈ U :=
  ⟨fun h => h.2,fun h => ⟨(D.half_closure s).subset hz,h⟩⟩

theorem half_fold (hz : z ∈ D.half s) : D.folded z ∈ U := hz.2

theorem half_other (s : Bool) : (closure (D.half s))ᶜ = D.half (!s) := by
  rw [D.half_closure]
  exact closedSide_compl U s

theorem half_flip (z : D.Double) (s : Bool) :
    D.reflect z ∈ D.half (!s) ↔ z ∈ D.half s := by
  change SheetDouble.flip U z ∈ side U (!s) ↔ z ∈ side U s
  simp only [side,mem_inter_iff,mem_preimage,flip_closed,flip_project]

theorem half_disjoint (hz : z ∈ D.half s) : D.reflect z ∉ D.half s := by
  have hh := (D.half_flip z s).mpr hz
  rw [← D.half_other s] at hh
  exact fun hp => hh (subset_closure hp)

theorem half_split (z : D.Double) (s : Bool) :
    z ∈ D.half s ∨ D.reflect z ∈ D.half s ∨ z ∈ frontier (D.half s) := by
  by_cases hu : z ∈ D.half s
  · exact Or.inl hu
  by_cases hc : z ∈ closure (D.half s)
  · exact Or.inr (Or.inr ⟨hc,fun hi => hu (interior_subset hi)⟩)
  have ht := (D.half_flip z (!s)).mpr ((D.half_other s).subset hc)
  rw [Bool.not_not] at ht
  exact Or.inr (Or.inl ht)

theorem half_fixed (hz : z ∈ frontier (D.half s)) : D.reflect z = z := by
  apply (flip_fixed (U:=U) z).mpr
  intro hp
  exact hz.2 ((D.half_open s).interior_eq.symm.subset ((D.half_mem hz.1).mpr hp))

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData
