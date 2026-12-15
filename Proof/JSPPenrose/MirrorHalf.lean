import JSPPenrose.MirrorSmooth

/-! The two open halves have exactly the common seam as their frontier. -/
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
theorem half_connected (s : Bool) : IsConnected (D.half s) := by
  rw [D.half_image]
  exact D.connected.image _ ((D.section_continuous s).mono subset_closure)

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

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
