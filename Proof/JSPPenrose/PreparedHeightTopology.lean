import JSPPenrose.PreparedHolderSpace
import JSPPenrose.DirichletFieldEvaluation
import JSPPenrose.PreparedHolderPath
import Mathlib.Topology.Maps.Proper.Basic

/-! The height constraint in the intrinsic C¹ topology. The strict
constraint is open, and the weak constraint contains its closure. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open Filter Metric
variable (A : PreparedHolderProblem data) [ConnectedSpace M]

def timeParameter (t : ℝ) := 4 * (1 - t)

theorem timeParameter_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    timeParameter t ∈ Icc (0:ℝ) 4 := by
  unfold timeParameter
  constructor <;> linarith [ht.1,ht.2]

theorem timeParameter_zero : timeParameter 0 = 4 := by norm_num [timeParameter]
theorem timeParameter_one : timeParameter 1 = 0 := by norm_num [timeParameter]

def scalarPath (x : ℝ × A.Input) := A.scalar (timeParameter x.1) x.2

def returnPath (x : ℝ × A.Input) := A.nextField (timeParameter x.1) x.2

def heightPath (x : ℝ × A.Input) (p : A.cut) := A.height (timeParameter x.1) (A.decode x.2) p.val

theorem continuous_heightPath (hs : Continuous A.scalarPath) :
    Continuous (fun x : (ℝ × A.Input) × A.cut => A.heightPath x.1 x.2) := by
  have val : Continuous (fun x : ℝ × A.Input => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  let F := fun x : (ℝ × A.Input) × A.cut => ((A.scalarPath x.1,x.1.2.val),x.2)
  have cF : Continuous F := ((hs.prodMk val).comp continuous_fst).prodMk continuous_snd
  have main := (Field.continuous_height A).comp cF
  simp only [Function.comp_def,F] at main
  exact main

def strictSet : Set (ℝ × A.Input) := {x | A.StrictFloor (timeParameter x.1) (A.decode x.2)}

def closedSet : Set (ℝ × A.Input) := {x | A.ClosedFloor (timeParameter x.1) (A.decode x.2)}

theorem isOpen_strictSet (hs : Continuous A.scalarPath) : IsOpen A.strictSet := by
  let : CompactSpace A.cut := isCompact_iff_compactSpace.mp A.compact
  let bad := {x : (ℝ × A.Input) × A.cut | A.heightPath x.1 x.2 ≤ -A.ε}
  have hbad : IsClosed bad := isClosed_le (A.continuous_heightPath hs) continuous_const
  have equal : A.strictSet = (Prod.fst '' bad)ᶜ := by
    ext x
    constructor
    · intro hx
      rintro ⟨⟨y,q⟩,hy,eq⟩
      change y = x at eq
      subst y
      exact (not_le_of_gt (hx q.val q.property)) hy
    · intro hx q hq
      by_contra! hf
      exact hx ⟨(x,⟨q,hq⟩),hf,rfl⟩
  rw [equal]
  exact (isClosedMap_fst_of_compactSpace _ hbad).isOpen_compl

theorem isClosed_closedSet (hs : Continuous A.scalarPath) : IsClosed A.closedSet := by
  have equal : A.closedSet = ⋂ p : A.cut, {x | -A.ε ≤ A.heightPath x p} := by
    ext x
    exact ⟨fun hx => mem_iInter.mpr fun p => hx p.val p.property,
      fun hx q hq => mem_iInter.mp hx ⟨q,hq⟩⟩
  rw [equal]
  apply isClosed_iInter
  intro p
  have cp : Continuous (fun x : ℝ × A.Input => (x,p)) := continuous_id.prodMk continuous_const
  have fixp := (A.continuous_heightPath hs).comp cp
  simp only [Function.comp_def] at fixp
  exact isClosed_le continuous_const fixp

theorem closure_strict_subset (hs : Continuous A.scalarPath) :
    closure A.strictSet ⊆ A.closedSet :=
  closure_minimal (fun _ h q hq => (h q hq).le) (A.isClosed_closedSet hs)

theorem fixed_norm_le {lower G : ℝ} (hG : 0 ≤ G) (est : A.PathEstimate lower G)
    {x : ℝ × A.Input} (ht : x.1 ∈ Icc (0:ℝ) 1)
    (fixed : A.returnPath x = x.2) (floor : x ∈ A.closedSet) :
    ‖A.scalarPath x‖ ≤ G ∧ ‖x.2‖ ≤ G := by
  have bounds := est _ (timeParameter_mem ht) _
    ((A.nextField_eq_self _ _).mp fixed) floor
  refine ⟨((A.scalarPath x).norm_le_iff hG).mpr ?_,(x.2.val.norm_le_iff hG).mpr ?_⟩
  · intro p hp
    obtain ⟨_,f,_,df,_⟩ := bounds p hp
    exact ⟨f,df⟩
  · intro p hp
    obtain ⟨_,_,z,_,dz⟩ := bounds p hp
    exact ⟨z,dz⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
