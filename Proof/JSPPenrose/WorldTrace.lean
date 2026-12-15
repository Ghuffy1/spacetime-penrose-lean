import JSPPenrose.CodazziProjection

/-! The trace in time and spatial coordinates, computed through the moving frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

def timeDir : V := (1,0)
def spaceDir (i : I) : V := (0,spatialDirection i)

def worldTrace (L : V → V) := (L timeDir).1 + ∑ i, (L (spaceDir i)).2 i

theorem worldTrace_add (A B : V → V) :
    worldTrace (fun u => A u + B u) = worldTrace A + worldTrace B := by
  simp only [worldTrace,Prod.fst_add,Prod.snd_add,PiLp.add_apply,Finset.sum_add_distrib]
  ring

theorem worldTrace_sum (A : I → V → V) :
    worldTrace (fun u => ∑ i, A i u) = ∑ i, worldTrace (A i) := by
  rw [show (fun u => ∑ i, A i u) = ∑ i, A i from funext fun _ => (Finset.sum_apply _ _ _).symm]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [worldTrace]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,← ih]
    exact worldTrace_add _ _

theorem world_split (u : V) : u = u.1 • timeDir + ∑ i, u.2 i • spaceDir i := by
  apply Prod.ext
  · simp [timeDir,spaceDir,Prod.fst_sum]
  · simpa [timeDir,spaceDir,Prod.snd_sum] using (direction_sum u.2).symm

theorem worldTrace_rank (f : V →ₗ[ℝ] ℝ) (w : V) :
    worldTrace (fun u => f u • w) = f w := by
  have he := congrArg f (world_split w)
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at he
  simpa only [worldTrace,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,mul_comm]
    using he.symm

theorem component_linear (F : SliceFrame) (x : E) (i : I) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ w, F.component x w i = f w :=
  ⟨⟨⟨fun w => F.component x w i,fun v w => component_add v w i⟩,
     fun c v => component_smul c v i⟩,fun _ => rfl⟩

theorem SliceBasis.trace (h : SliceBasis F x) (L : V →ₗ[ℝ] V) :
    worldTrace L = -lor (L (F.normal x)) (F.normal x) +
      ∑ i, F.component x (L (F.tangent i x)) i := by
  obtain ⟨f,hf⟩ := lor_map (F.normal x)
  choose a ha using component_linear F x
  have he : (⇑L) = fun u => (-f) u • L (F.normal x) +
      ∑ i, a i u • L (F.tangent i x) := by
    funext u
    have hu := congrArg L (h.resolve u)
    simpa only [map_add,map_smul,map_sum,LinearMap.neg_apply,hf,ha] using hu
  calc
    worldTrace L = worldTrace (fun u => (-f) u • L (F.normal x) +
      ∑ i, a i u • L (F.tangent i x)) := congrArg worldTrace he
    _ = _ := by
      rw [worldTrace_add,worldTrace_sum (fun i u => a i u • L (F.tangent i x))]
      rw [worldTrace_rank (-f)]
      simp only [worldTrace_rank,LinearMap.neg_apply,hf,ha]

end JSPPenrose.RestCorrection
