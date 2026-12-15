import JSPPenrose.AMOuterCoframe

/-! Completeness of the orthonormal Lorentz frame at a point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Coframe

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable (F : Coframe e d)

def coordinates (x : X) : ℝ × SpatialTangent x →ₗ[ℝ] ℝ × E where
  toFun z := (z.1 * F.time.u x + F.beta x z.2, z.1 • F.normal x + F.alpha x z.2)
  map_add' := by
    intro z z'
    simp only [Prod.fst_add,Prod.snd_add,add_mul,add_smul,map_add,Prod.mk_add_mk]
    congr 1 <;> abel
  map_smul' := by
    intro r z
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_smul,RingHom.id_apply,mul_smul,
      Prod.smul_mk,smul_add,mul_add,mul_assoc]

def vector (R : Potentials d) (x : X) : ℝ × SpatialTangent x := (R.u x,R.Y x)

lemma coord_time (x : X) : F.coordinates x (vector F.time x) = (1,0) := by
  refine Prod.ext ?_ ?_
  · change F.time.u x * F.time.u x + F.beta x (F.time.Y x) = 1
    rw [F.beta_apply]
    linarith only [F.time_unit x]
  ext i
  change (F.time.u x • F.normal x + F.alpha x (F.time.Y x)) i = 0
  rw [PiLp.add_apply,PiLp.smul_apply,F.normal_apply,F.alpha_apply,smul_eq_mul,
    d.metric.symm _ ((F.space i).Y x)]
  linarith only [F.orthogonal x i]

lemma coord_space (x : X) (i : I) :
    F.coordinates x (vector (F.space i) x) = (0,spatialDirection i) := by
  refine Prod.ext ?_ ?_
  · change (F.space i).u x * F.time.u x + F.beta x ((F.space i).Y x) = 0
    rw [F.beta_apply]
    linarith only [F.orthogonal x i]
  ext j
  change ((F.space i).u x • F.normal x + F.alpha x ((F.space i).Y x)) j = spatialDirection i j
  rw [PiLp.add_apply,PiLp.smul_apply,F.normal_apply,F.alpha_apply,smul_eq_mul,
    d.metric.symm _ ((F.space j).Y x)]
  have hh : spatialDirection i j = if i = j then 1 else 0 := by
    simp [spatialDirection,PiLp.single_apply,eq_comm]
  rw [hh]
  linarith only [F.unit_space x i j]

def resolve (x : X) (z : ℝ × E) : ℝ × SpatialTangent x :=
  z.1 • vector F.time x + ∑ i, z.2 i • vector (F.space i) x

lemma coord_resolve (x : X) (z : ℝ × E) : F.coordinates x (F.resolve x z) = z := by
  simp only [resolve,map_add,map_sum,map_smul,F.coord_time,F.coord_space]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  have hexpand (u : E) : u = ∑ i, u i • spatialDirection i := by
    ext i
    simp [spatialDirection,Finset.sum_apply,Pi.single_apply]
  simp only [Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,Prod.snd_sum]
  exact (hexpand z.2).symm

lemma resolve_coord (x : X) (z : ℝ × SpatialTangent x) :
    F.resolve x (F.coordinates x z) = z := by
  have hi : Function.Injective (F.coordinates x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
      (fun y => ⟨_,F.coord_resolve x y⟩)
  exact hi (F.coord_resolve x _)

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
