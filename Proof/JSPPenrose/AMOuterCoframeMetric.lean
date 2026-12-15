import JSPPenrose.AMOuterCoframeLinear

/-! Metric decomposition, normal identities and nonsingularity of the spatial coframe. -/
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

lemma resolve_tangent (v : SpatialTangent x) :
    F.resolve x (F.beta x v,F.alpha x v) = (0,v) := by
  have hh : F.coordinates x (0,v) = (F.beta x v,F.alpha x v) := by
    simp [coordinates]
  rw [← hh,F.resolve_coord]

lemma resolve_normal (x : X) : F.resolve x (F.time.u x,F.normal x) = (1,0) := by
  have hh : F.coordinates x (1,0) = (F.time.u x,F.normal x) := by
    simp [coordinates]
  rw [← hh,F.resolve_coord]

lemma metric (v w : SpatialTangent x) :
    d.metric.inner x v w = ⟪F.alpha x v,F.alpha x w⟫ - F.beta x v * F.beta x w := by
  have hh := congrArg Prod.snd (F.resolve_tangent v)
  simp only [resolve,vector,Prod.snd_add,Prod.smul_snd,Prod.snd_sum] at hh
  have hm := congrArg (fun z => d.metric.inner x z w) hh
  simp only [map_add,map_smul,map_sum,add_apply,sum_apply,smul_apply,smul_eq_mul] at hm
  have ht : ⟪F.alpha x v,F.alpha x w⟫ =
      ∑ i, F.alpha x v i * d.metric.inner x ((F.space i).Y x) w := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    rfl
  rw [ht,F.beta_apply w]
  linarith only [hm]

lemma normal_orthogonal (v : SpatialTangent x) :
    ⟪F.normal x,F.alpha x v⟫ - F.time.u x * F.beta x v = 0 := by
  have hh := congrArg Prod.fst (F.resolve_tangent v)
  simp only [resolve,vector,Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul] at hh
  rw [real_inner_comm]
  simp only [PiLp.inner_apply,Real.inner_apply,F.normal_apply,mul_neg,Finset.sum_neg_distrib]
  linarith only [hh]

lemma normal_unit (x : X) : ⟪F.normal x,F.normal x⟫ - F.time.u x * F.time.u x = -1 := by
  have hh := congrArg Prod.fst (F.resolve_normal x)
  simp only [resolve,vector,Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul,
    F.normal_apply,neg_mul,Finset.sum_neg_distrib] at hh
  simp only [PiLp.inner_apply,Real.inner_apply,F.normal_apply,neg_mul_neg]
  linarith only [hh]

lemma invertible (x : X) : (F.alpha x).IsInvertible := by
  have hi : Function.Injective (F.alpha x).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have hp := d.metric.pos x v hn
    change F.alpha x v = 0 at hv
    rw [F.metric,hv,inner_zero_left] at hp
    nlinarith only [hp,sq_nonneg (F.beta x v)]
  have hr : Module.finrank ℝ (SpatialTangent x) = Module.finrank ℝ E := rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨(LinearEquiv.ofBijective (F.alpha x).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
