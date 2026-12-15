import JSPPenrose.EndJetWeights

/-! Little-oh control of a linear map can be checked on the coordinate basis. Continuous linear maps preserve little-oh estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma project_big (L : G →L[ℝ] J) (h : f =O[𝓕] a) : (fun z => L (f z)) =O[𝓕] a :=
  (IsBigO.of_bound ‖L‖ (Eventually.of_forall fun z => L.le_opNorm (f z))).trans h

lemma project_small (L : G →L[ℝ] J) (h : f =o[𝓕] a) : (fun z => L (f z)) =o[𝓕] a :=
  (IsBigO.of_bound ‖L‖ (Eventually.of_forall fun z => L.le_opNorm (f z))).trans_isLittleO h

lemma basis_le {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] G) : ‖T‖ ≤ ∑ i, ‖T (e i)‖ := by
  apply opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have h := congrArg T (e.sum_repr' v)
  rw [map_sum] at h
  rw [← h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [map_smul,norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by rw [e.orthonormal.1 i,hv,mul_one])

lemma basis_small {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {g : E → E →L[ℝ] G} (h : ∀ i, (fun z => g z (e i)) =o[𝓕] a) :
    g =o[𝓕] a := by
  have hm : (fun z => ∑ i, ‖g z (e i)‖) =o[𝓕] a := by
    let A := fun i z => ‖g z (e i)‖
    have hh : (∑ i, A i) =o[𝓕] a := IsLittleO.sum fun i _ => (h i).norm_left
    exact hh.congr_left fun z => by rw [Finset.sum_apply]
  exact (IsBigO.of_norm_le (fun z => basis_le e (g z))).trans_isLittleO hm

lemma operator_small {g : E → E →L[ℝ] G}
    (h : ∀ v, (fun z => g z v) =o[𝓕] a) : g =o[𝓕] a :=
  basis_small (stdOrthonormalBasis ℝ E) (fun _ => h _)

lemma fixed_big {g : E → G →L[ℝ] J} (h : g =O[𝓕] a) (v : G) :
    (fun z => g z v) =O[𝓕] a :=
  (apply_big (g := g) v).trans h

lemma mul_low (F : E → P) {u v : E → ℝ} (hu : u =o[𝓕] low) (hv : v =O[𝓕] size F) :
    (fun z => u z * v z) =o[𝓕] target F := hu.mul_isBigO hv

lemma mul_high (F : E → P) {u v : E → ℝ} (hu : u =o[𝓕] high) (hv : v =O[𝓕] dataSize F) :
    (fun z => u z * v z) =o[𝓕] target F :=
  weight_cancel F ▸ hu.mul_isBigO hv

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
