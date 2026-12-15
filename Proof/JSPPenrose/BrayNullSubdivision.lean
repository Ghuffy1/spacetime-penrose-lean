import JSPPenrose.BrayNullStep

/-! Repeated translations by equal small increments and independence of
the number of subdivisions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

variable {n m : ℕ}

def stride (n : ℕ) (v : E) := (n:ℝ)⁻¹ • v

def path (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (n : ℕ) (v : E) : X → X :=
  (step α (stride n v))^[n]

def Fine (r : ℝ) (n : ℕ) (v : E) : Prop := 0 < n ∧ ‖stride n v‖ < r

structure Access (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (r : ℝ) : Prop where
  positive : 0 < r
  room : ∀ p, Room α p r

lemma stride_scale (v : E) (n : ℕ) (hm : 0 < m) :
    m • stride (m*n) v = stride n v := by
  rw [stride,stride,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul,
    mul_inv,mul_inv_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]

lemma stride_full (v : E) (hn : 0 < n) : n • stride n v = v := by
  rw [stride,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)]

lemma fine_exists (hr : 0 < r) (v : E) : ∃ n, Fine r n v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖v‖ / r)
  have hp := (div_nonneg (norm_nonneg _) hr.le).trans_lt hn
  refine ⟨n,by exact_mod_cast hp,?_⟩
  rw [stride,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,
    div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ hr).mp hn

namespace Access
variable (H : Access α r)

def act (H : Access α r) (v : E) := path α (fine_exists H.positive v).choose v

variable [T2Space X]
include H

lemma refine_path (h : Fine r n v) (hm : 0 < m) : path α (m*n) v = path α n v := by
  have he : (step α (stride (m*n) v))^[m] = step α (stride n v) := by
    funext p
    have hh : ‖m • stride (m*n) v‖ < r := by rw [stride_scale v n hm]; exact h.2
    rw [(H.room p).iterate m hh,stride_scale v n hm]
  rw [path,path,iterate_mul,he]

lemma act_eq (h : Fine r n v) : H.act v = path α n v := by
  let m := (fine_exists H.positive v).choose
  have hm : Fine r m v := (fine_exists H.positive v).choose_spec
  change path α m v = path α n v
  rw [← H.refine_path hm h.1,Nat.mul_comm,H.refine_path h hm.1]

lemma act_at (h : Room α p s) (hv : ‖v‖ < s) : H.act v p = step α v p := by
  obtain ⟨n,hn⟩ := fine_exists H.positive v
  have hh : ‖n • stride n v‖ < s := by rwa [stride_full v hn.1]
  rw [H.act_eq hn,path,h.iterate n hh,stride_full v hn.1]

end Access

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

