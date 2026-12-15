import JSPPenrose.PlaneADM

/-! The orthonormal spacetime frame and its induced fields on a three-dimensional slice. -/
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


abbrev World := ℝ × E
local notation "V" => World

def lor (v w : V) : ℝ := ⟪v.2,w.2⟫ - v.1 * w.1

theorem lor_comm (v w : V) : lor v w = lor w v := by
  rw [lor,lor,real_inner_comm,mul_comm]

theorem lor_add (u v w : V) : lor (u+v) w = lor u w + lor v w := by
  simp only [lor,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem lor_sub (u v w : V) : lor (u-v) w = lor u w - lor v w := by
  simp only [lor,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
  ring

theorem lor_smul (c : ℝ) (v w : V) : lor (c • v) w = c * lor v w := by
  simp only [lor,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
  ring

theorem lor_map (w : V) : ∃ L : V →ₗ[ℝ] ℝ, ∀ u, L u = lor u w :=
  ⟨⟨⟨fun u => lor u w,fun a b => lor_add a b w⟩,fun c v => lor_smul c v w⟩,fun _ => rfl⟩

theorem lor_sum {α : Type*} (s : Finset α) (X : α → V) (w : V) :
    lor (∑ i ∈ s, X i) w = ∑ i ∈ s, lor (X i) w := by
  obtain ⟨L,he⟩ := lor_map w
  simp only [← he,map_sum]

theorem lor_add_right (u v w : V) : lor u (v+w) = lor u v + lor u w := by
  rw [lor_comm,lor_add,lor_comm v,lor_comm w]

theorem lor_smul_right (c : ℝ) (u v : V) : lor u (c • v) = c * lor u v := by
  rw [lor_comm,lor_smul,lor_comm v]

theorem lor_sum_right {α : Type*} (s : Finset α) (X : α → V) (w : V) :
    lor w (∑ i ∈ s, X i) = ∑ i ∈ s, lor w (X i) := by
  rw [lor_comm,lor_sum]
  exact Finset.sum_congr rfl fun i _ => lor_comm _ _

def spacePart {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : I) (f : E → Y) (x : E) : Y := fderiv ℝ f x (spatialDirection i)

structure SliceFrame where
  tangent : I → E → V
  normal : E → V
  spin : I → E → V → V

def SliceFrame.cov (F : SliceFrame) (i : I) (Y : E → V) (x : E) :=
  spacePart i Y x + F.spin i x (Y x)

def SliceFrame.metric (F : SliceFrame) : TensorField := fun x => Matrix.of fun i j =>
  lor (F.tangent i x) (F.tangent j x)

def SliceFrame.form (F : SliceFrame) : TensorField := fun x => Matrix.of fun i j =>
  -lor (F.cov i (F.tangent j) x) (F.normal x)

end JSPPenrose.RestCorrection
