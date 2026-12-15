import JSPPenrose.AMOuterTrace
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Frame changes for contravariant and covariant tensors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology

open Matrix

def bil (G : V₂) (x y : V₁) : ℝ := d₁ x (mv G y)

def reframe (C G : V₂) : V₂ := fun i j => bil G (C i) (C j)

def Dual (C Y : V₂) : Prop := ∀ i j, ∑ k, C k i * Y k j = eye i j

def compose (G H : V₂) : V₂ := fun i j => ∑ k, G i k * H k j

def squareTrace (G H : V₂) : ℝ := ∑ i, ∑ j, compose G H i j * compose G H j i

def mat (G : V₂) : Matrix I I ℝ := Matrix.of G

variable {C Y : V₂}

theorem mat_bil (G : V₂) (x y : V₁) :
    bil G x y = x ⬝ᵥ (mat G *ᵥ y) := rfl

theorem mat_reframe (C G : V₂) :
    mat (reframe C G) = mat C * mat G * (mat C)ᵀ := by
  ext i j
  change d₁ (C i) (mv G (C j)) = _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,mat,Matrix.of_apply,mv,d₁,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Dual.swap (h : Dual C Y) : Dual Y C := by
  intro i j
  have he : eye i j = eye j i := by simp [eye,eq_comm]
  rw [he,← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Dual.mm (h : Dual C Y) : (mat C)ᵀ * mat Y = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k, C k i * Y k j = _
  rw [h]
  simp [eye,Matrix.one_apply]

theorem Dual.pair (h : Dual C Y) (x y : V₁) :
    d₁ (mv C x) (mv Y y) = d₁ x y := by
  change (mat C *ᵥ x) ⬝ᵥ (mat Y *ᵥ y) = x ⬝ᵥ y
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,h.mm,Matrix.one_mulVec,dotProduct_comm]

theorem Dual.mv (h : Dual C Y) (G : V₂) (x : V₁) :
    Curvature.mv (reframe C G) (Curvature.mv Y x) = Curvature.mv C (Curvature.mv G x) := by
  change mat (reframe C G) *ᵥ mat Y *ᵥ x = mat C *ᵥ mat G *ᵥ x
  rw [mat_reframe,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,h.mm,mul_one]

theorem Dual.bilinear (h : Dual C Y) (G : V₂) (x y : V₁) :
    bil (reframe C G) (Curvature.mv Y x) (Curvature.mv Y y) = bil G x y := by
  unfold bil
  rw [h.mv,h.swap.pair]

theorem Dual.product (h : Dual C Y) (G H : Matrix I I ℝ) :
    (mat C * G * (mat C)ᵀ) * (mat Y * H * (mat Y)ᵀ) =
      mat C * (G * H) * (mat Y)ᵀ := by
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (mat C * G) _ (mat Y),h.mm,mul_one]

theorem Dual.trace (h : Dual C Y) (G : Matrix I I ℝ) :
    Matrix.trace (mat C * G * (mat Y)ᵀ) = Matrix.trace G := by
  rw [Matrix.trace_mul_cycle,h.swap.mm,one_mul]

theorem d₂_trace_product (G H : V₂) :
    d₂ G H = Matrix.trace ((mat G)ᵀ * mat H) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    mat,Matrix.of_apply,d₂,d₁]
  exact Finset.sum_comm

theorem Dual.pair₂ (h : Dual C Y) (G H : V₂) :
    d₂ (reframe C G) (reframe Y H) = d₂ G H := by
  rw [d₂_trace_product,d₂_trace_product,mat_reframe,mat_reframe,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_mul,← Matrix.mul_assoc (mat C) (mat G)ᵀ,h.product,h.trace]

theorem squareTrace_mat (G H : V₂) :
    squareTrace G H = Matrix.trace ((mat G * mat H) * (mat G * mat H)) := by
  simp only [squareTrace,compose,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mat,Matrix.of_apply]

theorem Dual.square (h : Dual C Y) (G H : V₂) :
    squareTrace (reframe C G) (reframe Y H) = squareTrace G H := by
  rw [squareTrace_mat,squareTrace_mat,mat_reframe,mat_reframe,h.product]
  generalize mat G * mat H = X
  rw [Matrix.mul_assoc (mat C * X) (mat Y)ᵀ,← Matrix.mul_assoc (mat Y)ᵀ,
    ← Matrix.mul_assoc (mat Y)ᵀ,h.swap.mm,one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (mat C) X,h.trace]

theorem squareTrace_smul (G H : V₂) (r : ℝ) :
    squareTrace G (r • H) = r^2 * squareTrace G H := by
  have he : mat (r • H) = r • mat H := rfl
  rw [squareTrace_mat,squareTrace_mat,he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul]
  simp [sq,mul_assoc]

end JSPPenrose.AMOuter.Curvature
