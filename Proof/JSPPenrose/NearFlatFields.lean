import JSPPenrose.QuadraticControl

/-! Metric and tensor jets at moving evaluation points. Invertibility and inverse-metric control follow from convergence to Euclidean space. -/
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

variable {T : Type*} {l : Filter T} {b : T → ℝ}

def toTensor (A : Field) : TensorField := fun y => Matrix.of fun i j => A i j y

def entries (G : TensorField) : Field := fun i j x => G x i j

theorem Regular.tensor {A : Field} (h : Regular A) : ContDiff ℝ ∞ (toTensor A) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  exact fun j => h i j

theorem order_add_limit {u : T → ℝ} {c : ℝ} (h : (fun t => u t - c) =O[l] b)
    (hb : Tendsto b l (𝓝 0)) : Tendsto u l (𝓝 c) := by
  simpa only [sub_add_cancel,zero_add] using (h.trans_tendsto hb).add (tendsto_const_nhds (x := c))

structure NearFlat (l : Filter T) (b : T → ℝ) (G K : T → Field) (x : T → E) : Prop where
  small : Tendsto b l (𝓝 0)
  metric : ∀ t, Regular (G t)
  tensor : ∀ t, Regular (K t)
  symG : ∀ t, Symmetric (G t)
  symK : ∀ t, Symmetric (K t)
  zero : ∀ i j, (fun t => G t i j (x t) - (1 : CovariantTensor) i j) =O[l] b
  first : ∀ k i j, (fun t => ∂ₑ k (G t i j) (x t)) =O[l] b
  second : ∀ a k i j, (fun t => ∂ₑ a (∂ₑ k (G t i j)) (x t)) =O[l] b
  form : ∀ i j, (fun t => K t i j (x t)) =O[l] b
  formDeriv : ∀ a i j, (fun t => ∂ₑ a (K t i j) (x t)) =O[l] b

variable {G K : T → Field} {x : T → E} (h : NearFlat l b G K x)
include h

theorem NearFlat.metric_limit :
    Tendsto (fun t => toTensor (G t) (x t)) l (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  exact fun j => order_add_limit (h.zero i j) h.small

theorem NearFlat.det_eventually :
    ∀ᶠ t in l, (toTensor (G t) (x t)).det ≠ 0 := by
  have he : Continuous (fun A : CovariantTensor => A.det) := continuous_id.matrix_det
  have hd : Tendsto (fun t => (toTensor (G t) (x t)).det) l (𝓝 1) := by
    simpa only [Function.comp_def,Matrix.det_one] using
      he.continuousAt.tendsto.comp h.metric_limit
  exact hd.eventually (isOpen_compl_singleton.mem_nhds (show (1:ℝ) ≠ 0 from one_ne_zero))

theorem NearFlat.inverse_limit :
    Tendsto (fun t => (toTensor (G t) (x t))⁻¹) l (𝓝 1) := by
  have hi := continuousAt_matrix_inv (1:CovariantTensor)
    (by simp only [Ring.inverse_eq_inv',Matrix.det_one]; exact continuousAt_inv₀ one_ne_zero)
  simpa [Function.comp_def] using! hi.tendsto.comp h.metric_limit

theorem NearFlat.inverse_order (i j : I) :
    (fun t => (toTensor (G t) (x t))⁻¹ i j) =O[l] fun _ => (1:ℝ) :=
  (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.inverse_limit i) j).isBigO_one ℝ

theorem NearFlat.inverse_difference (i j : I) :
    (fun t => (toTensor (G t) (x t))⁻¹ i j - (1 : CovariantTensor) i j) =O[l] b := by
  have he : (fun t => ∑ k, (toTensor (G t) (x t))⁻¹ i k *
      (G t k j (x t) - (1 : CovariantTensor) k j)) =O[l] b :=
    order_sum fun k => order_bounded_mul (h.inverse_order i k) (h.zero k j)
  apply he.neg_left.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [h.det_eventually] with t ht
  have hd := congrArg (fun A : CovariantTensor => A i j) (inverse_sub_one_eq _ ht)
  simpa only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply,toTensor,Matrix.of_apply] using hd.symm

end JSPPenrose.RestCorrection
