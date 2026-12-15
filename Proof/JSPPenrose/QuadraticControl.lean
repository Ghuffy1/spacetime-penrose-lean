import JSPPenrose.ScaledLinearBlend
import JSPPenrose.InverseMetric
import Mathlib.Topology.Instances.Matrix

/-! Calculus of first-order terms with an explicit quadratic error, along an arbitrary filter. -/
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

variable {u v f g : T → ℝ}

abbrev sqScale (b : T → ℝ) := fun t => b t * b t

theorem order_sum {α : Type*} {F : α → T → ℝ} {s : Finset α}
    (h : ∀ i, F i =O[l] b) : (fun t => ∑ i ∈ s, F i t) =O[l] b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (isBigO_zero (E' := ℝ) b l)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem order_bounded_mul (hu : u =O[l] (fun _ => (1:ℝ))) (hv : v =O[l] b) :
    (fun t => u t * v t) =O[l] b := by
  simpa only [one_mul] using hu.mul hv

theorem order_mul_bounded (hu : u =O[l] b) (hv : v =O[l] (fun _ => (1:ℝ))) :
    (fun t => u t * v t) =O[l] b := by
  simpa only [mul_one] using hu.mul hv

structure FirstOrder (l : Filter T) (b u v : T → ℝ) : Prop where
  main : v =O[l] b
  error : (fun t => u t - v t) =O[l] sqScale b

theorem FirstOrder.exact (h : u =O[l] b) : FirstOrder l b u u :=
  ⟨h,by simpa only [sub_self] using (isBigO_zero (E' := ℝ) (sqScale b) l)⟩

theorem FirstOrder.remainder (h : u =O[l] sqScale b) :
    FirstOrder l b u (fun _ => 0) :=
  ⟨isBigO_zero _ _,by simpa only [sub_zero]⟩

theorem FirstOrder.order (h : FirstOrder l b u v) (hb : Tendsto b l (𝓝 0)) :
    u =O[l] b := by
  have he : sqScale b =O[l] b := order_bounded_mul (hb.isBigO_one ℝ) (isBigO_refl _ _)
  exact ((h.error.trans he).add h.main).congr (fun _ => sub_add_cancel _ _) fun _ => rfl

theorem FirstOrder.congr (h : FirstOrder l b u v) (hu : u =ᶠ[l] f) (hv : ∀ t, v t = g t) :
    FirstOrder l b f g := by
  have e : v = g := funext hv
  rw [←e]
  exact ⟨h.main,h.error.congr' (hu.sub (EventuallyEq.refl _ _)) (EventuallyEq.refl _ _)⟩

theorem FirstOrder.add (h : FirstOrder l b u v) (k : FirstOrder l b f g) :
    FirstOrder l b (fun t => u t + f t) (fun t => v t + g t) :=
  ⟨h.main.add k.main,(h.error.add k.error).congr (fun t => by ring) fun _ => rfl⟩

theorem FirstOrder.sub (h : FirstOrder l b u v) (k : FirstOrder l b f g) :
    FirstOrder l b (fun t => u t - f t) (fun t => v t - g t) :=
  ⟨h.main.sub k.main,(h.error.sub k.error).congr (fun t => by ring) fun _ => rfl⟩

theorem FirstOrder.sum {α : Type*} {F G : α → T → ℝ} {s : Finset α}
    (h : ∀ i, FirstOrder l b (F i) (G i)) :
    FirstOrder l b (fun t => ∑ i ∈ s, F i t) (fun t => ∑ i ∈ s, G i t) := by
  refine ⟨order_sum fun i => (h i).main,?_⟩
  simp only [←Finset.sum_sub_distrib]
  exact order_sum fun i => (h i).error

theorem FirstOrder.div (h : FirstOrder l b u v) (c : ℝ) :
    FirstOrder l b (fun t => u t / c) (fun t => v t / c) :=
  ⟨(h.main.const_mul_left c⁻¹).congr (fun _ => by rw [div_eq_mul_inv,mul_comm]) fun _ => rfl,
    (h.error.const_mul_left c⁻¹).congr (fun _ => by ring) fun _ => rfl⟩

theorem FirstOrder.coeff {c : ℝ} (h : FirstOrder l b u v)
    (hb : Tendsto b l (𝓝 0)) (hf : (fun t => f t - c) =O[l] b) :
    FirstOrder l b (fun t => f t * u t) (fun t => c * v t) :=
  ⟨h.main.const_mul_left _,((hf.mul (h.order hb)).add (h.error.const_mul_left c)).congr
    (fun t => by ring) fun _ => rfl⟩

end JSPPenrose.RestCorrection
