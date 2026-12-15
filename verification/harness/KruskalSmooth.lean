import JSPPenrose.MathlibChallenge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A single regular spacetime metric

The dimensionless radius `y = r / (2m)` is a smooth function of `t = -U V`
on the full Kruskal region `t > -1`. The metric and its first derivative are
evaluated by the same rule on both sides of either horizon.
-/
noncomputable section
namespace PenroseSpec.Kruskal

open Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "KSpace" => (ℝ × ℝ) × V
local notation "I₃" => 𝓡∂ 3

def law (y : ℝ) : ℝ := (y-1) * Real.exp y
lemma law_smooth : ContDiff ℝ ∞ law := by unfold law; fun_prop

lemma law_deriv (y : ℝ) : HasDerivAt law (y * Real.exp y) y := by
  convert ((hasDerivAt_id' y).sub_const 1).mul (Real.hasDerivAt_exp y) using 1
  · rfl
  ring

theorem increasing : StrictMonoOn law (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) law_smooth.continuous.continuousOn ?_
  intro y hy
  rw [interior_Ioi] at hy
  rw [(law_deriv y).deriv]
  exact mul_pos hy (Real.exp_pos _)

theorem radius_exists {t : ℝ} (ht : -1 < t) : ∃ y, 0 < y ∧ law y = t := by
  have ha : law 0 = -1 := by simp [law]
  have hp : 0 ≤ 1 + |t| := by positivity
  have hb : t ≤ law (1+|t|) := by
    unfold law
    rw [add_comm,add_sub_cancel_right]
    exact (le_abs_self t).trans (le_mul_of_one_le_right (abs_nonneg t)
      (Real.one_le_exp (by linarith)))
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hp law_smooth.continuous.continuousOn
    (show t ∈ Icc (law 0) (law (1+|t|)) from ⟨ha.trans_le ht.le,hb⟩)
  refine ⟨y,hy.1.lt_of_ne ?_,he⟩
  intro h
  exact ht.ne (ha.symm.trans ((congrArg law h).trans he))

def radius (t : ℝ) := if h : -1 < t then (radius_exists h).choose else 0

theorem radius_spec {t : ℝ} (ht : -1 < t) : 0 < radius t ∧ law (radius t) = t := by
  rw [radius,dite_eq_left ht]
  exact (radius_exists ht).choose_spec

theorem radius_unique {t y : ℝ} (ht : -1 < t) (hy : 0 < y) (he : law y = t) :
    radius t = y := increasing.injOn (radius_spec ht).1 hy ((radius_spec ht).2.trans he.symm)

lemma smooth_at_value {y : ℝ} (hy : 0 < y) (ht : -1 < law y) :
    ContDiffAt ℝ ∞ radius (law y) := by
  have h := law_smooth.contDiffAt (x := y)
  have hd := (law_deriv y).hasFDerivAt_equiv (by positivity)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hj := h.to_localInverse hd hn
  have hs : ∀ᶠ u in 𝓝 (law y), law (h.localInverse hd hn u) = u :=
    (h.hasStrictFDerivAt hd hn).eventually_right_inverse
  have hp : 0 < h.localInverse hd hn (law y) := by rw [h.localInverse_apply_image]; exact hy
  apply hj.congr_of_eventuallyEq
  filter_upwards [hs,hj.continuousAt.eventually (lt_mem_nhds hp),lt_mem_nhds ht] with u hu hv hw
  exact radius_unique hw hv hu

theorem radius_smooth {t : ℝ} (ht : -1 < t) : ContDiffAt ℝ ∞ radius t := by
  obtain ⟨hy,he⟩ := radius_spec ht
  rw [← he] at ht ⊢
  exact smooth_at_value hy ht

/-- Coefficient of dU ⊗ dV + dV ⊗ dU, and of the unit sphere. -/
def cross (m t : ℝ) := -(8*m^2 / (radius t * Real.exp (radius t)))
def angular (m t : ℝ) := (2*m*radius t)^2

theorem smooth (m : ℝ) {t : ℝ} (ht : -1 < t) :
    ContDiffAt ℝ ∞ (cross m) t ∧ ContDiffAt ℝ ∞ (angular m) t := by
  have h := radius_smooth ht
  have hp := (radius_spec ht).1
  unfold cross angular
  constructor <;> fun_prop (disch := positivity)

theorem normalization (m : ℝ) (hm : 0 < m) {t : ℝ} (ht : -1 < t) :
    let r := 2*m*radius t
    0 < r ∧ (r/(2*m)-1)*Real.exp (r/(2*m)) = t ∧
      2*cross m t = -(32*m^3 / r)*Real.exp (-(r/(2*m))) ∧ angular m t = r^2 := by
  have hp := (radius_spec ht).1
  dsimp only
  rw [mul_div_cancel_left₀ _ (by positivity : 2*m ≠ 0)]
  refine ⟨by positivity,(radius_spec ht).2,?_,rfl⟩
  rw [cross,Real.exp_neg]
  field_simp
  ring

def value (p : KSpace) := -(p.1.1*p.1.2)
def tangentValue (p v : KSpace) := -(v.1.1*p.1.2 + p.1.1*v.1.2)
def metric (m : ℝ) (p : KSpace) := pairing (cross m (value p)) (angular m (value p))
def variation (m : ℝ) (p : KSpace) (u v w : KSpace) :=
  tangentValue p u * pairing (deriv (cross m) (value p)) (deriv (angular m) (value p)) v w

lemma signs {m t : ℝ} (hm : 0 < m) (ht : -1 < t) :
    cross m t < 0 ∧ 0 < angular m t := by
  have hr := (radius_spec ht).1
  unfold cross angular
  constructor <;> first | positivity | exact neg_lt_zero.mpr (by positivity)

theorem lorentz (m : ℝ) (p v : KSpace) :
    metric m p v v =
      (-2*cross m (value p))*(((v.1.2-v.1.1)/2)^2-((v.1.2+v.1.1)/2)^2) +
      angular m (value p)*‖v.2‖^2 := by
  rw [metric,pairing,real_inner_self_eq_norm_sq]
  ring

lemma product_rate (p u : KSpace) :
    HasDerivAt (fun t : ℝ => value (p+t • u)) (tangentValue p u) 0 := by
  have h (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t*b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  simpa [value,tangentValue,Pi.neg_def,Pi.mul_def] using! ((h p.1.1 u.1.1).mul (h p.1.2 u.1.2)).neg

lemma derivative_pair (b c r : ℝ → ℝ) (a d u : ℝ) (dr : HasDerivAt r u 0)
    (db : DifferentiableAt ℝ b (r 0)) (dc : DifferentiableAt ℝ c (r 0)) :
    HasDerivAt (fun t : ℝ => b (r t) * a + c (r t) * d)
      (u * (deriv b (r 0) * a + deriv c (r 0) * d)) 0 := by
  have h := ((db.hasDerivAt.comp 0 dr).mul_const a).add ((dc.hasDerivAt.comp 0 dr).mul_const d)
  convert h using 1
  · rfl
  ring

theorem metric_rate (m : ℝ) {p : KSpace} (hp : -1 < value p) (u v w : KSpace) :
    HasDerivAt (fun t : ℝ => metric m (p+t • u) v w) (variation m p u v w) 0 := by
  obtain ⟨hc,ha⟩ := smooth m hp
  have he : value (p+(0:ℝ) • u) = value p := by simp
  have hb : DifferentiableAt ℝ (cross m) (value (p+(0:ℝ) • u)) := by
    rw [he]
    exact hc.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (angular m) (value (p+(0:ℝ) • u)) := by
    rw [he]
    exact ha.differentiableAt (by simp)
  have h := derivative_pair (cross m) (angular m) (fun t : ℝ => value (p+t • u))
    (v.1.1*w.1.2 + v.1.2*w.1.1) ⟪v.2,w.2⟫ _ (product_rate p u) hb hd
  rw [he] at h
  exact h

/-- Twice the future normal pairing of the covariant acceleration. The
ambient radial component of a spherical acceleration pairs to zero because
the normal itself is tangent to the sphere factor. -/
def bending (m : ℝ) (G : V → KSpace) (z : V) (n : KSpace) (v : V) :=
  let D := fun y => fderiv ℝ G y v
  2 * metric m (G z) (fderiv ℝ D z v) n +
    2 * variation m (G z) (D z) (D z) n - variation m (G z) n (D z) (D z)

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X]

/-- One set of tensor equations for every point, also when U or V vanishes. -/
def atPoint (d : Data X) (m : ℝ) (A : X → KSpace) (p : X) (n : KSpace) :=
  let y := A p
  (0 < n.1.1 ∧ 0 < n.1.2) ∧ metric m y n n = -1 ∧ ⟪y.2,n.2⟫ = 0 ∧
  (∀ v : T p,
    let w := mfderiv I₃ 𝓘(ℝ,KSpace) A p v
    metric m y n w = 0 ∧ ⟪y.2,w.2⟫ = 0) ∧
  (∀ v w : T p, d.g.inner p v w = metric m y
    (mfderiv I₃ 𝓘(ℝ,KSpace) A p v) (mfderiv I₃ 𝓘(ℝ,KSpace) A p w)) ∧
  ∃ (c : X → V) (G : V → KSpace), chartAtPoint c p ∧ ContDiffAt ℝ ∞ G (c p) ∧
    A =ᶠ[𝓝 p] G ∘ c ∧
    ∀ v w : T p,
      let u := mfderiv I₃ 𝓘(ℝ,V) c p v
      let t := mfderiv I₃ 𝓘(ℝ,V) c p w
      let Q := bending m G (c p) n
      d.k p v w = (Q u + Q t - Q (u+t))/4

def realization (d : Data X) (m : ℝ) : Prop :=
  0 < m ∧ ∃ (A N : X → KSpace),
    IsProperMap A ∧ Topology.IsClosedEmbedding A ∧ ContMDiff I₃ 𝓘(ℝ,KSpace) ∞ A ∧
    (∀ p, Function.Injective (mfderiv I₃ 𝓘(ℝ,KSpace) A p)) ∧
    (∀ p, -1 < value (A p) ∧ ‖(A p).2‖ = 1) ∧
    (∀ p ∈ (I₃).interior X, (A p).1.1 < 0 ∧ 0 < (A p).1.2) ∧
    (∀ p ∈ (I₃).boundary X, (A p).1.1 ≤ 0 ∧ 0 ≤ (A p).1.2 ∧ value (A p) = 0) ∧
    ContMDiff I₃ 𝓘(ℝ,KSpace) ∞ N ∧ (∀ p, atPoint d m A p (N p))

def statement : Prop :=
  ∀ (M : Type u) [_a : TopologicalSpace M] [_b : T2Space M] [_c : ConnectedSpace M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (data : Data M) (chart : EndChart M), assumptions data chart →
    (∃ E P, fluxes data chart E P) ∧ ∀ E P, fluxes data chart E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin data / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin data / (16 * Real.pi)) →
      (mass E P = 0 ∧ flatSlice data) ∨ realization data (mass E P))

end PenroseSpec.Kruskal
