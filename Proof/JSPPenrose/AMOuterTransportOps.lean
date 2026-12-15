import JSPPenrose.AMOuterTransport

/-! Sums and reciprocals for normalised translation derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {v : ℕ → V₁} {d f g : Seq} {a b e c : ℝ} {x y u w : V₁}

theorem trans_sum {α : Type*} [Fintype α] {f : α → Seq} {n : ℕ} {p : SpatialPoint}
    (hf : ∀ i, Germ (f i n) p) :
    trans v d (fun n z => ∑ i, f i n z) n p = ∑ i, trans v d (f i) n p := by
  simp only [trans,der,pd,partialDerivative_sum _ (fun i _ => (hf i).diff),Finset.mul_sum,
    zero_sub,← Finset.sum_div,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem JW.sum {α : Type*} [Fintype α] {f : α → Seq} {a e : α → ℝ} {x u : α → V₁}
    (h : ∀ i, JW v d (f i) (a i) (x i) (e i) (u i)) :
    JW v d (fun n z => ∑ i, f i n z) (∑ i, a i) (∑ i, x i) (∑ i, e i) (∑ i, u i) := by
  refine ⟨J₁.sum fun i => (h i).toJ₁,(J₁.sum fun i => (h i).move).congr ?_⟩
  filter_upwards [eventually_all.mpr fun i => (h i).reg] with n hn
  filter_upwards [eventually_all.mpr fun i => (hn i).near] with z hz
  exact (trans_sum hz).symm

theorem trans_inv {n : ℕ} {p : SpatialPoint} (hf : Germ (f n) p) (ha : f n p ≠ 0) :
    trans v d (fun n z => (f n z)⁻¹) n p =
      0 - (f n p)⁻¹ * (f n p)⁻¹ * trans v d f n p := by
  have he (i : I) : v n i * pd i (fun z => (f n z)⁻¹) p =
      -((f n p)^2)⁻¹ * (v n i * pd i (f n) p) := by
    rw [pd_unary hf (hasDerivAt_inv ha)]
    ring
  simp only [trans,der,he,← Finset.mul_sum,inv_pow]
  ring

theorem JW.inv_one (h : JW v d f 1 0 0 u) :
    JW v d (fun n z => (f n z)⁻¹) 1 0 0 (0 - u) := by
  have hk := h.toJ₁.inv one_ne_zero
  have hl := (J₁.fixed 0).sub ((hk.mul hk).mul h.move)
  refine ⟨hk.rewrite (by simp) (by simp),(hl.rewrite (by simp) (by simp)).congr ?_⟩
  filter_upwards [h.reg,h.toJ₁.nz one_ne_zero] with n hn kn
  filter_upwards [hn.near,hn.nonzero kn] with z hz kz
  exact (trans_inv hz kz).symm

theorem JW.inv_flat (h : JW v d f 1 0 0 0) : JW v d (fun n z => (f n z)⁻¹) 1 0 0 0 :=
  h.inv_one.rewrite rfl rfl rfl (by simp)

end JSPPenrose.AMOuter.Curvature
