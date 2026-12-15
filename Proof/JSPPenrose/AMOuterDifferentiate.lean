import JSPPenrose.AMOuterFrame

/-! First and second derivatives of the graph equation with the highest derivative contracted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {R : Coefficients} {h g : Seq} {A B : V₂} {T : V₃} {x : V₁} {a b : ℝ}

theorem Frame.reg_metric (F : Frame R h A T) :
    ∀ᶠ n in atTop, ∀ i j, Germ (R i j n) 0 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (F.metric i j).reg

theorem pd_equation {n : ℕ} (hR : ∀ i j, Germ (R i j n) 0) (hg : Germ (g n) 0) (i : I) :
    der (equation R g) i n 0 =
      (∑ k, ∑ l, der (R k l) i n 0 * sf g k l n 0) + lap (center R n) (der g i n) := by
  have hf (k l : I) := (hR k l).mul ((hg.pdiff k).pdiff l)
  unfold der pd equation lap center d₂ d₁ hess grad
  rw [partialDerivative_sum _ (fun k _ => (germ_sum (hf k)).diff)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialDerivative_sum _ (fun l _ => (hf k l).diff),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDerivative_mul (hR k l).diff ((hg.pdiff k).pdiff l).diff]
  change _ + _ * pd i (pd l (pd k (g n))) 0 = _ + _ * pd l (pd k (pd i (g n))) 0
  rw [pd_comm (hg.pdiff k) i l,(pd_congr (pd_comm_near hg i k) l).self_of_nhds]

theorem Frame.lap_der (F : Frame R h A T) (hg : J₂ g a x B)
    {z : V₁} (he : J₁ (equation R g) b z) (i : I) :
    Lim (fun n => lap (center R n) (der g i n)) (z i) := by
  have hz : Lim (fun n => ∑ k, ∑ l, der (R k l) i n 0 * sf g k l n 0) 0 := by
    have l := tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun l _ =>
      ((F.metric k l).pdlim i).mul (hg.hlim k l)
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero] at l
    exact l
  have ht := (he.pdlim i).sub hz
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [F.reg_metric,hg.reg] with n hn kn
  change der (equation R g) i n 0 - _ = _
  rw [pd_equation hn kn,add_sub_cancel_left]

def diffError (R : Coefficients) (h : Seq) (i j k l : I) (n : ℕ) : ℝ :=
  sf h k l n 0 * sf (R k l) i j n 0 +
    der (R k l) i n 0 * der (sf h k l) j n 0 +
    der (sf h k l) i n 0 * der (R k l) j n 0

theorem hess_equation {n : ℕ} (hR : ∀ i j, Germ (R i j n) 0) (hg : Germ (h n) 0) (i j : I) :
    sf (equation R h) i j n 0 =
      (∑ k, ∑ l, diffError R h i j k l n) + lap (center R n) (sf h i j n) := by
  have hf (k l : I) := (hR k l).mul ((hg.pdiff k).pdiff l)
  change hess (fun z => ∑ k, ∑ l, R k l n z * sf h k l n z) 0 i j = _
  rw [hess_sum (fun k => germ_sum (hf k))]
  simp only [Finset.sum_apply,lap,center,d₂,d₁]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hess_sum (hf k)]
  simp only [Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hess_mul (hR k l) ((hg.pdiff k).pdiff l)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diffError,ot,grad,hess,sf,der]
  rw [hess_hess hg i j k l]
  ring

end JSPPenrose.AMOuter.Curvature
