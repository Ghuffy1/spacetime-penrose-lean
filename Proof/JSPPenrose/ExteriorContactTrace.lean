import JSPPenrose.ExteriorSecondForm

/-! A negative diagonal trace from the joint maximum, with errors for variable elliptic coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem contract_identity (A B : CovariantTensor) (X Y : SecondForm) :
    contract A X - contract B Y =
      diagSum (X-Y) + contract (A-1) (X-Y) + contract (A-B) Y := by
  have hi : diagSum (X-Y) = contract 1 (X-Y) := by
    simp [diagSum,contract,Matrix.one_apply]
  rw [hi]
  simp only [contract,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [formEntry,sub_apply,Matrix.sub_apply]
  ring

theorem trace_estimates {X Y : SecondForm} {l k : ℝ} {e : SpatialPoint}
    (sx : ∀ u v, X u v = X v u) (sy : ∀ u v, Y u v = Y v u)
    (hk : 0 ≤ k) (he : ‖e‖ = 1)
    (hx : ∀ v, X v v ≤ k * ‖v‖^2) (hy : ∀ v, -Y v v ≤ k * ‖v‖^2)
    (hd : ∀ v, X v v - Y v v ≤ 0) (hn : X e e - Y e e ≤ -(4*l/5)) :
    let T := -diagSum (X-Y)
    4*l/5 ≤ 9*T ∧ (∀ i j, |formEntry (X-Y) i j| ≤ T) ∧
      ∀ i j, |formEntry Y i j| ≤ 3*k+T := by
  intro T
  have ht (i) : -T ≤ formEntry (X-Y) i i := by
    have h := Finset.single_le_sum (f:=fun j => -formEntry (X-Y) j j)
      (fun j _ => neg_nonneg.mpr (hd (spatialDirection j))) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at h
    exact neg_le.mp h
  have hq (i j) : |formEntry (X-Y) i j| ≤ T := by
    simpa only [mul_zero,zero_add] using form_entries
      (X:=X-Y) (fun u v => congrArg₂ (· - ·) (sx u v) (sy u v)) le_rfl
      (fun v => by rw [zero_mul]; exact hd v) ht i j
  have hu : - (9*T) ≤ X e e - Y e e := (abs_le.mp (form_unit hq he)).1
  refine ⟨by linarith only [hn,hu],hq,fun i j => ?_⟩
  have hy' (a) : -(k+T) ≤ formEntry (-Y) a a := by
    have hl : -T ≤ formEntry X a a - formEntry Y a a := ht a
    have hb : formEntry X a a ≤ k := by
      simpa only [unit_direction,one_pow,mul_one,formEntry] using hx (spatialDirection a)
    change _ ≤ -formEntry Y a a
    linarith only [hl,hb]
  have ha := form_entries (X:=-Y) (fun u v => congrArg Neg.neg (sy u v)) hk hy hy' i j
  change |-formEntry Y i j| ≤ _ at ha
  rw [abs_neg] at ha
  exact ha.trans_eq (by ring)

theorem trace_contact {A B : CovariantTensor} {X Y : SecondForm} {l k d : ℝ}
    {e : SpatialPoint} (hl : 0 ≤ l) (hk : 0 ≤ k) (he : ‖e‖ = 1)
    (sx : ∀ u v, X u v = X v u) (sy : ∀ u v, Y u v = Y v u)
    (ha : ∀ i j, |(A-1) i j| ≤ 1/1000) (hb : ∀ i j, |(A-B) i j| ≤ d)
    (hd₁ : d ≤ 2/1000) (hd₂ : d*k = l/1000)
    (hx : ∀ v, X v v ≤ k * ‖v‖^2) (hy : ∀ v, -Y v v ≤ k * ‖v‖^2)
    (hd : ∀ v, X v v - Y v v ≤ 0) (hn : X e e - Y e e ≤ -(4*l/5)) :
    contract A X - contract B Y ≤ -(l/20) := by
  let T := -diagSum (X-Y)
  obtain ⟨h,hq,hy'⟩ := trace_estimates sx sy hk he hx hy hd hn
  have hT : 0 ≤ T := by change 4*l/5 ≤ 9*T at h; linarith only [hl,h]
  have ha' := (abs_le.mp (contract_bound ha hq)).2
  have hb' := (abs_le.mp (contract_bound hb hy')).2
  have hdt := mul_le_mul_of_nonneg_right hd₁ hT
  unfold T at hdt
  rw [contract_identity]
  linarith only [ha',hb',hdt,hd₂,h,hl]

end JSPPenrose.FixedProfileJet.Exterior
