import JSPPenrose.AMOuterSmall
import JSPPenrose.AMOuterGauge

/-! Rescaled graph height and centred logarithmic slope limits prior to using the graph equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Slopes (h d : Seq) (v : ℕ → V₁) (a : ℕ → ℝ)
    (A : V₂) (T : V₃) (y : V₁) (B : V₂) (w : V₁) (l : ℝ) : Prop where
  smooth : Reg h
  slope : ∀ i, J₂ (der h i) 0 (A i) (T i)
  ae : d = angle h v a
  pos : ∀ᶠ n in atTop, 0 < d n 0
  vl : ∀ i, Lim (fun n => v n i) (w i)
  dl : Lim (fun n => d n 0) l
  unit : d₁ w w + l^2 = 1
  jet : J₂ (logCtr d) 0 y (B + sqMat A)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem Slopes.germ (S : Slopes h d v a A T y B w l) : Reg d :=
  S.smooth.mono fun _ hn => by rw [S.ae]; exact angle_germ hn

theorem Slopes.sym (S : Slopes h d v a A T y B w l) : Sym A := by
  intro i j
  refine tendsto_nhds_unique ((S.slope i).pdlim j) (((S.slope j).pdlim i).congr' ?_)
  exact S.smooth.mono fun _ hz => pd_comm hz i j

theorem Slopes.trans (S : Slopes h d v a A T y B w l) (i : I) :
    JW v d (der h i) 0 (A i) (y i) ((B + sqMat A) i) := by
  refine ⟨(S.slope i).toJ₁,(S.jet.derivative i).congr ?_⟩
  filter_upwards [S.smooth,S.pos,S.germ] with n hn hp hd
  filter_upwards [hn.near,hd.nonzero hp.ne'] with p hz hk
  rw [S.ae] at hk ⊢
  exact (trans_der hz hk i).symm

theorem Slopes.control (S : Slopes h d v a A T y B w l) (i : I) : Controlled v d (der h i) :=
  controlled (S.slope i) (S.trans i).move

theorem Slopes.ctr (S : Slopes h d v a A T y B w l) : Controlled v d d := by
  have ha : Lim a l := by
    have hh := J₁.sum fun i => (J₁.const (S.vl i)).mul (S.slope i).toJ₁
    have ht := S.dl.add hh.val
    simp only [mul_zero,Finset.sum_const_zero,add_zero] at ht
    refine ht.congr' <| Eventually.of_forall fun n => ?_
    rw [S.ae,angle,sub_add_cancel]
  have h := (Controlled.const (v:=v) (d:=d) ha).sub
    (Controlled.sum fun i => (Controlled.const (S.vl i)).mul (S.control i))
  rw [show d = _ from S.ae] at h ⊢
  exact h

theorem Slopes.stretch (S : Slopes h d v a A T y B w l) :
    J₂ (Curvature.stretch h) 1 0 (sqMat A + sqMat A) := by
  have hq := J₂.sum fun i => (S.slope i).flat_prod (S.slope i)
  have hh := (J₂.fixed 1).add hq
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,sum_outer S.sym,add_zero,zero_add] at hh
  exact hh

theorem Slopes.move_stretch (S : Slopes h d v a A T y B w l) :
    ∃ z, JW v d (Curvature.stretch h) 1 0 0 z := by
  have ht := (JW.fixed 1).add (JW.sum fun i => (S.trans i).mul (S.trans i))
  simp only [zero_mul,mul_zero,zero_smul,zero_add,Finset.sum_const_zero,add_zero] at ht
  exact ⟨_,ht⟩

end JSPPenrose.AMOuter.Curvature
