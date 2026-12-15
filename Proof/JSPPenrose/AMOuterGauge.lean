import JSPPenrose.AMOuterAngle
import JSPPenrose.AMOuterLogSlope

/-! Limiting graph data determined by vertical translation of the prescribed-curvature equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Gauge (R : Coefficients) (h d : Seq) (v : ℕ → V₁) (a : ℕ → ℝ)
    (A : V₂) (T : V₃) (y : V₁) (B : V₂) (w : V₁) (l : ℝ) : Prop extends Frame R h A T where
  ae : d = angle h v a
  pos : ∀ᶠ n in atTop, 0 < d n 0
  vl : ∀ i, Lim (fun n => v n i) (w i)
  dl : Lim (fun n => d n 0) l
  unit : d₁ w w + l^2 = 1
  jet : J₂ (logCtr d) 0 y (B + sqMat A)
  prm : ∀ i j, J₁ (trans v d (R i j)) 0 (0 - (y i • A j + y j • A i))
  src : J₁ (trans v d (equation R h)) 0 0

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem Gauge.logangle (G : Gauge R h d v a A T y B w l) :
    J₂ (logAngle h d) 0 y B :=
  (G.jet.add G.log).rewrite (by simp) (by simp) (by simp)

theorem Gauge.logsym (G : Gauge R h d v a A T y B w l) : Sym B := by
  intro i j
  refine tendsto_nhds_unique (G.logangle.hlim i j) ((G.logangle.hlim j i).congr' ?_)
  exact G.logangle.reg.mono fun _ hz => pd_comm hz i j

theorem Gauge.recover (G : Gauge R h d v a A T y B w l) :
    J₂ d l (l • y) (l • (B + sqMat A + ot y y)) := by
  have he := (J₂.const G.dl).mul G.jet.exp
  refine (he.rewrite (by simp) (by simp) ?_).congr ?_
  · ext; simp [ot]; ring
  · filter_upwards [G.pos,G.smooth] with n hn h
    have hg : Germ (d n) 0 := by rw [G.ae]; exact angle_germ h
    filter_upwards [hg.smooth.continuousAt.eventually (Ioi_mem_nhds hn)] with z hz
    change 0 < d n z at hz
    simp only [logCtr,Real.exp_sub,Real.exp_log hz,Real.exp_log hn]
    exact mul_div_cancel₀ _ hn.ne'

theorem Gauge.side (G : Gauge R h d v a A T y B w l) (hl : l = 0) : J₂ d 0 0 0 := by
  simpa [hl] using G.recover

theorem Gauge.contraction (G : Gauge R h d v a A T y B w l) (hl : l = 0) (i : I) :
    J₁ (fun n p => ∑ j, v n j * sf h i j n p) 0 0 := by
  have he := (J₁.fixed 0).sub ((G.side hl).derivative i)
  refine (he.rewrite (by simp) (by simp)).congr ?_
  filter_upwards [G.smooth] with n hn
  filter_upwards [hn.near] with z hz
  rw [G.ae,angle_deriv hz,sub_sub_cancel]

theorem Gauge.vertical (G : Gauge R h d v a A T y B w l) (hl : l = 0) : mv A w = 0 := by
  ext i
  have ht := J₁.sum fun j => (J₁.const (G.vl j)).mul (G.curv i j)
  have he := tendsto_nhds_unique ht.val (G.contraction hl i).val
  change d₁ (A i) w = 0
  rw [d₁_comm]; exact he

theorem Gauge.third_vertical (G : Gauge R h d v a A T y B w l) (hl : l = 0) (i j : I) :
    ∑ k, w k * T k i j = 0 := by
  have ht := J₁.sum fun k => (J₁.const (G.vl k)).mul (G.curv i k)
  have he := tendsto_nhds_unique (ht.pdlim j) ((G.contraction hl i).pdlim j)
  simp only [smul_zero,zero_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he
  rw [G.sym₃.2 k i]

theorem Gauge.traced_vertical (G : Gauge R h d v a A T y B w l) (hl : l = 0) :
    d₁ w (contract T A) = 0 := by
  simp only [d₁,contract,d₂,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [← mul_assoc,← Finset.sum_mul,G.third_vertical hl,zero_mul]

end JSPPenrose.AMOuter.Curvature
