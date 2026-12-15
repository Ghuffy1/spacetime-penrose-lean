import JSPPenrose.AMOuterTranslation

/-! The first two contractions of the logarithmic Jacobi equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem mv_add (A B : V₂) (y : V₁) : mv (A + B) y = mv A y + mv B y := by
  ext i
  exact d₁_add_left _ _ _

theorem Gauge.jacobi (G : Gauge R h d v a A T y B w l) :
    J₁ (equation R (logCtr d)) (-(d₁ y y)) ((-2 : ℝ) • mv B y) := by
  have hc : Sym (B + sqMat A) := by
    intro i j; simp only [Pi.add_apply,G.logsym i j,sqMat_sym A i j]
  have ht := (G.src.sub G.moved).sub (quadratic_limit G.toFrame G.jet hc)
  refine (ht.rewrite (by simp) ?_).congr ?_
  · rw [mv_add]
    ext; simp
  · filter_upwards [G.pos,G.reg_metric,G.smooth] with n hp hr hs
    have hd : Germ (d n) 0 := by rw [G.ae]; exact angle_germ hs
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (hr i j).near,
      hs.near,hd.nonzero hp.ne'] with z hz hs' hd'
    exact (trans_equation hs' hz G.ae hd').symm

theorem Gauge.jacobi_trace (G : Gauge R h d v a A T y B w l) :
    tr B = -(d₂ A A + d₁ y y) := by
  have h := tendsto_nhds_unique (G.jet.lap G.coeff).ll G.jacobi.val
  have ha : tr (B + sqMat A) = tr B + d₂ A A := by
    rw [← sqMat_tr A]
    exact d₂_add_left _ _ _
  rw [ha] at h
  linarith

theorem Gauge.jacobi_der (G : Gauge R h d v a A T y B w l) (i : I) :
    JL (center R) (der (logAngle h d) i) (y i) (B i)
      (-2 * mv B y i - 2 * contract T A i) := by
  have ht : JL (center R) (der (logCtr d) i) (y i) ((B + sqMat A) i) (-2 * mv B y i) :=
    ⟨G.jet.derivative i,G.lap_der G.jet G.jacobi i⟩
  have hz := ht.add (G.log_deriv i)
  refine (hz.rewrite (by simp) (by simp) (by ring)).congr ?_
  filter_upwards [G.jet.reg,G.log.reg] with n hn kn
  filter_upwards [hn.near,kn.near] with z hz kz
  exact (pd_add hz kz i).symm

end JSPPenrose.AMOuter.Curvature
