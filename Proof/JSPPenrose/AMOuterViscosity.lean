import JSPPenrose.AMOuterSlopes

/-! Small-viscosity terms remain negligible under normalised vertical translation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}
variable {s : ℕ → ℝ}

def singular (s : ℕ → ℝ) (d : Seq) (k : ℕ) : Seq :=
  fun n p => s n / (d n p)^k

theorem Slopes.power_eq (S : Slopes h d v a A T y B w l) (s : ℕ → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, (fun p => (s n / (d n 0)^k) * Real.exp (-(k:ℝ) * logCtr d n p))
      =ᶠ[𝓝 0] singular s d k n := by
  filter_upwards [S.germ,S.pos] with n hn hp
  filter_upwards [hn.smooth.continuousAt.eventually (Ioi_mem_nhds hp)] with z hz
  change 0 < d n z at hz
  rw [singular,logCtr,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_sub,
    Real.exp_log hz,Real.exp_log hp,div_pow]
  field_simp

theorem Slopes.small_power (S : Slopes h d v a A T y B w l) {k : ℕ}
    (hs : Lim (fun n => s n / (d n 0)^k) 0) : J₂ (singular s d k) 0 0 0 :=
  ((J₂.const hs).zero_mul ((J₂.fixed (-(k:ℝ))).mul S.jet).exp).congr (S.power_eq _ _)

theorem Slopes.vanish_power (S : Slopes h d v a A T y B w l) {k : ℕ}
    (hs : Lim (fun n => s n / (d n 0)^k) 0)
    (ht : Lim (fun n => s n / (d n 0)^(k+1)) 0) :
    Vanish v d (singular s d k) := by
  have hz := ((S.small_power ht).toJ₁.zero_mul (J₁.fixed (k:ℝ))).zero_mul
    (J₁.sum fun i => (J₁.const (S.vl i)).mul (S.jet.derivative i))
  refine ⟨S.small_power hs,hz.congr ?_⟩
  filter_upwards [S.power_eq s k,S.jet.reg] with n he hn
  filter_upwards [eventually_all.mpr fun i => pd_congr he i,he,hn.near] with p hd hc hp
  have hi (i : I) : v n i * der (singular s d k) i n p =
      -(k:ℝ) * singular s d k n p * (v n i * der (logCtr d) i n p) := by
    unfold der
    rw [← hd i,← hc]
    have hr := ((hasDerivAt_id' (logCtr d n p)).const_mul (-(k:ℝ))).exp.const_mul
      (s n / d n 0 ^ k)
    rw [pd_unary hp hr]
    ring
  unfold Curvature.trans
  simp only [hi,← Finset.mul_sum,singular,pow_succ]
  rw [div_mul_eq_div_div]
  ring

end JSPPenrose.AMOuter.Curvature
