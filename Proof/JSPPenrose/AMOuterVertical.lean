import JSPPenrose.AMOuterGradient

/-! The vertical logarithmic derivative in cylindrical graph limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def vertical (h d : Seq) (v : ℕ → V₁) (i : I) : Seq :=
  fun n p => v n i + d n p * damping h n p * der h i n p

def axial (h d : Seq) (v : ℕ → V₁) : Seq :=
  fun n p => ∑ i, vertical h d v i n p * der (logAngle h d) i n p

def tilted (t h d : Seq) (v : ℕ → V₁) : Seq :=
  fun n p => t n p * (axial h d v n p * axial h d v n p)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem Gauge.axial_exists (G : Gauge R h d v a A T y B w l) :
    ∃ r x c, JL (center R) (axial h d v) r x c := by
  have he (i : I) := (J₂.const (G.vl i)).add ((G.recover.mul G.damping).mul (G.slope i))
  exact ⟨_,_,_,JL.sum fun i => ((he i).lap G.coeff).mul (G.jacobi_der i) G.coeff⟩

theorem Gauge.vert_limit (G : Gauge R h d v a A T y B w l) (hl : l = 0) (i : I) :
    JL (center R) (Curvature.vertical h d v i) (w i) 0 0 := by
  have hz : JL (center R) d 0 0 0 := ((G.side hl).lap G.coeff).rewrite rfl rfl (by simp [tr_exp])
  have he := (JL.const (R:=center R) (G.vl i)).add
    ((hz.zero_mul G.dampingLap G.coeff).zero_mul (G.derivative i) G.coeff)
  exact he.rewrite (by simp) (by simp) (by simp)

theorem Gauge.axial (G : Gauge R h d v a A T y B w l) (hl : l = 0) :
    JL (center R) (Curvature.axial h d v) (d₁ y w) (mv B w)
      (-2 * d₁ y (mv B w)) := by
  have he := JL.sum fun i => (G.vert_limit hl i).mul (G.jacobi_der i) G.coeff
  refine he.rewrite (d₁_comm _ _) ?_ ?_
  · ext k
    simp only [smul_zero,zero_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mv,d₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.logsym i k,mul_comm]
  · have hz (x : V₁) : d₁ 0 x = 0 := by simp [d₁]
    simp only [mul_zero,hz,add_zero,zero_add]
    rw [G.logsym.mv, d₁_comm (mv B y) w]
    have ht := G.traced_vertical hl
    calc
      _ = -2 * d₁ w (mv B y) - 2 * d₁ w (contract T A) := by
        unfold d₁
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ht]; ring

theorem Gauge.tilted (G : Gauge R h d v a A T y B w l) {t : Seq} {b : ℝ}
    (ht : JL (center R) t (tilt b) 0 0) (hc : b = 1 ∨ l = 0) :
    JL (center R) (Curvature.tilted t h d v)
      (tilt b * d₁ y w ^ 2) ((2 * tilt b * d₁ y w) • mv B w)
      (2 * tilt b * d₁ (mv B w) (mv B w) - 4 * tilt b * d₁ y w * d₁ y (mv B w)) := by
  rcases hc with rfl|hl
  · have hz : tilt 1 = 0 := by norm_num [tilt]
    rw [hz] at ht ⊢
    obtain ⟨_,_,_,he⟩ := G.axial_exists
    exact (ht.zero_mul (he.mul he G.coeff) G.coeff).rewrite (by simp) (by simp) (by simp)
  · have he := G.axial hl
    refine (ht.mul (he.mul he G.coeff) G.coeff).rewrite (by ring) ?_ ?_
    · ext; simp; ring
    · have hz (x : V₁) : d₁ 0 x = 0 := by simp [d₁]
      rw [hz]
      ring

end JSPPenrose.AMOuter.Curvature
