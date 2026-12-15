import JSPPenrose.BrayHalfShellSelection

/-! Replacing the test function by its selected constant in the signed scalar term. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}

variable {P : SpatialPoint → ℝ} {A ε : ℝ}

def potential (U : Set SpatialPoint) (P f : SpatialPoint → ℝ) :=
  ∫ x in U, P x * (f x)^2

theorem potential_bound_aux (hR : 0 < R) (ht : 0 < t) (hA : A*R^2 ≤ t)
    (hp : |a| ≤ A) (b m : ℝ) :
    m^2*a - 2*t/R^2*(b-m)^2 - A^2*R^2/t*m^2 ≤ a*b^2 := by
  have h1 : -t ≤ a*R^2 := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hp).1 (sq_nonneg R)]
  have h2 : a^2 ≤ A^2 := sq_le_sq.mpr (hp.trans (le_abs_self _))
  have h3 := mul_nonneg (show 0 ≤ t + a*R^2 by linarith) (sq_nonneg (b-m))
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ R^4 * m^2 by positivity)
  field_simp
  linarith [sq_nonneg (t*(b-m) + R^2*a*m), mul_nonneg ht.le h3]

theorem potential_bound (hR : 0 < R) (ht : 0 < t) (hA : A*R^2 ≤ t)
    (hu : Bornology.IsBounded U) (hm : MeasurableSet U) (hc : ContinuousOn P (closure U))
    (hp : ∀ x ∈ U, |P x| ≤ A) (hf : Continuous f) (m : ℝ) :
    m^2 * (∫ x in U, P x) - 2*t/R^2 * osc U f m -
      volume.real U * (A^2*R^2/t*m^2) ≤ potential U P f := by
  have hi : IntegrableOn P U volume := (hc.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
  have hj : IntegrableOn (fun x => P x * (f x)^2) U volume := ((hc.mul (hf.pow 2).continuousOn).integrableOn_compact
    hu.isCompact_closure).mono_set subset_closure
  have hk := integrable_osc hu hf m
  have hl : IntegrableOn (fun _ => A^2*R^2/t*m^2) U :=
    (continuousOn_const.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
  have hd : IntegrableOn (fun x => m^2*P x - 2*t/R^2 * (f x-m)^2) U volume :=
    (hi.const_mul (m^2)).sub (hk.const_mul (2*t/R^2))
  rw [potential,osc,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hk.const_mul _),
    ← smul_eq_mul (volume.real U), ← setIntegral_const,
    ← integral_sub hd hl]
  exact setIntegral_mono_on (hd.sub hl) hj hm
    (fun x hx => potential_bound_aux hR ht hA (hp x hx) _ _)

theorem transition_vol (hR : 0 < R) :
    volume.real (transition R) = R^3 * volume.real (band (1/2) 1) := by
  simpa only [transition,mul_one_div,mul_one] using
    scale_vol (a:=1/2) (b:=1) hR

theorem transition_bound (hR : 0 < R) (hC : 0 < C) (he : 0 < ε)
    (hA : A*R^2 ≤ ε/(4*C)) (hA' : A^2*R^5 * volume.real (band (1/2) 1) ≤ ε*(ε/(4*C)))
    (hc : ContinuousOn P (closure (transition R)))
    (hp : ∀ x ∈ transition R, |P x| ≤ A)
    (hf : Continuous f) (hg : Continuous g) (hs : Selection ρ t C R r f g m) :
    m^2 * ((∫ x in transition R, P x) - ε) - ε * store (R*ρ) R f g ≤
      potential (transition R) P f + potential (transition R) P g := by
  let δ := ε / (4*C)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ := potential_bound hR hd hA (band_bdd _ _) (band_meas _ _) hc hp hf m
  have h₂ := potential_bound hR hd hA (band_bdd _ _) (band_meas _ _) hc hp hg 0
  have hw : volume.real (transition R) * (A^2*R^2/δ*m^2) ≤ ε * m^2 := by
    rw [transition_vol hR]
    calc
      _ = (A^2*R^5 * volume.real (band (1/2) 1)/δ) * m^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr hA') (sq_nonneg _)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hs.first hs.second)
    (by positivity : 0 ≤ 2*δ/R^2)
  have heq : 2*δ/R^2 * (C*R^2*store (R*ρ) R f g + C*R^2*store (R*ρ) R f g) =
      ε * store (R*ρ) R f g := by
    unfold δ
    field_simp
    ring
  rw [heq] at hsum
  unfold transition at *
  linarith

end JSPPenrose.BrayHalf.Shell
