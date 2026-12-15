import JSPPenrose.BrayHalfCones
import JSPPenrose.EnergyFluxLimit

/-! The outer annulus outweighs any contribution from a fixed compact core.
The comparison uses actual coordinate spheres and Euclidean volume. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

theorem positive_tail {F : ℝ → ℝ} {S T d D : ℝ}
    (hi : IntegrableOn F (Ioi 0)) (hS : 0 < S) (hT : S < T)
    (hc : ∀ r ∈ Ioc (0:ℝ) S, -D*T ≤ F r)
    (hm : ∀ r ∈ Ioc S T, d*T ≤ F r) (hp : ∀ r ∈ Ioi T, 0 ≤ F r)
    (hg : D*S < d*(T-S)) : 0 < ∫ r in Ioi (0:ℝ), F r := by
  have h₁ : IntegrableOn F (Ioc 0 S) := hi.mono_set Ioc_subset_Ioi_self
  have h₂ : IntegrableOn F (Ioi S) := hi.mono_set (Ioi_subset_Ioi hS.le)
  have h₃ : IntegrableOn F (Ioc S T) := h₂.mono_set Ioc_subset_Ioi_self
  have h₄ : IntegrableOn F (Ioi T) := h₂.mono_set (Ioi_subset_Ioi hT.le)
  have ha := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    h₁ measurableSet_Ioc hc
  have hb := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    h₃ measurableSet_Ioc hm
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hS.le,smul_eq_mul] at ha
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hT.le,smul_eq_mul] at hb
  rw [← Ioc_union_Ioi_eq_Ioi hS.le,setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi h₁ h₂,
    ← Ioc_union_Ioi_eq_Ioi hT.le,setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi h₃ h₄]
  linarith only [ha,hb,setIntegral_nonneg (μ := volume) measurableSet_Ioi hp,
    mul_lt_mul_of_pos_right hg (hS.trans hT)]

variable {ι : Type*} [Fintype ι] {a R : ℝ} {w : ι → ℝ} {C : ι → ℝ}
  {L : ι → ℝ≥0} {P Q : ι → Profile}

theorem score_on_sphere (P : ι → Profile) (w : ι → ℝ) (R a : ℝ)
    {r : ℝ} (hr : 0 < r) :
    coordinateSphereIntegral r (score R a w P) =
      max (R-r) 0 * coordinateSphereIntegral r (fun x => (blend a w P x)^4) := by
  unfold coordinateSphereIntegral score cone
  have hv (v : SpatialUnitSphere) := mem_sphere_zero_iff_norm.mp v.property
  simp only [norm_smul,Real.norm_of_nonneg hr.le,hv,mul_one]
  rw [integral_const_mul]
  ring

theorem sphere_upper {r M : ℝ} (hr : 0 < r) (hf : ∀ x : SpatialPoint, ‖x‖ = r →
    0 ≤ blend a w P x ∧ blend a w P x ≤ M) :
    coordinateSphereIntegral r (fun x => (blend a w P x)^4) ≤ 4*Real.pi*r^2*M^4 := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_coordinateSphereIntegral_le
  intro v
  have h := hf (r • (v : SpatialPoint)) (by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp v.property,mul_one])
  rw [Real.norm_of_nonneg (by exact pow_nonneg h.1 _)]
  exact pow_le_pow_left₀ h.1 h.2 _

theorem sphere_scaled {r Z : ℝ} (hr : 0 < r) (hf : ∀ x : SpatialPoint, ‖x‖ = r →
    0 ≤ blend a w P x ∧ Real.sqrt r * blend a w P x ≤ Z) :
    coordinateSphereIntegral r (fun x => (blend a w P x)^4) ≤ 4*Real.pi*Z^4 := by
  have h := Real.sqrt_pos.mpr hr
  calc
    _ ≤ 4*Real.pi*r^2*(Z/Real.sqrt r)^4 := by
      apply sphere_upper hr
      intro x hx
      exact ⟨(hf x hx).1,(le_div_iff₀ h).mpr (by rw [mul_comm]; exact (hf x hx).2)⟩
    _ = _ := by
      rw [div_pow,show (Real.sqrt r)^4 = r^2 by rw [show (4:ℕ) = 2*2 from rfl,
        pow_mul,Real.sq_sqrt hr.le]]
      field_simp

theorem score_comparison {S T A B : ℝ}
    (hp : P ∈ family C L) (hq : Q ∈ family C L) (hS : 0 < S) (hT : S < T)
    (hA : ∀ r > S, A ≤ coordinateSphereIntegral r (fun x => (blend a w P x)^4))
    (hB : ∀ r > S, r < 2*T →
      coordinateSphereIntegral r (fun x => (blend a w Q x)^4) ≤ B)
    (hu : ∀ x, blend a w Q x ∈ Icc (0:ℝ) 1)
    (hgap : B < A) (hsize : 8*Real.pi*S^2*S < (A-B)*(T-S)) :
    (∫ x, score (2*T) a w Q x) < ∫ x, score (2*T) a w P x := by
  let X := fun r => coordinateSphereIntegral r (score (2*T) a w P)
  let Y := fun r => coordinateSphereIntegral r (score (2*T) a w Q)
  have hi := score_integrable hp (2*T) a w
  have hj := score_integrable hq (2*T) a w
  have hi' := integrable_coordinateSphereIntegral hi
  have hj' := integrable_coordinateSphereIntegral hj
  have ht0 := hS.trans hT
  have hout (r : ℝ) (hr : S < r) : (A-B)*max (2*T-r) 0 ≤ X r - Y r := by
    have hr' := hS.trans hr
    dsimp only [X,Y]
    rw [score_on_sphere _ _ _ _ hr',score_on_sphere _ _ _ _ hr',← mul_sub]
    rcases lt_or_ge r (2*T) with hrt|hrt
    · rw [mul_comm (A-B)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hA r hr) (hB r hr hrt)) (le_max_right _ _)
    · rw [max_eq_right (sub_nonpos.mpr hrt),zero_mul,mul_zero]
  rw [integral_eq_integral_coordinateSphereIntegral hj,integral_eq_integral_coordinateSphereIntegral hi,
    ← sub_pos,← integral_sub hi' hj']
  apply positive_tail (F := fun r => X r - Y r) (hi'.sub hj') hS hT _ _ _ hsize
  · intro r hr
    have hx : 0 ≤ X r := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
      mul_nonneg (cone_nonneg _ _) (by positivity))
    have hy : Y r ≤ 8*Real.pi*S^2*T := by
      dsimp only [Y]
      rw [score_on_sphere _ _ _ _ hr.1]
      have hb := sphere_upper (P := Q) (a := a) (w := w) (M := 1) hr.1 (fun x _ => hu x)
      rw [one_pow,mul_one] at hb
      calc
        _ ≤ max (2*T-r) 0 * (4*Real.pi*r^2) :=
          mul_le_mul_of_nonneg_left hb (le_max_right _ _)
        _ ≤ 2*T * (4*Real.pi*S^2) := by
          have := hr.1
          have := hr.2
          have ht : max (2*T-r) 0 ≤ 2*T := max_le (sub_le_self _ hr.1.le) (by positivity)
          gcongr
        _ = _ := by ring
    linarith only [hx,hy]
  · intro r hr
    exact (mul_le_mul_of_nonneg_left
      ((show T ≤ 2*T-r by linarith only [hr.2]).trans (le_max_left _ _))
      (sub_nonneg.mpr hgap.le)).trans (hout r hr.1)
  · intro r hr
    exact (mul_nonneg (sub_nonneg.mpr hgap.le) (le_max_right _ _)).trans
      (hout r (hT.trans hr))

end JSPPenrose.BrayHalf

