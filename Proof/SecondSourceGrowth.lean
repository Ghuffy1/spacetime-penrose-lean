module
public import SecondHomogeneity
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise

private abbrev LoadPoint := CovariantTensor × CovariantTensor × Input × ℝ × ℝ × ℝ × ℝ

/-- Uniform growth of the actual finite-jet scalar load. The gradient of the
second unknown and the covariant Hessian of the first unknown are unrestricted. -/
theorem uniform_actual_scalar_growth (scale δ τ ε size B : ℝ) (hs : 0<scale)
    (hB : 0≤B) (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ C ≥ (0:ℝ), ∀ (G K : CovariantTensor) (j : Input) (s ρ P₀ P₁ : ℝ),
      ‖G‖≤B → ‖K‖≤B → |j.1|≤B → ‖j.2.2.1‖≤B → |s|≤B → |ρ|≤B → |P₀|≤B → |P₁|≤B →
      |scalarLoad G K scale hs s δ τ ε size ρ P₀ P₁ penalty j| ≤
        C*(1+‖j.2.1‖^2+‖j.2.2.2‖^2) := by
  let load : LoadPoint → ℝ := fun x => scalarLoad x.1 x.2.1 scale hs x.2.2.2.1 δ τ ε size
    x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 penalty x.2.2.1
  have hc : Continuous load := (continuous_loads _ _ _ scale hs _ δ τ ε size _ _ _ penalty
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    continuous_fst continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd.fst
    continuous_snd.snd.snd.snd.fst continuous_snd.snd.snd.snd.snd.fst
    continuous_snd.snd.snd.snd.snd.snd hp continuous_const continuous_const continuous_const
    continuous_const continuous_const).1
  obtain ⟨c,hc'⟩ := (isCompact_closedBall (0:LoadPoint) (B+1)).exists_bound_of_continuousOn hc.continuousOn
  let D := max 0 c
  have hD : 0≤D := le_max_left _ _
  refine ⟨9*D,by positivity,?_⟩
  intro G K j s ρ P₀ P₁ hG hK hz hf hs' hρ h₀ h₁
  let L := 1+‖j.2.1‖+‖j.2.2.2‖
  have hL : 0<L := by dsimp only [L]; positivity
  have hL1 : 1≤L := by dsimp only [L]; linarith only [norm_nonneg j.2.1,norm_nonneg j.2.2.2]
  have ht1 : L⁻¹≤1 := inv_le_one_of_one_le₀ hL1
  let loadAt := fun t : ℝ => scalarLoad G (t • K) scale hs s δ τ ε size ρ P₀ P₁ penalty (scaleDifferentiatedJet t j)
  have hb (t : ℝ) (ht : 0≤t) (htU : t≤1) (htL : t*L≤1) : |loadAt t|≤D := by
    let a : LoadPoint := (G,t • K,scaleDifferentiatedJet t j,s,ρ,P₀,P₁)
    have hKu : ‖t • K‖≤B := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_right htU (norm_nonneg _)).trans (by simpa using hK)
    have hZu : ‖t • j.2.1‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      apply le_trans _ htL
      exact mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith only [norm_nonneg j.2.2.2]) ht
    have hHu : ‖t • j.2.2.2‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      apply le_trans _ htL
      exact mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith only [norm_nonneg j.2.1]) ht
    have ha : a∈closedBall 0 (B+1) := by
      rw [mem_closedBall,dist_zero_right]
      simp only [a,scaleDifferentiatedJet,Prod.norm_mk,max_le_iff,Real.norm_eq_abs]
      exact ⟨by linarith,by linarith,⟨by linarith,by linarith,by linarith,by linarith⟩,
        by linarith,by linarith,by linarith,by linarith⟩
    exact (hc' a ha).trans (le_max_right _ _)
  have hzero := hb 0 le_rfl zero_le_one (by simp)
  have hnorm := hb L⁻¹ (inv_nonneg.mpr hL.le) ht1 (by rw [inv_mul_cancel₀ hL.ne'])
  have he (t : ℝ) : loadAt t-loadAt 0 =
      t^2*(scalarLoad G K scale hs s δ τ ε size ρ P₀ P₁ penalty j-loadAt 0) := by
    simp only [loadAt,scalarLoad,quadratic_scale_differentiated]
    change _*(_*(t^2*quadratic G K scale hs j)+_+_-_) - _*(_*((0:ℝ)^2*quadratic G K scale hs j)+_+_-_) = _
    dsimp only [scaleDifferentiatedJet,slopeNormSq,height,denominator,conformalWeight]
    ring
  have hid : scalarLoad G K scale hs s δ τ ε size ρ P₀ P₁ penalty j =
      L^2*(loadAt L⁻¹-loadAt 0)+loadAt 0 := by rw [he]; field_simp; ring
  have hdiff := (abs_sub (loadAt L⁻¹) (loadAt 0)).trans (add_le_add hnorm hzero)
  have hsq : L^2 ≤ 3*(1+‖j.2.1‖^2+‖j.2.2.2‖^2) := by
    dsimp only [L]; nlinarith only [sq_nonneg (1-‖j.2.1‖),sq_nonneg (1-‖j.2.2.2‖),sq_nonneg (‖j.2.1‖-‖j.2.2.2‖)]
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [hzero,mul_le_mul_of_nonneg_left hdiff (sq_nonneg L),mul_le_mul_of_nonneg_right hsq hD,
    hD,mul_nonneg hD (sq_nonneg ‖j.2.1‖),mul_nonneg hD (sq_nonneg ‖j.2.2.2‖)]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.uniform_actual_scalar_growth
