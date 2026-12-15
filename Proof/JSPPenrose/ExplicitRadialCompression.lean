module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace JSPPenrose
open Set Filter Real
open scoped Topology ContDiff RealInnerProductSpace

/-- Angular scale of the explicit ambient radial deformation. -/
def compressionScale (β R r : ℝ) : ℝ := 1-β*Real.smoothTransition (r/R-1)

def compressionRadius (β R r : ℝ) : ℝ := r*compressionScale β R r

/-- One fixed contraction works at every spatial scale, including through the
smooth transition. The map is the identity below R and a homothety above 2R. -/
theorem exists_smooth_radial_compression :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ R : ℝ, 0 < R →
      ContDiff ℝ ∞ (compressionRadius β R) ∧
      (∀ r, r ≤ R → compressionRadius β R r = r) ∧
      (∀ r, 2*R ≤ r → compressionRadius β R r = (1-β)*r) ∧
      (∀ r, 3/4 ≤ compressionScale β R r ∧ compressionScale β R r ≤ 1) ∧
      (∀ r, 1/4 ≤ deriv (compressionRadius β R) r ∧ deriv (compressionRadius β R) r ≤ compressionScale β R r) := by
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hdθ : Continuous (deriv Real.smoothTransition) := hθ.continuous_deriv (by simp)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hdθ.continuousOn
  let B := max 1 (deriv Real.smoothTransition p)
  have hB : 1 ≤ B := le_max_left _ _
  let β := 1/(4*(B+1))
  have hβ : 0 < β := one_div_pos.mpr (by linarith)
  have hmul : β*(4*(B+1)) = 1 := one_div_mul_cancel (by linarith : 4*(B+1) ≠ 0)
  have hb : β ≤ 1/4 := by nlinarith only [hβ,hmul,mul_nonneg hβ.le (show 0 ≤ B by linarith)]
  refine ⟨β,hβ,hb,?_⟩
  intro R hR
  have hψ : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (r/R-1)) :=
    hθ.comp ((contDiff_id.div_const R).sub contDiff_const)
  have ha : ContDiff ℝ ∞ (compressionScale β R) := contDiff_const.sub (contDiff_const.mul hψ)
  refine ⟨contDiff_id.mul ha,?_,?_,?_,?_⟩
  · intro r hr
    have hz := Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_one hR).mpr hr] : r/R-1 ≤ 0)
    simp [compressionRadius,compressionScale,hz]
  · intro r hr
    have h := Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hR).mpr hr] : 1 ≤ r/R-1)
    simp [compressionRadius,compressionScale,h,mul_comm r]
  · intro r
    unfold compressionScale
    have h0 := Real.smoothTransition.nonneg (r/R-1)
    have h1 := Real.smoothTransition.le_one (r/R-1)
    constructor
    · nlinarith only [hb,mul_le_mul_of_nonneg_left h1 hβ.le]
    · nlinarith only [mul_nonneg hβ.le h0]
  · intro r
    let t := r/R-1
    have hdz := Real.smoothTransition.monotone.deriv_nonneg (x := t)
    have hcalc : deriv (compressionRadius β R) r =
        compressionScale β R r - β*(r/R)*deriv Real.smoothTransition t := by
      have hlin : HasDerivAt (fun z : ℝ => z/R-1) (1/R) r := ((hasDerivAt_id r).div_const R).sub_const 1
      have hder := ((hθ.differentiable (by simp) t).hasDerivAt.comp r hlin)
      have hd := (hasDerivAt_id r).mul ((hasDerivAt_const r 1).sub (hder.const_mul β))
      change deriv (fun x : ℝ => x*(1-β*Real.smoothTransition (x/R-1))) r = _
      apply hd.deriv.trans
      unfold compressionScale
      dsimp only [id,Function.comp_apply,t,Pi.sub_apply]
      ring
    have hzero (h : t < 0 ∨ 1 < t) : deriv Real.smoothTransition t = 0 := by
      have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => Real.smoothTransition t) := by
        rcases h with h|h
        · filter_upwards [gt_mem_nhds h] with y hy
          rw [Real.smoothTransition.zero_of_nonpos hy.le,Real.smoothTransition.zero_of_nonpos h.le]
        · filter_upwards [lt_mem_nhds h] with y hy
          rw [Real.smoothTransition.one_of_one_le hy.le,Real.smoothTransition.one_of_one_le h.le]
      rw [he.deriv_eq,deriv_const]
    have haL : 3/4 ≤ compressionScale β R r := by
      unfold compressionScale
      nlinarith only [hb,mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (r/R-1)) hβ.le]
    rw [hcalc]
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · have hu : deriv Real.smoothTransition t ≤ B := (hmax ht).trans (le_max_right _ _)
      have hlr : 0 ≤ r/R := by dsimp [t] at ht; linarith [ht.1]
      have hur : r/R ≤ 2 := by dsimp [t] at ht; linarith [ht.2]
      have hprod := mul_le_mul hur hu hdz (by norm_num : (0:ℝ) ≤ 2)
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hprod hβ.le,hmul,haL,hβ]
      · exact sub_le_self _ (mul_nonneg (mul_nonneg hβ.le hlr) hdz)
    · have hz := hzero (by by_contra! hg; exact ht ⟨hg.1,hg.2⟩)
      simp [hz]
      linarith


/-- The Euclidean radial lift of the scale function. -/
def radialCompression {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (β R : ℝ) (x : E) : E :=
  compressionScale β R ‖x‖ • x

theorem radial_lift_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (hLip : LipschitzWith 1 (fun r => r*a r))
    (x y : E) : ‖a ‖x‖ • x - a ‖y‖ • y‖ ≤ ‖x-y‖ := by
  set r := ‖x‖
  set s := ‖y‖
  let A := a r
  let B := a s
  have hpA : 0 ≤ A := (ha r).1
  have hpB : 0 ≤ B := (ha s).1
  have hAB : A*B ≤ 1 := by simpa using mul_le_mul (ha r).2 (ha s).2 hpB (by norm_num : (0:ℝ)≤1)
  have hi := real_inner_le_norm x y
  have hC : 0 ≤ r*s-⟪x,y⟫ := sub_nonneg.mpr hi
  have hl := hLip.dist_le_mul r s
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  have hsqr : (r*A-s*B)^2 ≤ (r-s)^2 := sq_le_sq.mpr hl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖A • x-B • y‖^2 ≤ ‖x-y‖^2
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg hpA,Real.norm_of_nonneg hpB,real_inner_smul_left,real_inner_smul_right]
  change (A*r)^2 - 2*(A*(B*⟪x,y⟫))+(B*s)^2 ≤ r^2-2*⟪x,y⟫+s^2
  nlinarith only [hsqr,mul_nonneg (sub_nonneg.mpr hAB) hC]

/-- In every real Hilbert space there is a single compression factor working at all
radii. The smooth radial map is nonexpansive on the whole space, fixes the inner ball
and equals a strict homothety beyond twice the selected radius. -/
theorem exists_nonexpansive_radial_map (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ R : ℝ, 0 < R →
      ContDiff ℝ ∞ (radialCompression (E := E) β R) ∧
      LipschitzWith 1 (radialCompression (E := E) β R) ∧
      (∀ x : E, ‖x‖ ≤ R → radialCompression β R x = x) ∧
      (∀ x : E, 2*R ≤ ‖x‖ → radialCompression β R x = (1-β) • x) ∧
      StrictMono (compressionRadius β R) := by
  obtain ⟨β,hβ,hb,hall⟩ := exists_smooth_radial_compression
  refine ⟨β,hβ,hb,?_⟩
  intro R hR
  obtain ⟨hr,_,_,ha,hd⟩ := hall R hR
  have hfix (x : E) (hx : ‖x‖ ≤ R) : radialCompression β R x = x := by
    simp [radialCompression,compressionScale,Real.smoothTransition.zero_of_nonpos
      (show ‖x‖/R-1 ≤ 0 by linarith [(div_le_one hR).mpr hx])]
  have hfar (x : E) (hx : 2*R ≤ ‖x‖) : radialCompression β R x = (1-β) • x := by
    simp [radialCompression,compressionScale,Real.smoothTransition.one_of_one_le
      (show 1 ≤ ‖x‖/R-1 by linarith [(le_div_iff₀ hR).mpr hx])]
  have hScale : ContDiff ℝ ∞ (compressionScale β R) :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.div_const R).sub contDiff_const)))
  refine ⟨?_,?_,hfix,hfar,strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (hd t).1⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x=0
    · subst x
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0:E)‖ < R by simpa using hR)] with y hy
      exact hfix y hy.le
    · exact ((hScale.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id)
  · have hRad : LipschitzWith 1 (compressionRadius β R) := by
      apply lipschitzWith_of_nnNorm_deriv_le (hr.differentiable (by simp))
      intro r
      change ‖deriv (compressionRadius β R) r‖ ≤ (1:ℝ)
      rw [Real.norm_of_nonneg (by linarith [(hd r).1])]
      exact (hd r).2.trans (ha r).2
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    exact radial_lift_norm_sub_le (fun t => ⟨by linarith [(ha t).1],(ha t).2⟩) hRad x y

end JSPPenrose