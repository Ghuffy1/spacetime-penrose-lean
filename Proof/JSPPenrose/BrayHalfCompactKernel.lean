import JSPPenrose.AMOuterSigmaCompact

/-! A compact lower order term forces attainment at zero for a
nonnegative quadratic form that fails to be coercive. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter Metric Set
open scoped Topology RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {V : E →L[ℝ] F} {C : ℝ}

omit [CompleteSpace E] in
theorem approaching (hn : ¬ IsCoercive a) (ha : ∀ u, 0 ≤ a u u) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n => a (u n) (u n)) atTop (𝓝 0) := by
  classical
  unfold IsCoercive at hn
  push Not at hn
  have hb (n : ℕ) := hn (1/((n:ℝ)+1)) (by positivity)
  choose v hv using hb
  have hpos (n : ℕ) : 0 < ‖v n‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := (ha (v n)).trans_lt (hv n)
    rw [he,norm_zero,mul_zero] at h
    exact lt_irrefl _ h
  let u (n : ℕ) := ‖v n‖⁻¹ • v n
  refine ⟨u,fun n => ?_,squeeze_zero (fun n => ha _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos n)),
      inv_mul_cancel₀ (hpos n).ne']
  intro n
  simp only [u,map_smul,smul_apply,smul_eq_mul]
  calc
    _ ≤ ‖v n‖⁻¹ * (‖v n‖⁻¹ * (1/((n:ℝ)+1) * ‖v n‖ * ‖v n‖)) := by
      gcongr
      exact (hv n).le
    _ = _ := by field_simp [(hpos n).ne']

omit [CompleteSpace E] in
theorem kernel_of_zero (ha : ∀ u, 0 ≤ a u u) (hs : ∀ u v, a u v = a v u)
    {u : E} (hu : a u u = 0) (v : E) : a u v = 0 := by
  let c := a v v + 1
  let b := a u v
  have h := ha (c • u - b • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,hs v u] at h
  have he : (a v v + 2) * (a u v)^2 ≤ 0 := by
    unfold c b at h
    linarith only [h]
  have hp : 0 < a v v + 2 := by linarith only [ha v]
  exact sq_eq_zero_iff.mp ((nonpos_of_mul_nonpos_right he hp).antisymm (sq_nonneg _))

theorem compact_kernel (hn : ¬ IsCoercive a) (ha : ∀ u, 0 ≤ a u u)
    (hs : ∀ u v, a u v = a v u) (hc : IsCompactOperator V)
    (hl : ∀ u, ‖u‖ ^ 2 ≤ a u u + C * ‖V u‖ ^ 2) :
    ∃ u, ‖u‖ = 1 ∧ ∀ v, a u v = 0 := by
  obtain ⟨v,hv,he⟩ := approaching hn ha
  have hk : IsCompact (closure (V '' closedBall (0 : E) 1)) :=
    hc.isCompact_closure_image_closedBall 1
  have hm (n : ℕ) : V (v n) ∈ closure (V '' closedBall (0 : E) 1) :=
    subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hv n).le))
  obtain ⟨w,_,i,hi,hw⟩ := hk.tendsto_subseq hm
  let u := v ∘ i
  have h₁ : Tendsto (fun n => a (u n) (u n)) atTop (𝓝 0) := he.comp hi.tendsto_atTop
  have h₂ : Tendsto (fun n => V (u n)) atTop (𝓝 w) := hw
  let d (p : ℕ × ℕ) := 2 * (a (u p.1) (u p.1) + a (u p.2) (u p.2)) +
      C * ‖V (u p.1) - V (u p.2)‖ ^ 2
  have hsq (p : ℕ × ℕ) : ‖u p.1 - u p.2‖^2 ≤ d p := by
    have h := hl (u p.1 - u p.2)
    have h' := ha (u p.1 + u p.2)
    simp only [map_sub,sub_apply] at h
    simp only [map_add,add_apply] at h'
    unfold d
    linarith only [h,h']
  have hlim : Tendsto d (atTop ×ˢ atTop) (𝓝 0) := by
    have hp : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
    have hq : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
    have h₃ := ((h₁.comp hp).add (h₁.comp hq)).const_mul 2
    have h₄ := ((((h₂.comp hp).sub (h₂.comp hq)).norm).pow 2).const_mul C
    simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero]
      using h₃.add h₄
  have hca : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    have hb : Tendsto (fun p => Real.sqrt (d p)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hlim.sqrt
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun p => ?_) hb
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hsq p)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hca
  have hnorm : ‖x‖ = 1 := tendsto_nhds_unique hx.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hv (i n)).symm))
  have hzero : a x x = 0 :=
    tendsto_nhds_unique (((show Continuous (fun y => a y y) by fun_prop).tendsto x).comp hx) h₁
  exact ⟨x,hnorm,kernel_of_zero ha hs hzero⟩

end JSPPenrose.BrayHalf.Spectrum
