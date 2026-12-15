import JSPPenrose.OriginalMetricDistortion

/-! Iterate a single strict end contraction to achieve any specified tail gain with arbitrarily small global expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

theorem distortion_trans {H G : 𝓓} {p : M} {a b : ℝ}
    (hH : distortsAtMost data H p a) (hG : distortsAtMost data G (H p) b) (hb : 0 ≤ b) :
    distortsAtMost data (H.trans G) p (b*a) := by
  intro v
  change data.metric.inner (G (H p)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (G ∘ H) p v)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (G ∘ H) p v) ≤ _
  rw [mfderiv_comp p (G.mdifferentiable (by simp) _) (H.mdifferentiable (by simp) _),mul_assoc]
  exact (hG _).trans (mul_le_mul_of_nonneg_left (hH _) hb)

variable [T2Space M] [ConnectedSpace M]

theorem end_amplification (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ n : ℕ, ∀ c > (1:ℝ),
      ∃ (H : 𝓓) (K : Set M), IsCompact K ∧ EqOn H id ((𝓡∂ 3).boundary M) ∧
        (∀ x, distortsAtMost data H x c) ∧ (∀ x ∉ K, distortsAtMost data H x (γ^n)) := by
  obtain ⟨b,hb,hb1,h⟩ := exists_global_end_distortion data e hd
  have hg : 0 < 1-b := sub_pos.mpr hb1
  refine ⟨1-b,hg,by linarith only [hb],?_⟩
  intro n
  induction n with
  | zero =>
    intro c hc
    let H : 𝓓 := Diffeomorph.refl (𝓡∂ 3) M (⊤:ℕ∞)
    have hr (p : M) (t : ℝ) (ht : 1 ≤ t) : distortsAtMost data H p t := by
      intro v
      change data.metric.inner p (mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : M → M) p v)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : M → M) p v) ≤ _
      rw [mfderiv_id]
      exact le_mul_of_one_le_left (data.metric_nonneg p v) ht
    exact ⟨H,∅,isCompact_empty,fun _ _ => rfl,fun p => hr p c hc.le,fun p _ => hr p _ (by simp)⟩
  | succ n ih =>
    intro c hc
    have hs : 1 < Real.sqrt c := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hc
    obtain ⟨H,K,hK,hH,h₁,h₂⟩ := ih _ hs
    obtain ⟨R,G,hR,hG,h₃,h₄⟩ := h _ (sub_pos.mpr hs)
    have hk := e.isCompact_compl_outerTail data hd he hR.le
    refine ⟨H.trans G,K ∪ H.symm '' (e.outerTail R)ᶜ,hK.union (hk.image H.symm.continuous),
      ?_,?_,?_⟩
    · intro p hp
      change G (H p) = p
      rw [hH hp]
      exact hG hp
    · intro p
      have hsq : (1 + (Real.sqrt c - 1))*Real.sqrt c = c := by
        rw [add_sub_cancel,← sq,Real.sq_sqrt (by linarith : 0 ≤ c)]
      exact hsq ▸ distortion_trans (h₁ p) (h₃ (H p)) (by linarith only [hs])
    intro p hp
    have ho : H p ∈ e.outerTail R := by
      by_contra hn
      exact hp (Or.inr ⟨H p,hn,H.symm_apply_apply p⟩)
    rw [pow_succ']
    exact distortion_trans (h₂ p (fun h => hp (Or.inl h))) (h₄ (H p) ho) hg.le

end JSPPenrose.FixedProfileJet.ExhaustionData
