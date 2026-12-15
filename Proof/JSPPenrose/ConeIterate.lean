import JSPPenrose.ConeCompact

/-! Finite positive time on compact radial slabs, including injectivity of the dilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

variable [T2Space M] {l r : ℝ}

lemma steps (hl : D.a < l) (hr : D.a < r) (ht : 0 ≤ t) :
    ∃ f : M → M, (∀ x ∈ D.R ⁻¹' Icc l r, D.Scales f t x) ∧
      InjOn f (D.R ⁻¹' Icc l r) := by
  have hrp := D.base.trans_lt hr
  have hb : r ≤ Real.exp t * r := le_mul_of_one_le_left hrp.le (Real.one_le_exp_iff.mpr ht)
  obtain ⟨d,hd,hu⟩ := D.uniform (D.slabs _ _ hl (hr.trans_le hb))
  obtain ⟨n,hn⟩ := exists_nat_gt (t/d)
  have hn' : 0 < (n:ℝ) := (div_nonneg ht hd.le).trans_lt hn
  let s := t / (n:ℝ)
  have hs : 0 ≤ s := div_nonneg ht hn'.le
  have hsd : |s| ≤ d := by
    rw [abs_of_nonneg hs, show s = t / (n:ℝ) from rfl,div_le_iff₀ hn',mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le
  let K := D.R ⁻¹' Icc l r
  have build : ∀ i : ℕ, i ≤ n → ∃ f : M → M,
      (∀ x ∈ K, D.Scales f (i*s) x) ∧ InjOn f K := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul]
      exact ⟨id,fun x _ => D.id_scales x,injOn_id _⟩
    | succ i ih =>
      intro hi
      have hin := Nat.le_of_succ_le hi
      obtain ⟨f,hf,hfi⟩ := ih hin
      have ht' : i*s ≤ t := by
        apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) hs)
        exact (mul_div_cancel₀ t hn'.ne').le
      have hg : ∀ x ∈ K, D.Good s (f x) := by
        intro x hx
        apply hu _ _ s hsd
        change D.R x ∈ Icc l r at hx
        change D.R (f x) ∈ Icc l _
        rw [(hf x hx).2.1]
        exact ⟨hx.1.trans (le_mul_of_one_le_left (D.base.trans (D.lt x).le)
          (Real.one_le_exp_iff.mpr (by positivity))),mul_le_mul (Real.exp_le_exp.mpr ht')
            hx.2 (D.base.trans (D.lt x).le) (Real.exp_pos _).le⟩
      refine ⟨D.advance s ∘ f, fun x hx => ?_, ?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
        exact D.composition (hf x hx) (hg x hx).1
      · exact fun x hx y hy e => hfi hx hy (D.collide (hg _ hx) (hg _ hy) e)
  obtain ⟨f,hf,hi⟩ := build n le_rfl
  rw [show (n:ℝ)*s = t from mul_div_cancel₀ t hn'.ne'] at hf
  exact ⟨f,hf,hi⟩

theorem stretch {K : Set M} (hK : IsCompact K) (ht : 0 ≤ t) :
    ∃ f : M → M, (∀ x ∈ K, D.Scales f t x) ∧ InjOn f K := by
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hp'⟩ := hK.exists_isMinOn hn D.smooth.continuous.continuousOn
    obtain ⟨q,hq,hq'⟩ := hK.exists_isMaxOn hn D.smooth.continuous.continuousOn
    have hi : K ⊆ D.R ⁻¹' Icc (D.R p) (D.R q) := fun _ h => ⟨hp' h,hq' h⟩
    obtain ⟨f,hf,hfi⟩ := D.steps (D.lt p) (D.lt q) ht
    exact ⟨f,fun _ h => hf _ (hi h),hfi.mono hi⟩
  · exact ⟨id,fun x hx => False.elim (hn ⟨x,hx⟩),injOn_id _⟩

end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
