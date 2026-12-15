import JSPPenrose.DevelopRegularFamily

/-! The limiting map is smooth and the limiting derivative preserves the given metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {I : Type*}

namespace Family

variable {U : Ultrafilter I} {s : Set E} {G : E → Form E}
  {B : I → E → Form E} {f : I → E → E} {g : E → E}
  (P : Family U s G B f g) {y : E}

include P

lemma derivative (hy : y ∈ s) : HasFDerivAt g (limitD U f y) y :=
  limit_has_deriv ((P.opened.eventually_mem hy).mono (fun _ h => P.limit _ h))
    ((P.regular _ hy).mono fun _ h => h.1.differentiableAt (by simp)) (P.first_joint hy)

lemma differentiated (hy : y ∈ s) : HasFDerivAt (limitD U f)
    (recover (G y) (fderiv ℝ G y) 0 (limitD U f y)) y := by
  have hg := P.source _ hy
  have ht := recover_tendsto (P.inverse _ hy)
    (hg.continuousAt.tendsto.comp tendsto_snd)
    ((hg.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp tendsto_snd)
    (P.decay _ hy) (P.first_joint hy)
  refine limit_has_deriv (f := fun i => fderiv ℝ (f i))
    ((P.opened.eventually_mem hy).mono (fun _ h => P.pointwise h)) ?_ ?_
  · exact (P.regular _ hy).mono fun _ h =>
      (h.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact ht.congr' ((P.second hy).mono fun _ h => h.symm)

lemma smooth_deriv : ContDiffOn ℝ ∞ (limitD U f) s := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,contDiffOn_zero]
    exact fun y hy => (P.differentiated hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen P.opened]
    refine ⟨fun y hy => (P.differentiated hy).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply ContDiffOn.congr (f := fun y => recover (G y) (fderiv ℝ G y) 0 (limitD U f y))
    · intro y hy
      have hg := P.source _ hy
      exact (recover_smooth (P.inverse _ hy) (hg.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        (hg.fderiv_right (m := n) (by simp)) (contDiffAt_const (c := (0 : Triple E)))
          (ih.contDiffAt (P.opened.mem_nhds hy))).contDiffWithinAt
    · exact fun y hy => (P.differentiated hy).fderiv

theorem smooth : ContDiffOn ℝ ∞ g s := by
  have h : ContDiffOn ℝ ((∞ : ℕ∞ω) + 1) g s := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen P.opened]
    refine ⟨fun y hy => (P.derivative hy).differentiableAt.differentiableWithinAt,
      by simp, P.smooth_deriv.congr (fun y hy => (P.derivative hy).fderiv)⟩
  simpa using h

theorem metric (hy : y ∈ s) : Preserves (G y) (euclidean E) (fderiv ℝ g y) := by
  intro v w
  rw [(P.derivative hy).fderiv]
  have ha := P.pointwise hy
  have hb : Tendsto (fun i => B i y) (U : Filter I) (𝓝 (euclidean E)) :=
    by
      have ht := (P.flat _ hy).comp ((show Tendsto (@id I) (U : Filter I) (U : Filter I) from tendsto_id).prodMk (tendsto_const_nhds (x := y)))
      exact ht
  have hv : ContinuousAt (fun p : Form E × Lin E => p.1 (p.2 v) (p.2 w))
      (euclidean E,limitD U f y) :=
    (continuousAt_fst.clm_apply (continuousAt_snd.clm_apply continuousAt_const)).clm_apply
      (continuousAt_snd.clm_apply continuousAt_const)
  have ht := hv.tendsto.comp (hb.prodMk_nhds ha)
  have ht' : Tendsto (fun _ : I => G y v w) (U : Filter I)
      (𝓝 (euclidean E (limitD U f y v) (limitD U f y w))) :=
    ht.congr' ((at_point (P.regular _ hy)).mono fun _ h => (h.2.2.2 v w).symm)
  exact tendsto_nhds_unique tendsto_const_nhds ht'

omit [FiniteDimensional ℝ E] in
theorem joint (hy : y ∈ s) :
    Tendsto (fun z => f z.1 z.2) ((U : Filter I) ×ˢ 𝓝 y) (𝓝 (g y)) := by
  obtain ⟨C,_,hC⟩ := P.bound hy
  exact joint_of_deriv_bound (P.limit _ hy)
    (((P.regular _ hy).mono fun _ h => h.1.differentiableAt (by simp)).and hC)

end Family
end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
