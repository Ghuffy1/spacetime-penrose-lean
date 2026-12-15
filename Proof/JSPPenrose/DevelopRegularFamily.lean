import JSPPenrose.DevelopRecoveryBounds
import JSPPenrose.DevelopLinearBounds

/-! Local second derivative control and a common first derivative limit for a family of pullbacks. -/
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

structure Family (U : Ultrafilter I) (s : Set E) (G : E → Form E)
    (B : I → E → Form E) (f : I → E → E) (g : E → E) : Prop where
  opened : IsOpen s
  source : ∀ y ∈ s, ContDiffAt ℝ ∞ G y
  inverse : ∀ y ∈ s, (G y).IsInvertible
  regular : ∀ y ∈ s, ∀ᶠ z in (U : Filter I) ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f z.1) z.2 ∧
    DifferentiableAt ℝ (B z.1) z.2 ∧ (∀ u v, B z.1 z.2 u v = B z.1 z.2 v u) ∧
    Preserves (G z.2) (B z.1 z.2) (fderiv ℝ (f z.1) z.2)
  flat : ∀ y ∈ s, Tendsto (fun z => B z.1 z.2) ((U : Filter I) ×ˢ 𝓝 y) (𝓝 (euclidean E))
  decay : ∀ y ∈ s, Tendsto (fun z => fderiv ℝ (B z.1) z.2) ((U : Filter I) ×ˢ 𝓝 y) (𝓝 0)
  limit : ∀ y ∈ s, Tendsto (fun i => f i y) (U : Filter I) (𝓝 (g y))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma joint_nhds {l : Filter I} {p : I × E → Prop} {y : E}
    (h : ∀ᶠ z in l ×ˢ 𝓝 y, p z) :
    ∀ᶠ z in l ×ˢ 𝓝 y, ∀ᶠ x in 𝓝 z.2, p (z.1,x) := by
  obtain ⟨a,ha,b,hb,hab⟩ := mem_prod_iff.mp h
  filter_upwards [Filter.Eventually.prod_mk (show ∀ᶠ i in l, i ∈ a from ha)
    (show ∀ᶠ x in 𝓝 y, x ∈ interior b from interior_mem_nhds.mpr hb)] with z hz
  exact (show ∀ᶠ x in 𝓝 z.2, x ∈ b from mem_interior_iff_mem_nhds.mp hz.2).mono
    fun x hx => hab (show (z.1,x) ∈ a ×ˢ b from ⟨hz.1,hx⟩)

def limitD (U : Ultrafilter I) (f : I → E → E) (y : E) : Lin E :=
  limUnder (U : Filter I) (fun i => fderiv ℝ (f i) y)

namespace Family

variable {U : Ultrafilter I} {s : Set E} {G : E → Form E}
  {B : I → E → Form E} {f : I → E → E} {g : E → E}
  (P : Family U s G B f g) {y : E}

include P

theorem second (hy : y ∈ s) :
    ∀ᶠ z in (U : Filter I) ×ˢ 𝓝 y,
      fderiv ℝ (fderiv ℝ (f z.1)) z.2 =
        recover (G z.2) (fderiv ℝ G z.2) (fderiv ℝ (B z.1) z.2) (fderiv ℝ (f z.1) z.2) := by
  filter_upwards [P.regular _ hy,joint_nhds (P.regular _ hy),
    tendsto_snd.eventually (P.opened.eventually_mem hy)] with z hz hn hs
  exact differentiate (P.inverse _ hs) hz.2.2.1 ((P.source _ hs).differentiableAt (by simp))
    hz.2.1 hz.1 (hn.mono fun _ h => h.2.2.2)

omit [FiniteDimensional ℝ E] in
theorem bound (hy : y ∈ s) :
    ∃ C, 0 < C ∧ ∀ᶠ z in (U : Filter I) ×ˢ 𝓝 y, ‖fderiv ℝ (f z.1) z.2‖ ≤ C :=
  lin_eventual ((P.source _ hy).continuousAt.tendsto.comp tendsto_snd)
    (P.flat _ hy) ((P.regular _ hy).mono fun _ h => h.2.2.2)

lemma pointwise (hy : y ∈ s) :
    Tendsto (fun i => fderiv ℝ (f i) y) (U : Filter I) (𝓝 (limitD U f y)) := by
  obtain ⟨C,_,hC⟩ := P.bound hy
  exact ultra_limit U _ (at_point hC)

theorem first_joint (hy : y ∈ s) :
    Tendsto (fun z => fderiv ℝ (f z.1) z.2) ((U : Filter I) ×ˢ 𝓝 y) (𝓝 (limitD U f y)) := by
  obtain ⟨C,_,hC⟩ := P.bound hy
  have hg := P.source _ hy
  obtain ⟨T,hT⟩ := recover_bounded (P.inverse _ hy) (hg.continuousAt.tendsto.comp tendsto_snd)
    ((hg.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp tendsto_snd) (P.decay _ hy) hC
  refine joint_of_deriv_bound (C := T) (f := fun i => fderiv ℝ (f i))
    (g := limitD U f) (P.pointwise hy) ?_
  filter_upwards [P.regular _ hy,hT,P.second hy] with z hz ht he
  exact ⟨(hz.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp),he.symm ▸ ht⟩

end Family
end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
