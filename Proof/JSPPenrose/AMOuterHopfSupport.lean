import JSPPenrose.AMOuterMinMinimal
import JSPPenrose.AMOuterMinObstacle
import JSPPenrose.AMOuterMinTrace
import JSPPenrose.SignedLevelOrder
import JSPPenrose.ScalarMinimum

/-! Signed viscosity inequalities on both sides of any minimal free interface with zero tensor trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Robinson.Cuts

/-- Every smooth regular lower test has nonnegative signed expansion at an interior point. -/
def FreeBarrier (D : SmoothInitialData M) (S : Set M) : Prop :=
  ∀ p ∈ (𝓡∂ 3).interior M, p ∈ S → ∀ f : M → ℝ, C∞ f →
    mvfderiv (I:=𝓡∂ 3) f p ≠ 0 → (∀ᶠ x in 𝓝 p, x ∈ S → f p ≤ f x) →
    ∀ s : ℝ, 0 ≤ signedLevel D s f p

/-- Strict lower tests on the obstacle must have nonnegative mean curvature. -/
def EdgeBarrier (D : SmoothInitialData M) (S U : Set M) : Prop :=
  ∀ p ∈ (𝓡∂ 3).boundary M, p ∈ U → p ∈ S → ∀ f : M → ℝ, C∞ f → f p = 0 →
    mvfderiv (I:=𝓡∂ 3) f p ≠ 0 → (∀ᶠ x in 𝓝 p, x ∈ S → x ≠ p → 0 < f x) →
    0 ≤ D.levelMeanCurvature f p

theorem signedLevel_neg (D : SmoothInitialData M) (s : ℝ) (hf : C∞ f) (x : M) :
    signedLevel D (-s) (-f) x = -signedLevel D s f x := by
  have he : SamePlane f (-f) x := ⟨-1,by norm_num,by rw [mvfderiv_neg,neg_one_smul]⟩
  rw [signedLevel,signedLevel,mean_flip D hf,← he.trace D]
  ring

theorem signed_ge_of_contact (hi : (𝓡∂ 3).IsInteriorPoint p) (hf : C∞ f)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hg : C∞ g)
    (hr' : mvfderiv (I:=𝓡∂ 3) g p ≠ 0) (hz : ∀ s : ℝ, signedLevel D s g p = 0)
    (he : ∀ᶠ x in 𝓝 p, g x ≤ g p → f p ≤ f x) (s : ℝ) :
    0 ≤ signedLevel D s f p := by
  let c := interiorSmoothCoordinateChart p
  have hp := mem_interiorSmoothCoordinateChart_source hi
  have h := signedLevel_order_chart (f:=g) (g:=-f) D (-s) (c.chart.map_source hp)
  rw [c.chart.left_inv hp,hz,signedLevel_neg D _ hf,neg_nonpos] at h
  exact h ((hg p).of_le (by simp)) ((hf.neg p).of_le (by simp)) hr'
    (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hr) (he.mono fun x hx hg => neg_le_neg (hx hg))

variable [SigmaCompactSpace M]

theorem Optimal.free_barriers (h : Optimal D E)
    (hz : ∀ p ∈ (𝓡∂ 3).interior M, p ∈ surface D E → freeTrace D E p = 0) :
    FreeBarrier D (phase D E) ∧ FreeBarrier D (phase D Eᶜ) := by
  have he (p) (hi : p ∈ (𝓡∂ 3).interior M) (hp : p ∈ surface D E) :
      ∃ g, RegularInterface D E p g ∧ ∀ s, signedLevel D s g p = 0 := by
    obtain ⟨g,hg⟩ := h.interface hi hp
    refine ⟨g,hg,?_⟩
    intro s
    rw [signedLevel,hg.minimal hi h,← freeTrace_at hi hg,hz _ hi hp,mul_zero,add_zero]
  constructor
  · intro p hi hp f hf hr hm s
    by_cases ht : p ∈ phase D Eᶜ
    · obtain ⟨g,hg,hg'⟩ := he p hi ⟨hp,ht⟩
      apply signed_ge_of_contact hi hf hr hg.smooth hg.regular hg' _ s
      filter_upwards [hm,hg.sides] with x hx h
      rw [hg.zero]
      exact fun h' => hx (h.1.mpr h')
    exact (hr (mvfderiv_eq_zero_at_interior_minimum f (hf.mdifferentiable (by simp) p) hi
      (((eventually_mem_set.mpr ((phase_closed D Eᶜ).isOpen_compl.mem_nhds ht)).and hm).mono
        fun x hx => hx.2 ((phase_or D h.1 x).resolve_right hx.1)))).elim
  intro p hi ht f hf hr hm s
  by_cases hp : p ∈ phase D E
  · obtain ⟨g,hg,hg'⟩ := he p hi ⟨hp,ht⟩
    have hn (t : ℝ) : signedLevel D t (-g) p = 0 := by
      simpa only [neg_neg,hg',neg_zero] using signedLevel_neg D (-t) hg.smooth p
    apply signed_ge_of_contact (g:=-g) hi hf hr hg.smooth.neg
      (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hg.regular) hn _ s
    filter_upwards [hm,hg.sides] with x hx h
    rw [Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff,hg.zero]
    exact fun h' => hx (h.2.mpr h')
  exact (hr (mvfderiv_eq_zero_at_interior_minimum f (hf.mdifferentiable (by simp) p) hi
    (((eventually_mem_set.mpr ((phase_closed D E).isOpen_compl.mem_nhds hp)).and hm).mono
      fun x hx => hx.2 ((phase_or D h.1 x).resolve_left hx.1)))).elim

theorem NonpositiveGain.edge (h : NonpositiveGain D E S)
    (hE : MeasurableSet E) (ho : IsOpen S) : EdgeBarrier D (phase D E) S := by
  intro p _ hs hp f hf hf0 hr hm
  have ht := h.strict hE (ho.mem_nhds hs) hp (F:=-f) hf.neg
    (by rw [Pi.neg_apply,hf0,neg_zero]) (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hr)
    (hm.mono fun _ h hx hn => neg_neg_of_pos (h hx hn))
  rwa [mean_flip D hf,neg_nonpos] at ht

theorem edge_exterior (e : AsymptoticEnd M) (h : Minimizer D E) :
    EdgeBarrier D (phase D Eᶜ) univ :=
  (exterior_gain e h).edge h.choose_spec.meas.compl isOpen_univ

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
