import JSPPenrose.CutWallFlux

/-! The limiting measure dominates physical wall area on nonnegative smooth tests near the wall and saturates the total on a cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

open SmoothInitialData

omit [ConnectedSpace X] in
lemma weighted_bound (D : SmoothInitialData X) (p : Filled e) (hg : C∞ g)
    (hf : C∞ f) (hp : ∀ x, 0 ≤ f x)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    signed D g (weight D g f) p ≤ read D p f := by
  have h : IntegrableOn (flux D p.domain g) p.cut.carrier D.surfaceAreaMeasure :=
    D.closedSurface_normalDerivative_integrable p.cut (p.domain.outwardNormal D) g hg
  have hw := weight_smooth D hg hf hr
  refine integral_mono_ae (IntegrableOn.continuousOn_mul hw.continuous.continuousOn h p.cut.isCompact)
    (integrable_cut D p.cut hf.continuous) ?_
  filter_upwards [ae_restrict_mem p.cut.isClosed.measurableSet] with x hx
  have hn : 0 ≤ weight D g f x := div_nonneg (hp x) (speed_nonneg _ _ _)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (flux_bound D p g hx)) hn).trans_eq
    (weight_speed D hr x)

lemma AtWall.lower (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : C∞ f) (hp : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    wallRead d f ≤ ∫ x, f x ∂μ t :=
  le_of_tendsto_of_tendsto ((h.normal_limit hg hf hp hc hr).mono_left (finer t))
    (weak t hf.continuous hc) (Eventually.of_forall fun p => weighted_bound d p hg.smooth hf hp hr)

omit [ConnectedSpace X] in
lemma read_upper (D : SmoothInitialData X) (p : Filled e) (hf : SmoothUnit f) :
    read D p f ≤ Filled.area D p :=
  (le_abs_self _).trans ((read_bounded D p (f:=f) (M:=1) fun x =>
    (Real.norm_of_nonneg (hf.2 x).1).trans_le (hf.2 x).2).trans_eq (one_mul _))

omit [ConnectedSpace X] in
lemma mass_upper (t : joint d e W) (hf : SmoothUnit f) (hc : HasCompactSupport f) :
    (∫ x, f x ∂μ t) ≤ d.minimumSmoothEnclosingArea :=
  le_of_tendsto_of_tendsto (weak t hf.1.continuous hc)
    ((area_limit t).mono_left (finer t)) (Eventually.of_forall fun p => read_upper d p hf)

lemma AtWall.wall_mass (h : AtWall hb t) (hf : ∀ y ∈ (𝓡∂ 3).boundary X, f y = 1) :
    wallRead d f = d.minimumSmoothEnclosingArea := by
  rw [h.minimal,wallRead]
  calc
    _ = ∫ _ in (𝓡∂ 3).boundary X, (1:ℝ) ∂d.surfaceAreaMeasure :=
      setIntegral_congr_fun d.compact_boundary.measurableSet hf
    _ = _ := by simp

theorem AtWall.full (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : SmoothUnit f) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) (hs : ∀ y ∈ (𝓡∂ 3).boundary X, f y = 1) :
    (∫ x, f x ∂μ t) = d.minimumSmoothEnclosingArea :=
  le_antisymm (mass_upper t hf hc) ((h.wall_mass hs).symm.le.trans
    (h.lower hg hf.1 (fun x => (hf.2 x).1) hc hr))

theorem AtWall.aligned (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : SmoothUnit f) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) (hs : ∀ y ∈ (𝓡∂ 3).boundary X, f y = 1) :
    Aligned t g f := by
  have ha := (weak t hf.1.continuous hc).sub
    ((h.normal_limit hg hf.1 (fun x => (hf.2 x).1) hc hr).mono_left (finer t))
  rwa [h.full hg hf hc hr hs,h.wall_mass hs,sub_self] at ha
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
