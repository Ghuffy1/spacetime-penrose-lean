import JSPPenrose.CutTiltSmooth

/-! The weighted first variation converges to the tangent trace when the signed normal deficit vanishes. -/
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


open Twist
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

lemma onCut_int (h : A ∈ tests d) (hf : Continuous f) (p : Filled e) :
    IntegrableOn (onCut d p A f) p.cut.carrier d.surfaceAreaMeasure :=
  IntegrableOn.continuousOn_mul hf.continuousOn
    (field_int d p.cut (p.domain.outwardNormal d) h.1 h.2.1) p.cut.isCompact

lemma tilt_integral (h : A ∈ tests d) (hA : Controls d A M) (hm : 0 ≤ M) (ha : 0 < a)
    (hg : C∞ g) (hf : SmoothUnit f) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0)
    (p : Filled e) :
    |read d p (onCut d p A f) - read d p (onLevel d A g f)| ≤
      2*M*a * Filled.area d p + M/a * (read d p f - signed d g (weight d g f) p) := by
  let m := d.surfaceAreaMeasure.restrict p.cut.carrier
  have hh : IsFiniteMeasure m := ⟨by
    unfold m
    rw [Measure.restrict_apply_univ]; exact finite_cut d p.cut⟩
  have hi := onCut_int h hf.1.continuous p
  have hj := integrable_cut d p.cut (onLevel_cont d h.1 hg hf.1.continuous hr)
  have hk := integrable_cut d p.cut hf.1.continuous
  have hl : IntegrableOn (flux d p.domain g) p.cut.carrier d.surfaceAreaMeasure :=
    d.closedSurface_normalDerivative_integrable p.cut (p.domain.outwardNormal d) g hg
  have ht := IntegrableOn.continuousOn_mul (weight_smooth d hg hf.1 hr).continuous.continuousOn
    hl p.cut.isCompact
  have hc : Integrable (fun _ => 2*M*a) m := integrable_const _
  have h₀ : 2*M*a * Filled.area d p = ∫ _ in p.cut.carrier, 2*M*a ∂d.surfaceAreaMeasure := by
    rw [setIntegral_const,smul_eq_mul,mul_comm,measure_eq]
  erw [h₀,read,read,read,signed,← integral_sub hi hj,← integral_sub hk ht,
    ← integral_const_mul,← integral_add hc ((hk.sub ht).const_mul (M/a))]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi.sub hj).abs (hc.add ((hk.sub ht).const_mul (M/a))) ?_)
  filter_upwards [ae_restrict_mem p.cut.isClosed.measurableSet] with x hx
  exact tilt_point hA hm ha hf hr p hx

def Aligned (t : joint d e W) (g f : X → ℝ) :=
  Tendsto (fun p => read d p f - signed d g (weight d g f) p) (pathFilter t) (𝓝 0)

theorem Aligned.limit (hh : Aligned t g f) (h : A ∈ tests d)
    (hg : C∞ g) (hf : SmoothUnit f) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    Tendsto (fun p => read d p (onCut d p A f)) (pathFilter t)
      (𝓝 (∫ x, onLevel d A g f x ∂μ t)) := by
  obtain ⟨M,hm,hA⟩ := h.2.2
  have hw := weak t (onLevel_cont d h.1 hg hf.1.continuous hr) (onLevel_compact d A g hc)
  have hz : Tendsto (fun p => read d p (onCut d p A f) - read d p (onLevel d A g f))
      (pathFilter t) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h₀ : Tendsto (fun a => 2*M*a*d.minimumSmoothEnclosingArea) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul (2*M)).mul_const d.minimumSmoothEnclosingArea
    obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and (h₀.eventually (gt_mem_nhds he))).exists
    have hu := (((area_limit t).mono_left (finer t)).const_mul (2*M*a)).add
      (Tendsto.const_mul (M/a) hh)
    rw [mul_zero,add_zero] at hu
    filter_upwards [hu.eventually (gt_mem_nhds ha')] with p hp
    rw [Real.dist_eq,sub_zero]
    exact (tilt_integral h hA hm ha hg hf hr p).trans_lt hp
  simpa using hz.add hw
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
