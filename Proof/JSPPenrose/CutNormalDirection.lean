import JSPPenrose.CutTiltNormal
import JSPPenrose.CutJointArea

/-! Half-metric tests are compact operators. Localizing them to a neighborhood disjoint from the limit yields zero. -/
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


variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

open Separation SmoothInitialData SmoothFlow Twist FiberBundle Module

omit [ConnectedSpace X] in
lemma half_test (D : SmoothInitialData X) (hf : InteriorTest f) :
    Dust.halfMetric D f ∈ tests D := by
  apply compact_test
  · intro V hv y
    exact (hf.1 y).smul_section (raised_regular D hv y)
  · intro y v w
    simp only [Dust.halfMetric,smul_apply,map_smul,smul_eq_mul,shape_pair]
    rw [D.tensor_symmetric]
  apply mem_cocompact.mpr
  exact ⟨tsupport f,hf.2.1,fun y hy => by
    change Dust.halfMetric D f y = 0
    rw [Dust.halfMetric,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from hy),zero_smul]⟩

omit [ConnectedSpace X] in
lemma onCut_one (D : SmoothInitialData X) (p : Filled e)
    (h : ∀ x ∈ tsupport f, η x = 1) (x : X) :
    onCut D p (Dust.halfMetric D f) η x =
      field D p.cut (p.domain.outwardNormal D) (Dust.halfMetric D f) x := by
  by_cases hx : x ∈ tsupport f
  · rw [onCut,h x hx,one_mul]
  simp only [onCut,field,rate_half,image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]

omit [ConnectedSpace X] in
lemma onCut_half (D : SmoothInitialData X) (p : Filled e)
    (h : ∀ x ∈ tsupport f, η x = 1) :
    read D p (onCut D p (Dust.halfMetric D f) η) = cutFirst D (Dust.halfMetric D f) p.cut := by
  rw [field_cut D p.cut (p.domain.outwardNormal D)]
  exact integral_congr_ae (Eventually.of_forall (onCut_one D p h))

omit [ConnectedSpace X] in
lemma tested_bound (D : SmoothInitialData X) (p : Filled e) (hf : InteriorTest f)
    (hm : Controls D (Dust.halfMetric D f) M)
    (hη : SmoothUnit η) (h : ∀ x ∈ tsupport f, η x = 1) :
    |cutFirst D (Dust.halfMetric D f) p.cut| ≤ (M+M)*read D p η := by
  have ht := half_test D hf
  have hi := field_int D p.cut (p.domain.outwardNormal D) ht.1 ht.2.1
  have hj := integrable_cut D p.cut hη.1.continuous
  rw [field_cut D p.cut (p.domain.outwardNormal D),read,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs (hj.const_mul (M+M)) ?_)
  filter_upwards [ae_restrict_mem p.cut.isClosed.measurableSet] with x hx
  rw [← onCut_one D p h,onCut,abs_mul,abs_of_nonneg (hη.2 x).1,mul_comm (M+M)]
  exact mul_le_mul_of_nonneg_left (onCut_bound hm p hx) (hη.2 x).1

def Tested (t : joint d e W) (f : X → ℝ) :=
  action d e W (Dust.halfMetric d f) t =
    ∫ x, f x * (jointTrace d e W hb).trace t x ∂μ t

theorem empty_test (t : joint d e W) (hf : InteriorTest f) (hη : SmoothUnit η)
    (hc : HasCompactSupport η) (h : ∀ x ∈ tsupport f, η x = 1)
    (hz : ∀ x ∈ (jointTrace d e W hb).surface t, η x = 0) :
    Tested hb t f := by
  have h₀ : ∀ᵐ x ∂μ t, η x = 0 := (carried hb t).mono fun x hx => hz x hx
  have he : (∫ x, η x ∂μ t) = 0 := integral_eq_zero_of_ae h₀
  obtain ⟨M,_,hm⟩ := (half_test d hf).2.2
  have hp := le_of_tendsto_of_tendsto
    (((test_value t (half_test d hf)).mono_left (finer t)).abs)
    ((weak t hη.1.continuous hc).const_mul (M+M))
    (Eventually.of_forall fun p => tested_bound d p hf hm hη h)
  rw [he,mul_zero,abs_nonpos_iff] at hp
  refine hp.trans (Eq.symm (integral_eq_zero_of_ae ?_))
  filter_upwards [h₀] with x hx
  have h₁ : x ∉ tsupport f := fun h₂ => zero_ne_one (hx.symm.trans (h x h₂))
  rw [image_eq_zero_of_notMem_tsupport h₁,zero_mul]
  rfl
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
