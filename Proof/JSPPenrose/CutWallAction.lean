import JSPPenrose.CutWallMeasure
import JSPPenrose.CutWallRate

/-! All limiting operator responses of a zero-volume record agree with the actual surface variation at the wall. -/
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
lemma omitted (h : A ∈ tests d) (hA : Controls d A M) (hf : SmoothUnit f) (p : Filled e) :
    |cutFirst d A p.cut - read d p (onCut d p A f)| ≤
      (M+M) * (Filled.area d p - read d p f) := by
  have hi := field_int d p.cut (p.domain.outwardNormal d) h.1 h.2.1
  have hj := onCut_int h hf.1.continuous p
  have hk := integrable_cut d p.cut hf.1.continuous
  have hl := integrable_cut d p.cut (continuous_const (y:=(1:ℝ)))
  have he : Filled.area d p = ∫ _ in p.cut.carrier, (1:ℝ) ∂d.surfaceAreaMeasure := by
    rw [← measure_eq];simp
  rw [field_cut d p.cut (p.domain.outwardNormal d),read,read,he,← integral_sub hi hj,
    ← integral_sub hl hk,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi.sub hj).abs ((hl.sub hk).const_mul (M+M)) ?_)
  filter_upwards [ae_restrict_mem p.cut.isClosed.measurableSet] with x hx
  change |field d p.cut (p.domain.outwardNormal d) A x - f x *
      field d p.cut (p.domain.outwardNormal d) A x| ≤ (M+M)*(1-f x)
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hf.2 x).2),mul_comm (M+M)]
  exact mul_le_mul_of_nonneg_left (onCut_bound hA p hx) (sub_nonneg.mpr (hf.2 x).2)

theorem AtWall.action_eq (h : AtWall hb t) (ha : A ∈ tests d) :
    action d e W A t = cutFirst d A d.boundarySurface := by
  obtain ⟨g,hg⟩ := boundary_height d
  obtain ⟨f,hf,hc,hr,hs'⟩ := collar_test e hg isCompact_empty (by simp)
  have hs := fun y (hy : y ∈ (𝓡∂ 3).boundary X) => hs' y (Or.inr hy)
  have hI := h.integral hg (level_smooth d ha.1 hg.smooth hf.1 hr)
    (onLevel_compact d A g hc) (fun x hx => hr x (level_support d A g f hx))
  have hl := (h.aligned hg hf hc hr hs).limit ha hg.smooth hf hc hr
  rw [hI,wallRead,level_wall hg A hs] at hl
  obtain ⟨M,_,hA⟩ := ha.2.2
  have h₁ := (((test_value t ha).mono_left (finer t)).sub hl).abs
  have h₂ := (((area_limit t).mono_left (finer t)).sub
    (weak t hf.1.continuous hc)).const_mul (M+M)
  have hh := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun p => omitted ha hA hf p)
  rw [h.full hg hf hc hr hs,sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

theorem AtWall.all_tests (h : AtWall hb t) (A : Operator X) :
    action d e W A t = cutFirst d (project d A) d.boundarySurface :=
  (projection t A).trans (h.action_eq (project_mem d A))
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
