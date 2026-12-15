import JSPPenrose.CutFilledTest
import JSPPenrose.CutJointLinear
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A positive limiting area functional on continuous compactly supported ambient tests. -/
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


open scoped CompactlySupported

def direction (t : joint d e W) : Ultrafilter (Filled e) := Ultrafilter.of (along t)

lemma finer (t : joint d e W) : (direction t : Filter (Filled e)) ≤ along t :=
  Ultrafilter.of_le (along t)

lemma finite_cut (D : SmoothInitialData X) (C : ClosedSurface X) :
    D.surfaceAreaMeasure C.carrier < ⊤ := by
  rw [← C.area_eq D]
  exact C.area_lt_top D

lemma measure_eq (D : SmoothInitialData X) (p : Filled e) :
    D.surfaceAreaMeasure.real p.cut.carrier = Filled.area D p :=
  congrArg ENNReal.toReal (p.cut.area_eq D).symm

lemma integrable_cut (D : SmoothInitialData X) (C : ClosedSurface X)
    (hf : Continuous f) : IntegrableOn f C.carrier D.surfaceAreaMeasure := by
  let : IsFiniteMeasure (D.surfaceAreaMeasure.restrict C.carrier) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact finite_cut D C⟩
  obtain ⟨b,hb⟩ := C.isCompact.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const (μ:=D.surfaceAreaMeasure.restrict C.carrier) b).mono'
    hf.aestronglyMeasurable (ae_restrict_of_forall_mem C.isClosed.measurableSet hb)

lemma read_bounded (D : SmoothInitialData X) (p : Filled e)
    (hf : ∀ x, ‖f x‖ ≤ M) : |read D p f| ≤ M * Filled.area D p := by
  rw [← measure_eq,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (finite_cut D p.cut) (fun x _ => hf x)

lemma read_limit (t : joint d e W) (f : C_c(X,ℝ)) :
    ∃ l, Tendsto (fun p : Filled e => read d p f) (direction t : Filter (Filled e)) (𝓝 l) := by
  obtain ⟨b,hb⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  let B := |b| * (d.minimumSmoothEnclosingArea + 1)
  let v := fun p : Filled e => read d p f
  have h : (Ultrafilter.map v (direction t) : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,Filter.le_principal_iff,Filter.mem_map]
    refine (finer t) ?_
    filter_upwards [(area_limit t).eventually (gt_mem_nhds (lt_add_one _))] with p hp
    change -B ≤ v p ∧ v p ≤ B
    exact abs_le.mp ((read_bounded d p (f:=f) (M:=|b|)
      (fun x => (hb x).trans (le_abs_self b))).trans
        (mul_le_mul_of_nonneg_left hp.le (abs_nonneg _)))
  obtain ⟨l,_,hl⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ h
  rw [Ultrafilter.coe_map] at hl
  exact ⟨l,hl⟩

def limitRead (t : joint d e W) (f : C_c(X,ℝ)) : ℝ := (read_limit t f).choose

lemma read_lim (t : joint d e W) (f : C_c(X,ℝ)) :
    Tendsto (fun p : Filled e => read d p f) (direction t : Filter (Filled e)) (𝓝 (limitRead t f)) :=
  (read_limit t f).choose_spec

def functional (t : joint d e W) : C_c(X, ℝ) →ₚ[ℝ] ℝ := by
  refine PositiveLinearMap.mk₀ { toFun := limitRead t, map_add' := ?_, map_smul' := ?_ } ?_
  · intro f g
    apply tendsto_nhds_unique (read_lim t (f+g))
    apply ((read_lim t f).add (read_lim t g)).congr'
    exact Eventually.of_forall fun p =>
      (integral_add' (integrable_cut d p.cut f.continuous)
        (integrable_cut d p.cut g.continuous)).symm
  · intro c f
    change limitRead t (c • f) = c • limitRead t f
    apply tendsto_nhds_unique (read_lim t (c • f))
    apply ((read_lim t f).const_smul c).congr'
    exact Eventually.of_forall fun p => (integral_smul (μ:=d.surfaceAreaMeasure.restrict p.cut.carrier) c (f : X → ℝ)).symm
  intro f hf
  exact ge_of_tendsto (read_lim t f) (Eventually.of_forall fun _ => integral_nonneg hf)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
