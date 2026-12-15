import JSPPenrose.CutJointCalibration
import JSPPenrose.AMOuterMinPhase

/-! The limiting area measure cannot charge a pure phase in the interior. -/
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

lemma support_phase (t : joint d e W) (hx : x ∈ (μ t).support)
    (hi : x ∈ (𝓡∂ 3).interior X) : x ∈ surface d (region hb t) := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let S := region hb t
  have he : MeasurableSet S := measurable hb t
  suffices ∀ (a : ℝ), a ∈ Icc (0:ℝ) 1 →
      ¬ (∀ᶠ y in 𝓝 x, (y ∈ phase d S → a = 1) ∧ (y ∈ phase d Sᶜ → a = 0)) by
    constructor
    · by_contra hn
      apply this 0 ⟨le_rfl,zero_le_one⟩
      filter_upwards [(phase_closed d S).isOpen_compl.mem_nhds hn] with y hy
      exact ⟨fun h => (hy h).elim, fun _ => rfl⟩
    by_contra hn
    apply this 1 ⟨zero_le_one,le_rfl⟩
    filter_upwards [(phase_closed d Sᶜ).isOpen_compl.mem_nhds hn] with y hy
    exact ⟨fun _ => rfl,fun h => (hy h).elim⟩
  intro a ha h
  have hn := ((𝓡∂ 3).isOpen_interior (n:=∞) (by simp)).mem_nhds hi
  obtain ⟨b,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡∂ 3) x).mem_iff.mp
    (inter_mem hn h)
  have hη : SmoothUnit (b : X → ℝ) := ⟨b.contMDiff,fun y => ⟨b.nonneg,b.le_one⟩⟩
  have hpos : 0 < ∫ y, b y ∂μ t := by
    rw [integral_pos_iff_support_of_nonneg (fun y => b.nonneg)
      (integrable_μ t b.continuous b.hasCompactSupport)]
    rw [Measure.mem_support_iff_forall] at hx
    apply hx
    exact b.continuous.continuousAt.eventually (eventually_ne_nhds (by rw [b.eq_one]; norm_num))
  have hm := comparison hb t hη b.hasCompactSupport (fun _ hy => (hs hy).1)
    (v:=fun _ => a) ⟨contMDiff_const,fun _ => ha⟩
  have hz : energy d b (fun _ => a) = 0 := by
    simp only [energy,Strip.vanish d (f:=fun _ => a) (a:=a) EventuallyEq.rfl,mul_zero,integral_zero]
  have hg : gapTerm d b (fun _ => a) S = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_binary d he] with y hy
    by_cases ht : y ∈ tsupport b
    · have hk := (hs ht).2
      by_cases ha : y ∈ S
      · simp [flag,ha,hk.1 (hy.1 ha)]
      simp [flag,ha,hk.2 (hy.2 ha)]
    simp [Level.zero_speed d ht]
  exact hpos.not_ge (hm.trans_eq (by rw [hz,hg,zero_add]))

theorem carried (t : joint d e W) :
    ∀ᵐ x ∂μ t, x ∈ surface d (region hb t) ∪ (𝓡∂ 3).boundary X := by
  let : SecondCountableTopology X := e.secondCountableTopology
  filter_upwards [Measure.support_mem_ae (μ:=μ t)] with x hx
  exact or_iff_not_imp_right.mpr fun h =>
    support_phase hb t hx (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr h)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
