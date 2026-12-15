import JSPPenrose.CutFilledTest
import JSPPenrose.CutJointRigidity

/-! Convergence of enclosed regions in the joint family and passage to weighted volume tests. -/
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

def region (t : joint d e W) : Set X := Cuts.Index.set (JointIndex hb t)

lemma measurable (t : joint d e W) : MeasurableSet (region hb t) :=
  Cuts.Index.meas (JointIndex hb t)

lemma minimum (t : joint d e W) : Minimizer d (region hb t) :=
  Cuts.Index.minimizing (JointIndex hb t)

lemma optimal (t : joint d e W) : Optimal d (region hb t) := by
  let : SecondCountableTopology X := e.secondCountableTopology
  exact (minimum hb t).optimal

lemma near_region (t : joint d e W) :
    Near d (region hb t) (fun p : Filled e => flag p.region) (along t) := by
  have H : Tendsto (footprint d W) (along t)
      (𝓝 (record d W (region hb t) (measurable hb t))) := by
    have he : record d W (region hb t) (measurable hb t) = t.val.1 :=
      Cuts.Index.eq_record (JointIndex hb t)
    rw [he]
    exact footprint_limit t
  intro K hK
  obtain ⟨j,hj⟩ := W.exists_superset_of_isCompact hK
  have h' := tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp H j)
  simp_rw [footprint,record_distance] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro p
  refine setIntegral_mono_set
    (((integrable_flag d (W.isCompact j) p.domain.isCompact.measurableSet).sub
      (integrable_flag d (W.isCompact j) (measurable hb t))).abs) ?_ (Eventually.of_forall hj)
  exact Eventually.of_forall fun _ => abs_nonneg _

lemma volume_limit (t : joint d e W) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun p : Filled e => ∫ x in p.region, f x ∂d.volume) (along t)
      (𝓝 (∫ x in region hb t, f x ∂d.volume)) := by
  have eq (S : Set X) (hS : MeasurableSet S) :
      (∫ x, f x * flag S x ∂d.volume) = ∫ x in S, f x ∂d.volume := by
    rw [← integral_indicator hS]
    exact integral_congr_ae (Eventually.of_forall fun x => by by_cases h : x ∈ S <;> simp [flag,h])
  have ha := weighted_L1 d (f:=flag (region hb t)) (H:=fun p : Filled e => flag p.region)
    (fun K hk => integrable_flag d hk (measurable hb t))
    (fun p K hk => integrable_flag d hk p.domain.isCompact.measurableSet) (near_region hb t) hf hc
  rw [eq _ (measurable hb t)] at ha
  exact ha.congr' (Eventually.of_forall fun p => eq _ p.domain.isCompact.measurableSet)

lemma gap_limit (t : joint d e W) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hv : SmoothUnit v) :
    Tendsto (fun p : Filled e => gapTerm d η v p.region) (along t)
      (𝓝 (gapTerm d η v (region hb t))) :=
  (near_region hb t).mismatch (measurable hb t)
    (fun p _ hk => integrable_flag d hk p.domain.isCompact.measurableSet)
    (speed_cont d he.1) (speed_supp d hc) hv.1.continuous
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
