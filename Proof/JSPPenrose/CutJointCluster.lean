import JSPPenrose.CutJointCompact

/-! Every minimizing sequence has a joint cluster point, giving the first-order bound on nearly minimizing cuts. -/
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


variable [ConnectedSpace X]

theorem cluster (W : CompactExhaustion X) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hP : Tendsto (fun n => Filled.area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea)) :
    ∃ t : joint d e W, MapClusterPt t.val.2 atTop
      (fun n => (response d (P n) : Operator X → ℝ)) := by
  obtain ⟨E,φ,hφ,hE,hlim⟩ := Filled.compact W hb hP
  have he : MeasurableSet E := hE.choose_spec.meas
  have ht : Tendsto (fun n => footprint d W (P (φ n))) atTop (𝓝 (record d W E he)) :=
    (record_tendsto d W he (Z:=fun n => (P (φ n)).region)
      (fun n => (P (φ n)).domain.isCompact.measurableSet)).mpr hlim
  obtain ⟨t,_,h⟩ := lift (P:=P ∘ φ) (hP.comp hφ.tendsto_atTop) ht
  exact ⟨t,h.of_comp hφ.tendsto_atTop⟩

lemma nonempty (W : CompactExhaustion X) (hd : e.HasRequiredDecay d)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) : Nonempty (joint d e W) := by
  obtain ⟨P,hP⟩ := Filled.sequence hd (hb.mono e.boundary_subset)
  exact ⟨(cluster (P:=P) W hb hP).choose⟩

lemma near (hA : A ∈ tests d) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hr : ∀ t : joint d e W, r < t.val.2 A) :
    ∃ δ > 0, ∀ p : Filled e, Filled.area d p ≤ d.minimumSmoothEnclosingArea + δ →
      r ≤ cutFirst d A p.cut := by
  by_contra! hn
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  choose P hP hq using fun n => hn (ε n) (by unfold ε; positivity)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n => Filled.area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea) := by
    have h := he.const_add d.minimumSmoothEnclosingArea
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => Filled.lower d (P n)) hP
  obtain ⟨t,ht⟩ := cluster (P:=P) W hb hp
  have hclosed : IsClosed {L : Operator X → ℝ | L A ≤ r} :=
    isClosed_le (continuous_apply A) continuous_const
  apply (hr t).not_ge
  apply hclosed.mem_of_mapClusterPt ht
  refine Eventually.of_forall fun n => ?_
  change response d (P n) A ≤ r
  rw [response_eq _ hA]
  exact (hq n).le

end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
