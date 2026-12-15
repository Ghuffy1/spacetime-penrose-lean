import JSPPenrose.CutJoint

/-! Compactness of the simultaneous limits and lifting along any convergent sequence of minimizing regions. -/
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


lemma limits_record [ConnectedSpace X] (t : joint d e W)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) : t.val.1 ∈ family d W := by
  obtain ⟨P,hP⟩ := sample t ((area_limit t).prodMk_nhds (footprint_limit t))
  have ha : Tendsto (fun n => Filled.area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea) :=
    hP.fst_nhds
  obtain ⟨E,φ,hφ,hE,hlim⟩ := Filled.compact W hb ha
  have he : MeasurableSet E := hE.choose_spec.meas
  refine ⟨E,he,hE,?_⟩
  have h₁ := (record_tendsto d W he (Z:=fun n => (P (φ n)).region)
    (fun n => (P (φ n)).domain.isCompact.measurableSet)).mpr hlim
  exact tendsto_nhds_unique h₁ (hP.snd_nhds.comp hφ.tendsto_atTop)

lemma limits_box (t : joint d e W) : t.val.2 ∈ box d := by
  apply (compact_box d).isClosed.mem_of_tendsto (all_limits t).snd_nhds.snd_nhds
  filter_upwards [(area_limit t).eventually (gt_mem_nhds (lt_add_one _))] with p hp
  exact into_box hp.le

theorem compact [ConnectedSpace X] (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (W : CompactExhaustion X) (hb : ((𝓡∂ 3).boundary X).Nonempty) :
    IsCompact (joint d e W) := by
  refine ((compact_family e d W).prod (compact_box d)).of_isClosed_subset
    (closed_joint d e W) ?_
  intro t ht
  exact ⟨limits_record ⟨t,ht⟩ hb,limits_box ⟨t,ht⟩⟩

theorem lift {T : Records d W}
    (hP : Tendsto (fun n => Filled.area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea))
    (hT : Tendsto (fun n => footprint d W (P n)) atTop (𝓝 T)) :
    ∃ t : joint d e W, t.val.1 = T ∧ MapClusterPt t.val.2 atTop
      (fun n => (response d (P n) : Operator X → ℝ)) := by
  let L := fun n => (response d (P n) : Operator X → ℝ)
  have hh : ∀ᶠ n in atTop, L n ∈ box d := by
    filter_upwards [hP.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact into_box hn.le
  obtain ⟨J,_,hJ⟩ := (compact_box d).exists_mapClusterPt_of_frequently hh.frequently
  let l := Filter.comap L (𝓝 J) ⊓ atTop
  have : NeBot l := by
    change NeBot (𝓝 J ⊓ Filter.map L atTop) at hJ
    rwa [← Filter.push_pull',map_neBot_iff] at hJ
  have hj : Tendsto L l (𝓝 J) := tendsto_comap.mono_left inf_le_left
  have ha : Tendsto (fun n => full d W (P n)) l (𝓝 (d.minimumSmoothEnclosingArea,T,J)) :=
    (hP.mono_left inf_le_right).prodMk_nhds ((hT.mono_left inf_le_right).prodMk_nhds hj)
  have hm : (T,J) ∈ joint d e W :=
    mem_closure_of_tendsto ha (Eventually.of_forall fun n => mem_range_self (P n))
  exact ⟨⟨(T,J),hm⟩,rfl,hJ⟩

end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
