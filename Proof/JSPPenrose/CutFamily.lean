import JSPPenrose.CutBVThin
import JSPPenrose.CutChoice
import JSPPenrose.CutRecord
import JSPPenrose.CutLattice

/-! Every sequence of scalar minimizers has a subsequence converging to a scalar minimizer in local L¹. -/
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


open Filter Topology


theorem compact_family (e : AsymptoticEnd X) (D : SmoothInitialData X)
    (W : CompactExhaustion X) : IsCompact (family D W) := by
  apply IsSeqCompact.isCompact
  intro t ht
  choose Z hz hmin he using (show ∀ n, ∃ (E : Set X) (ha : MeasurableSet E),
    Minimizer D E ∧ record D W E ha = t n from ht)
  obtain ⟨F,hf,hthin,hc⟩ := select W hmin
  obtain ⟨E,φ,hφ,hE,hlim⟩ := hthin.compact e hf hz hc
  refine ⟨record D W E hE.meas,⟨E,hE.meas,⟨_,hE⟩,rfl⟩,φ,hφ,?_⟩
  exact ((record_tendsto D W hE.meas (Z:=Z ∘ φ) (fun n => hz (φ n))).mpr hlim).congr'
    (Eventually.of_forall fun n => he (φ n))

namespace Index

variable {s t : family d W}

def set (t : family d W) : Set X := t.property.choose

theorem meas (t : family d W) : MeasurableSet (set t) := t.property.choose_spec.choose

theorem minimizing (t : family d W) : Minimizer d (set t) :=
  t.property.choose_spec.choose_spec.1

theorem eq_record (t : family d W) : record d W (set t) (meas t) = t.val :=
  t.property.choose_spec.choose_spec.2

theorem converge {u : ℕ → family d W} (h : Tendsto u atTop (𝓝 t)) :
    LocalL1 d (set t) (fun n => flag (set (u n))) := by
  apply (record_tendsto d W (meas t) (Z:=fun n => set (u n)) (fun n => meas (u n))).mp
  simp only [eq_record]
  exact (continuous_subtype_val.tendsto _).comp h

end Index


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
