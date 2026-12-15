import JSPPenrose.CutSubmodular
import JSPPenrose.CutMinimizer

/-! Minimizing scalar cuts are closed under intersection and union. -/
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


omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma sort_error (hε : 0 < ε) (E G : Set X) (f g : X → ℝ) (y : X) :
    |lo ε f g y - flag (E ∩ G) y| ≤ |f y - flag E y| + |g y - flag G y| + ε ∧
    |hi ε f g y - flag (E ∪ G) y| ≤ |f y - flag E y| + |g y - flag G y| + ε := by
  have h₀ : flag (E ∩ G) y = min (flag E y) (flag G y) ∧
      flag (E ∪ G) y = max (flag E y) (flag G y) := by
    by_cases he : y ∈ E <;> by_cases hg : y ∈ G <;> simp [flag,indicator,he,hg]
  rw [h₀.1,h₀.2,lo,hi]
  have h := soft hε (f y) (g y)
  have hk : max |f y - flag E y| |g y - flag G y| ≤ |f y - flag E y| + |g y - flag G y| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hl := abs_le.mp ((abs_min_sub_min_le_max _ _ _ _).trans hk)
  have hu := abs_le.mp ((abs_max_sub_max_le_max _ _ _ _).trans hk)
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hl.1,hl.2,hu.1,hu.2,h.1,h.2.1,h.2.2.1,h.2.2.2.1,hε]

theorem Minimizer.inter_union [SecondCountableTopology X] (hE : Minimizer d E)
    (hG : Minimizer d G) : Minimizer d (E ∩ G) ∧ Minimizer d (E ∪ G) := by
  obtain ⟨F,hE⟩ := hE
  obtain ⟨Q,hG⟩ := hG
  let κ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < κ n := by unfold κ; positivity
  have hs (n : ℕ) := sort (hp n) (hE.adm n) (hG.adm n)
  let L := fun n => lo (κ n) (F n) (Q n)
  let U := fun n => hi (κ n) (F n) (Q n)
  have hl (n : ℕ) : d.minimumSmoothEnclosingArea ≤ total d (L n) := (hs n).1.lower d
  have hu (n : ℕ) : d.minimumSmoothEnclosingArea ≤ total d (U n) := (hs n).2.lower d
  have hb (n : ℕ) : total d (L n) + total d (U n) ≤ total d (F n) + total d (Q n) :=
    submodular d (hE.adm n) (hG.adm n) (hp n)
  have ht := (hE.cost.add hG.cost).sub_const d.minimumSmoothEnclosingArea
  rw [add_sub_cancel_right] at ht
  refine ⟨⟨L,hE.meas.inter hG.meas,fun n => (hs n).1,?_,?_⟩,
    ⟨U,hE.meas.union hG.meas,fun n => (hs n).2,?_,?_⟩⟩
  · exact local_limit hE hG hκ (hE.meas.inter hG.meas) (fun n => (hs n).1.unit.1)
      fun n y => (sort_error (hp n) E G (F n) (Q n) y).1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hl
      fun n => le_sub_iff_add_le.mpr ((add_le_add le_rfl (hu n)).trans (hb n))
  · exact local_limit hE hG hκ (hE.meas.union hG.meas) (fun n => (hs n).2.unit.1)
      fun n y => (sort_error (hp n) E G (F n) (Q n) y).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hu
    fun n => le_sub_iff_add_le'.mpr ((add_le_add (hl n) le_rfl).trans (hb n))


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
