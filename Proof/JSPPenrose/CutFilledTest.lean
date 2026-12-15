import JSPPenrose.CutWeightedL1
import JSPPenrose.CutWeightedCost
import JSPPenrose.CutFilledCompact

/-! The localized comparison holds on each smooth filled cut, with exactly its area excess as the error. -/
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

def gapTerm (D : SmoothInitialData X) (η v : X → ℝ) (E : Set X) :=
  ∫ x, speed D η x * |v x - flag E x| ∂D.volume

def energy (D : SmoothInitialData X) (η v : X → ℝ) :=
  ∫ x, η x * speed D v x ∂D.volume

def read (D : SmoothInitialData X) (p : Filled e) (η : X → ℝ) :=
  ∫ x in p.cut.carrier, η x ∂D.surfaceAreaMeasure


theorem Filled.test [ConnectedSpace X] (D : SmoothInitialData X) (p : Filled e)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (hv : SmoothUnit v) :
    read D p η ≤ energy D η v + gapTerm D η v p.region +
      (area D p - D.minimumSmoothEnclosingArea) := by
  let : SecondCountableTopology X := e.secondCountableTopology
  obtain ⟨g,U,L,r,h⟩ := strip D p.domain hb
  let κ := fun n : ℕ => r * (1 / ((n:ℝ)+1))
  have hκ (n : ℕ) : κ n ∈ Ioc (0:ℝ) r := by
    have hr := h.radius
    refine ⟨by unfold κ; positivity,mul_le_of_le_one_right hr.le ?_⟩
    exact (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_left (by positivity))).trans
      (by norm_num)
  have ht : Tendsto κ atTop (𝓝 0) := by
    simpa [κ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r

  let F := fun n => taper p.domain g U (κ n)
  have hl : Near D p.region F atTop := h.local_limit hκ ht
  have ha := hl.mismatch p.domain.isCompact.measurableSet
    (fun n K hk => D.continuous_integrableOn_compact (h.admissible (hκ n)).unit.1.continuous hk)
    (speed_cont D he.1) (speed_supp D hc) hv.1.continuous
  exact le_of_tendsto_of_tendsto (h.weighted_cost hκ ht he)
    ((ha.const_add (energy D η v)).add ((h.cost hκ ht).sub_const D.minimumSmoothEnclosingArea))
      (Eventually.of_forall fun n => (h.admissible (hκ n)).test D he hc hi hv)

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
