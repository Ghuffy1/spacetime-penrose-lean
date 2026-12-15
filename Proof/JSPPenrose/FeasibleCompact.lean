import JSPPenrose.FeasibleFrame

/-! Uniform feasibility on compact sets from the first variation on the active unit directions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

open Patch
variable {c : X → E} {u : E}

variable {D : ℝ → SmoothInitialData X} {a : Slots d → ℝ} {K : Set X}

def chartScore (D : ℝ → SmoothInitialData X) (c : X → E) (s : ℝ) (z : X × E) :=
  score (D s) z.1 (axes c z.2 z.1)

structure ConstraintChange (D : ℝ → SmoothInitialData X) (w : X → ℝ)
    (a : Slots d → ℝ) : Prop where
  initial : D 0 = d
  local_test : ∀ (x : X) (u : E), u ≠ 0 →
    let C := extChartAt (𝓡∂ 3) x
    ∃ l : ℝ, Change (chartScore D C) (x,u) l ∧
      ∀ z : Ray d, z.base = x →
        HEq z.v (unitAt d x (axes C u x)) → l = w x * a (some z)

namespace ConstraintChange
variable (H : ConstraintChange D w a)
include H
omit [T2Space X]

lemma near (hw : ∀ x, 0 < w x) (ha : Positive a) (hd : d.SatisfiesDominantEnergyCondition)
    (x : X) : ∀ᶠ p : ℝ × X in ((𝓝[>] 0) ×ˢ 𝓝 x), StrictAt (D p.1) p.2 := by
  let C : X → E := extChartAt (𝓡∂ 3) x
  let L := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x
  have hn : ∀ z, 0 ≤ chartScore D C 0 z := by
    intro z
    rw [chartScore,H.initial]
    exact score_nonneg (hd _) _
  have hh : ∀ᶠ r : (ℝ × X) × E in L ×ˢ 𝓝ˢ (sphere (0:E) 1),
      0 < chartScore D C r.1.1 (r.1.2,r.2) := by
    apply (isCompact_sphere (0:E) 1).mem_prod_nhdsSet_of_forall
    intro u hu
    have hu' : u ≠ 0 := by
      rintro rfl
      simp at hu
    obtain ⟨l,h,h'⟩ := H.local_test x u hu'
    have hp : chartScore D C 0 (x,u) = 0 → 0 < l := by
      intro he
      rw [chartScore,H.initial] at he
      change score d x (axes C u x) = 0 at he
      have ht := axes_ne_zero (Chart.coord (mem_extChartAt_source (I := 𝓡∂ 3) x)) hu'
      let z : Ray d := ⟨x,_,(unit_sq d ht).le,by rw [score] at he; linarith only [he]⟩
      obtain ⟨ε,hε,he'⟩ := ha
      rw [h' z rfl HEq.rfl]
      exact mul_pos (hw _) (hε.trans_le (he' _))
    have hlt := h.strict (Eventually.of_forall hn) hp
    rw [nhds_prod_eq] at hlt
    exact tendsto_prodAssoc.eventually hlt
  filter_upwards [hh.curry,tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 3) x)]
    with p hp hC
  exact strict_of_frame (Chart.coord hC) fun u hu => hp.self_of_nhdsSet u hu

theorem compact (hw : ∀ x, 0 < w x) (ha : Positive a) (hd : d.SatisfiesDominantEnergyCondition)
    (hK : IsCompact K) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K, StrictAt (D s) x := by
  have hu : ∀ᶠ p : ℝ × X in ((𝓝[>] 0) ×ˢ 𝓝ˢ K), StrictAt (D p.1) p.2 :=
    hK.mem_prod_nhdsSet_of_forall fun y _ => H.near hw ha hd y
  exact hu.curry.mono fun _ h => h.self_of_nhdsSet

end ConstraintChange
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
