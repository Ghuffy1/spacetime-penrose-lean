import JSPPenrose.CutTaperCost
import JSPPenrose.CutEndArea

/-! Compactness of smooth filled enclosing cuts at the minimum, with no assumed smooth limiting set. -/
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

namespace Filled


variable [ConnectedSpace X]

lemma approximate (D : SmoothInitialData X) (p : Filled e)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hK : IsCompact K) (ha : 0 < a) :
    ∃ f : X → ℝ, Admissible f ∧
      (∫ x in K, |f x - flag p.region x| ∂D.volume) < a ∧ dist (total D f) (area D p) < a := by
  obtain ⟨g,U,L,r,h⟩ := strip D p.domain hb
  let κ := fun n : ℕ => r * (1 / ((n:ℝ)+1))
  have hκ (n : ℕ) : κ n ∈ Ioc (0:ℝ) r := by
    have hr := h.radius
    refine ⟨by unfold κ; positivity,mul_le_of_le_one_right hr.le ?_⟩
    exact (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_left (by positivity))).trans
      (by norm_num)
  have ht : Tendsto κ atTop (𝓝 0) := by
    simpa [κ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r
  obtain ⟨n,h₁,h₂⟩ := (((h.local_limit hκ ht K hK).eventually (gt_mem_nhds ha)).and
    ((h.cost hκ ht).eventually (ball_mem_nhds _ ha))).exists
  exact ⟨_,h.admissible (hκ n),h₁,h₂⟩

theorem transitions (D : SmoothInitialData X) (P : ℕ → Filled e)
    (W : CompactExhaustion X) (hb : ((𝓡∂ 3).boundary X).Nonempty) :
    ∃ F : ℕ → X → ℝ, (∀ n, Admissible (F n)) ∧
      Thin D F (fun n => (P n).region) W ∧
      Tendsto (fun n => total D (F n) - area D (P n)) atTop (𝓝 0) := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hthin hcost using fun n => approximate D (P n) hb (W.isCompact n)
    (show 0 < r n by unfold r; positivity)
  refine ⟨F,hF,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hthin n).le)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right,Real.norm_eq_abs,← Real.dist_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => dist_nonneg) (fun n => (hcost n).le)

theorem compact (W : CompactExhaustion X) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hp : Tendsto (fun n => area d (P n)) atTop (𝓝 d.minimumSmoothEnclosingArea)) :
    ∃ (E : Set X) (φ : ℕ → ℕ), StrictMono φ ∧ Minimizer d E ∧
      LocalL1 d E (fun n => flag (P (φ n)).region) := by
  obtain ⟨F,hf,hthin,hc⟩ := transitions d P W hb
  have hh : Tendsto (fun n => total d (F n)) atTop (𝓝 d.minimumSmoothEnclosingArea) := by
    simpa using hc.add hp
  obtain ⟨E,φ,hφ,hE,hl⟩ := hthin.compact e hf
    (fun n => (P n).domain.isCompact.measurableSet) hh
  exact ⟨E,φ,hφ,⟨_,hE⟩,hl⟩

theorem nonempty_family (W : CompactExhaustion X)
    (hd : e.HasRequiredDecay d) (hb : ((𝓡∂ 3).boundary X).Nonempty) :
    (family d W).Nonempty := by
  obtain ⟨P,hP⟩ := sequence hd (hb.mono e.boundary_subset)
  obtain ⟨E,_,_,hE,_⟩ := compact (P:=P) W hb hP
  have he : MeasurableSet E := hE.choose_spec.meas
  exact ⟨record d W E he,E,he,hE,rfl⟩

end Filled


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
