import JSPPenrose.AMOuterMinApproximation
import JSPPenrose.AMOuterMinValue
import JSPPenrose.AMOuterMinBackground

/-! Simultaneous interior height and gradient estimates as the cutoff penalty diverges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Gradient
variable [SigmaCompactSpace M] {R z : ℝ} {n : ℕ}

theorem Approximation.force_le (h : Approximation D E K a u δ ν m z α R ε n)
    (he : ε ≤ 1) (p : M) : |δ * unitForce a p| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg h.perturb.1]
  exact (mul_le_of_le_one_right h.perturb.1 (unitForce_le h.unit p)).trans (h.perturb.2.trans he)

def BoundedOn (D : SmoothInitialData M) (T : Set M) (A : ℝ) (u : M → ℝ) (m : ℝ) : Prop :=
  ∀ p ∈ T, |m * u p| ≤ A ∧ m * D.jangWeight u p ≤ A

theorem Window.gradient (hw : Window D S K ψ C) (hs : IsCompact T) (ht : T ⊆ interior K) :
    ∃ A > (0:ℝ), ∃ e > (0:ℝ), ∀ a : M → ℝ, SmoothUnit a → ∃ d > (0:ℝ),
      ∀ (E : Set M) (u : M → ℝ) (δ ν m z α R ε : ℝ) (n : ℕ),
      ε ≤ e → δ ≤ d → Approximation D E K a u δ ν m z α R ε n → BoundedOn D T A u m := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨U,hU,htU,hUK⟩ := exists_compact_between hs isOpen_interior ht
  obtain ⟨χ,hone,hzero,hx⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hs.isClosed htU (n := (⊤ : ℕ∞))
  have hχ : C∞ (χ : M → ℝ) := χ.property
  obtain ⟨A,hA,e,he,hval⟩ := interior_bound D hU isOpen_interior hUK
    (interior_subset.trans hw.inside)
  obtain ⟨B,hAB,hB,hbg⟩ := uniform_background D hU hχ A
  refine ⟨max A (2000*B ^ 2),lt_max_of_lt_left hA,min e 1,by positivity,?_⟩
  intro a ha
  obtain ⟨d,hd,hb⟩ := hbg a ha
  refine ⟨d,hd,?_⟩
  intro E u δ ν m z α R ε n hh hδ h
  have he' := hh.trans (min_le_left _ _)
  have h1 := hh.trans (min_le_right _ _)
  have hv := hval u (fun x => δ * unitForce a x) ν m h.smooth h.visc.le h.cap (h.small.trans he')
    (fun p hp => (h.visc3 p (interior_subset hp)).trans (by norm_num))
    (fun x _ => h.force_le h1 x) h.equation
  intro p hp
  have hp' := interior_subset (htU hp)
  refine ⟨(hv p hp').trans (le_max_left _ _),?_⟩
  have hgrad := compact_gradient (D:=coreData D ha δ) (C:=B) (u:=u) (χ:=(χ : M → ℝ)) (p:=p)
    hU h.smooth hχ (hb δ ⟨h.perturb.1,hδ⟩)
    (fun _ hx => hw.inside (interior_subset (hUK hx))) (fun x _ => hx x) hzero
    h.visc.le h.cap (h.small.trans h1) (fun x hx => (hv x hx).trans hAB)
    (fun x hx => (coreData_equation D ha δ).mpr (h.equation x (hUK hx))) hp'
    (hone.self_of_nhdsSet p hp)
  change m * D.jangWeight u p ≤ 2000 * B ^ 2 at hgrad
  exact hgrad.trans (le_max_right _ _)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
