import JSPPenrose.AMOuterObstacleSeparate

/-! A smooth nonnegative factor with regular zero set precisely on exposed boundary components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

theorem expose_factor (e : AsymptoticEnd M) (h : MeasurableSet E)
    (hs : Disjoint ((𝓡∂ 3).boundary M) (surface D E)) :
    ∃ g : M → ℝ, C∞ g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p, g p = 0 ↔ p ∈ (𝓡∂ 3).boundary M ∩ phase D Eᶜ) ∧
      ∀ p, g p = 0 → mvfderiv (I := 𝓡∂ 3) g p ≠ 0 := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨f,hf,hn,hz,_,hd⟩ := D.exists_positive_physical_defining_function e
  let S := (𝓡∂ 3).boundary M ∩ phase D Eᶜ
  have hc : IsClosed S := D.compact_boundary.isClosed.inter (phase_closed D _)
  have hu : Disjoint S (phase D E) :=
    disjoint_left.mpr fun _ hp h' => disjoint_left.mp hs hp.1 ⟨h',hp.2⟩
  obtain ⟨ρ,hρ,ho,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    hc (phase_closed D _) hu (n := (⊤ : ℕ∞))
  let g := fun p => f p + ρ p
  have he (p) (hp : p ∈ S) : g =ᶠ[𝓝 p] f := by
    filter_upwards [hρ.filter_mono (nhds_le_nhdsSet hp)] with y hy
    simp only [g,hy,add_zero]
  have hv (p) : g p = 0 ↔ p ∈ S := by
    constructor
    · intro hp
      have h₀ : f p = 0 := le_antisymm ((le_add_of_nonneg_right (hr p).1).trans hp.le) (hn p)
      refine ⟨(hz p).mp h₀,(phase_or D h p).resolve_left fun hm => ?_⟩
      change f p + ρ p = 0 at hp
      rw [h₀,zero_add,ho.self_of_nhdsSet p hm] at hp
      exact one_ne_zero hp
    exact fun hp => (he p hp).eq_of_nhds.trans ((hz p).mpr hp.1)
  refine ⟨g,hf.add ρ.property,fun p => add_nonneg (hn p) (hr p).1,hv,?_⟩
  intro p hp hh
  have hp' := (hv p).mp hp
  have hu' : mvfderiv (I:=𝓡∂ 3) g p = mvfderiv (I:=𝓡∂ 3) f p := (he p hp').mfderiv_eq
  have hd' : 0 < mvfderiv (I:=𝓡∂ 3) f p (D.boundaryUnitNormal.value ⟨p,hp'.1⟩) := hd ⟨p,hp'.1⟩
  rw [hu'] at hh
  exact hd'.ne' (by rw [hh,ContinuousLinearMap.zero_apply])

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
