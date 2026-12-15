import JSPPenrose.AMOuterPocketTest
import JSPPenrose.AMOuterPocketField

/-! A compact separated part of the exterior support cannot meet a regular touching zero level. -/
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

open Robinson.Cuts

theorem isolate [SigmaCompactSpace M] (hk : IsCompact K)
    (hs : IsClosed S) (hd : Disjoint K S) :
    ∃ θ : M → ℝ, SmoothUnit θ ∧ HasCompactSupport θ ∧
      (∀ x ∈ K, θ =ᶠ[𝓝 x] fun _ => 1) ∧ (∀ x ∈ S, θ =ᶠ[𝓝 x] fun _ => 0) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨A,ha,hh,_⟩ := exists_compact_between hk isOpen_univ (subset_univ _)
  have hu : Disjoint (S ∪ (interior A)ᶜ) K :=
    disjoint_left.mpr fun x hx h => by
      rcases hx with h'|h'
      · exact disjoint_left.mp hd h h'
      exact h' (hh h)
  obtain ⟨ρ,hz,ho,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    (hs.union isOpen_interior.isClosed_compl) hk.isClosed hu (n:=(⊤:ℕ∞))
  refine ⟨ρ,⟨ρ.property,hr⟩,?_,fun _ hx => ho.filter_mono (nhds_le_nhdsSet hx),
    fun _ hx => hz.filter_mono (nhds_le_nhdsSet (Or.inl hx))⟩
  refine ha.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ ha.isClosed)
  exact fun x hx => Classical.byContradiction fun h =>
    hx (hz.self_of_nhdsSet x (Or.inr (fun h' => h (interior_subset h'))))

theorem pocket_excludes_contact (e : AsymptoticEnd M) (hm : Minimizer D E)
    (hk : IsCompact K) (hs : IsClosed S) (hd : Disjoint K S) (hcov : phase D Eᶜ = K ∪ S)
    (hF : C∞ F) (hr : ∀ x, F x = 0 → mvfderiv (I:=𝓡∂ 3) F x ≠ 0)
    (hn : ∀ x ∈ K, F x ≤ 0) (hp : p ∈ K) : F p < 0 := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  refine (hn p hp).lt_of_ne fun he => ?_
  obtain ⟨θ,hu,hc,h₁,h₀⟩ := isolate hk hs hd
  obtain ⟨g,hg,hg',hv⟩ := pocket_field D hF hk hr hn
  have hz (x) (hx : x ∈ phase D Eᶜ) : speed D θ x = 0 := by
    rcases hcov.subset hx with h|h
    · exact speed_zero D (h₁ x h)
    exact speed_zero D (h₀ x h)
  have hh (x) (hx : x ∈ K) :
      D.scalarGreenIntegrand F (θ*g) x = D.scalarGreenIntegrand F g x := by
    have ha : θ*g =ᶠ[𝓝 x] g := by
      filter_upwards [h₁ x hx] with y hy
      simp only [Pi.mul_apply,show θ y = 1 from hy,one_mul]
    rw [scalarGreenIntegrand,scalarGreenIntegrand,mvfderiv_eq_of_eventuallyEq ha,ha.eq_of_nhds]
  have hpos (x) (hx : x ∈ phase D Eᶜ) : 0 ≤ D.scalarGreenIntegrand F (θ*g) x := by
    rcases hcov.subset hx with h|h
    · exact (hg' x h).trans_eq (hh x h).symm
    have ha : x ∉ tsupport (θ*g) := fun hx => notMem_tsupport_iff_eventuallyEq.mpr
      (h₀ x h) (tsupport_mul_subset_left hx)
    exact (D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport F _ ha).ge
  have hl := support_integral hm.choose_spec.meas.compl (hcov.symm.subset (Or.inl hp))
    (D.scalarGreenIntegrand_continuous hF (hu.1.mul hg)) (pocket_field_compact D F hc.mul_right)
    hpos (pocket_test e hm hF hg hu hc hz)
  exact (hv p hp he).not_ge ((hh p hp).symm.trans_le hl)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
