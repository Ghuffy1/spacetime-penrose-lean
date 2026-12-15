import JSPPenrose.AMOuterMinGreen
import JSPPenrose.AMOuterSigmaBelt

/-! Choosing a steep strip and a transition scale together. -/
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

open Chart

variable [SigmaCompactSpace M] {R z t : ℝ} {n : ℕ}

structure Selection (D : SmoothInitialData M) (S : Set M) (u : M → ℝ)
    (ν m z α R ε : ℝ) (n : ℕ) : Prop where
  reg : C∞ u
  cap : 0 < m
  visc : 0 < ν
  scale : 0 < α
  small : m ≤ ε
  thin : α ≤ ε
  center : |α*z| ≤ ε
  visc5 : ν ≤ m^5
  high : ∀ p ∈ S, ν * D.jangWeight u p ^ n ≤ ε
  visc3 : ∀ p ∈ S, ν * D.jangWeight u p ^ 3 ≤ 1/4
  eqn : ∀ p ∈ S, D.regularizedJang D.secondFundamentalForm m u p + ν * D.laplacian u p = 0
  strip : Strip D u ν m S R 0 ε z

theorem select (D : SmoothInitialData M) (hs : IsCompact S) (hi : S ⊆ (𝓡∂ 3).interior M)
    (hβ : 0 < β) (ht : 0 < t) (hε : 0 < ε) (R : ℝ) (n : ℕ) :
    ∃ (u : M → ℝ) (ν m z α : ℝ), Selection D S u ν m z α R ε n ∧
      α ≤ t ∧ m ≤ α*β := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  obtain ⟨T,hT,hst,hTi⟩ := exists_compact_between hs ho hi
  obtain ⟨N,_,hsol⟩ := compact_solutions_sigma D hT hTi
  obtain ⟨K,hK,hg⟩ := Gradient.interior_gradient D hs isOpen_interior hst
    (fun _ hx => hTi (interior_subset hx)) N
  obtain ⟨d,hd,H⟩ := steep_strip D N hTi hs hst R 0 (show 0 < min ε (ε*β) by positivity)
  let m := min 1 (min d (min ε (min (ε*β) (t*β))))
  have hm : 0 < m := by unfold m; positivity
  have hl : m ≤ 1 ∧ m ≤ d ∧ m ≤ ε ∧ m ≤ ε*β ∧ m ≤ t*β := by
    simp only [← le_min_iff]; exact le_rfl
  let ν := min (m ^ 5) (min (ε/(K/m)^n) ((1/4)/(K/m)^3))
  have hν : 0 < ν := by unfold ν; positivity
  have hν' : ν ≤ m ^ 5 ∧ ν ≤ ε/(K/m)^n ∧ ν ≤ (1/4)/(K/m)^3 := by
    simp only [← le_min_iff]; exact le_rfl
  obtain ⟨u,h⟩ := hsol ν m hν hm
  obtain ⟨z,hz⟩ := H _ _ _ h hν'.1 hl.2.1
  have hw (k : ℕ) (p : M) (hp : p ∈ S) : ν * D.jangWeight u p ^ k ≤ ν * (K/m)^k := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.jangWeight_pos _ _).le ?_ _) hν.le
    rw [le_div_iff₀ hm,mul_comm]
    exact hg _ _ _ hν.le hm hl.1 h.reg.contMDiffOn
      (fun x hx => h.bound x (interior_subset hx)) (fun x hx => h.eqn x (interior_subset hx)) p hp
  refine ⟨u,ν,m,z,m/β,
    ⟨h.reg,hm,hν,by positivity,hl.2.2.1,(div_le_iff₀ hβ).mpr hl.2.2.2.1,?_,hν'.1,
     fun p hp => (hw n p hp).trans ((le_div_iff₀ (by positivity)).mp hν'.2.1),
     fun p hp => (hw 3 p hp).trans ((le_div_iff₀ (by positivity)).mp hν'.2.2),
     fun p hp => h.eqn p (interior_subset (hst hp)),
     ⟨fun v hv => (hz.close v hv).trans (min_le_left _ _),hz.steep,hz.reg,hz.viscosity,
      fun p hp hv => (hz.expansion p hp hv).trans (min_le_left _ _)⟩⟩,
    (div_le_iff₀ hβ).mpr hl.2.2.2.2,by rw [div_mul_cancel₀ _ hβ.ne']⟩
  have hh := (hz.close z (by simp)).trans (min_le_right _ _)
  rw [sub_zero] at hh
  rw [div_mul_eq_mul_div,abs_div,abs_of_pos hβ,div_le_iff₀ hβ]
  exact hh

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
