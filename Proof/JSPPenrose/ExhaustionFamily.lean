import JSPPenrose.PhysicalExhaustionData

/-! The physical systems on equal-radius cuts. Each solution satisfies the two equations and the closed height constraint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

omit [T2Space M] in
theorem positive : 0 < P.n := lt_of_lt_of_le (by norm_num) P.hn

def cut (r : ℝ) := twoEndTruncation P.c P.b r r

def weight (q : ℝ) := twoEndWeight P.c P.b (max 1 (max P.r₁ P.r₂)) q

def ρ (x : M) := P.κ * P.weight 4 x

def input (F Z : M → ℝ) := reflectedDirichletInput F Z P.n 0 P.δ P.τ P.ε P.size
  P.positive P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty

structure Solution where
  r : ℝ
  F : M → ℝ
  Z : M → ℝ
  equations : RegularVariationalCut data (P.input F Z) (P.cut r)
  floor : ∀ x ∈ P.cut r, -P.ε ≤ truncationHeight data (P.cut r) F Z P.n P.positive x

def Available (R : SheetReflection data) (lower : ℝ) : Prop :=
  ∀ᶠ r : ℝ in atTop, ∃ u : P.Solution, u.r = r ∧
    (∀ x, u.F (R.map x) = -u.F x) ∧ (∀ x, u.Z (R.map x) = u.Z x) ∧
    (∀ x ∈ P.cut r, lower ≤ truncationHeight data (P.cut r) u.F u.Z P.n P.positive x)

theorem cut_compact (r : ℝ) : IsCompact (P.cut r) :=
  isCompact_twoEndTruncation_of_one_cut P.c P.b P.geom.initial P.geom.first_exterior P.geom.second_exterior

omit [T2Space M] in
theorem cuts_grow : Monotone P.cut :=
  fun _ _ h => twoEndTruncation_mono P.c P.b h h

theorem covers_compact {K : Set M} (hk : IsCompact K) :
    ∀ᶠ r : ℝ in atTop, K ⊆ interior (P.cut r) :=
  eventually_compact_subset_interior_twoEndTruncation P.c P.b P.geom.disjoint P.geom.core hk

omit [T2Space M] in
theorem weights : Continuous P.ρ ∧ Continuous (P.weight 4) ∧ Continuous (P.weight (2*P.β)) ∧
    ∀ x, 0 < P.ρ x ∧ P.weight 4 x ∈ Icc (0:ℝ) 1 ∧ P.weight (2*P.β) x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁,range,_,_⟩ := physical_two_end_penalty_weights P.c P.b P.geom.disjoint P.r₁ P.r₂
    P.β P.hβ P.geom.first_exterior P.geom.second_exterior P.geom.core
  exact ⟨continuous_const.mul h₀.continuous,h₀.continuous,h₁.continuous,fun x =>
    ⟨mul_pos P.hκ (range x).1.1,⟨(range x).1.1.le,(range x).1.2⟩,⟨(range x).2.1.le,(range x).2.2⟩⟩⟩

theorem ceiling :
    ∃ B > (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ P.cut u.r, u.Z x ≤ B := by
  obtain ⟨core,hcore,support⟩ := P.geom.tensor_support
  obtain ⟨L,hit⟩ := (P.covers_compact hcore).exists
  obtain ⟨hρ,h₀,h₁,range⟩ := P.weights
  obtain ⟨C,high⟩ := two_end_active_support_ceiling P.c P.b data P.r₁ P.r₂ P.rate P.geom core
    hcore support P.n P.δ P.τ P.ε P.size P.positive P.hδ.1 P.hτ P.nonneg P.ρ (P.weight 4)
    (P.weight (2*P.β)) hρ h₀ h₁ range P.penalty P.pen P.range P.off L hit
  obtain ⟨B,hB,bound⟩ := variational_ceiling_from_tensor_support (M := M) P.n P.δ P.τ P.ε
    P.size C P.positive P.hδ.1 P.hτ P.nonneg P.penalty P.pen P.range P.off
  refine ⟨B,hB,L,?_⟩
  intro u hu
  refine bound data (P.cut u.r) core (P.cut_compact _) (fun x _ => P.geom.interior x)
    hcore.isClosed support P.ρ (P.weight 4) (P.weight (2*P.β)) hρ h₀ h₁ (fun x _ => range x)
    0 (by norm_num) u.F u.Z u.equations ?_
  intro _ x hx
  specialize high u.r hu u.r hu 0 ⟨le_rfl,zero_le_one⟩ u.F u.Z
  rw [physical_parameter] at high
  exact high u.equations u.floor x hx.2

end JSPPenrose.FixedProfileJet.ExhaustionData
