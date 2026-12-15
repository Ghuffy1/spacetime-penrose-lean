import JSPPenrose.BrayHalfPotential
import JSPPenrose.BrayHalfSphereTest
import JSPPenrose.BrayHalfMesh

/-! From a finite smooth sequence to the Euclidean terminal tests.
No regularity, even of limits of the evolving trapped regions, is required here. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfFlowMeas : MeasurableSpace M := borel M
local instance BrayHalfFlowBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


structure DiscreteFlow (D : SmoothInitialData M) (Ω : Set M) (c : SmoothCoordinateChart M)
    (E a : ℝ) (n : ℕ) (B C : ℕ → ℝ) (u v : ℕ → M → ℝ) : Prop
    extends AreaPath D Ω n a (mesh a n) u v where
  charges : DiscreteCharges E n (scaleAt a n) B C
  last : capacity (scaleAt a n n) (B n) (C n) ≤ mass E (scaleAt a n n) (B n)
  current : ∀ i ≤ n, charge D (v i) ≤ 4*Real.pi*C i
  limit : ∀ i < n, Tendsto (v i ∘ c.chart.symm) (cocompact SpatialPoint) (𝓝 1)
  grad : ∀ i < n, ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ (v i ∘ c.chart.symm) z‖ ≤ 1

namespace DiscreteFlow

variable {a d ε E Y : ℝ} {n : ℕ} {B C : ℕ → ℝ} {u v : ℕ → M → ℝ}
  (h : DiscreteFlow D Ω c E a n B C u v)

def profiles (R : ℝ) (c : SmoothCoordinateChart M)
    (v : ℕ → M → ℝ) {n : ℕ} (i : Fin n) : Profile :=
  padded (guard R) (v i ∘ c.chart.symm)

include h in
theorem majorize (R : ℝ) (z : SpatialPoint) :
    u n (c.chart.symm z) ≤ blend (scaleAt a n n) (weight (scaleAt a n))
      (profiles R c v (n:=n)) z := by
  let F := fun i => scaleAt a n i - u i (c.chart.symm z)
  have hsum : (∑ i : Fin n, (F i - F (i.val+1))) = u n (c.chart.symm z) - scaleAt a n n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)),Finset.sum_range_sub']
    simp [F,h.start,scaleAt_zero]
  rw [blend,← sub_le_iff_le_add',← hsum]
  apply Finset.sum_le_sum
  intro i _
  have hb := (padded_range (guard_range R z)
    (show (v i ∘ c.chart.symm) z ∈ Icc (0:ℝ) 1 from (h.cut _ i.isLt.le).bounds _)).2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (h.charges.positive_weight i).le)
  unfold F weight
  rw [h.update _ i.isLt,scaleAt_diff]
  dsimp only [comp_apply]
  linarith only [scaleAt_diff a n i]

include h in
theorem terminal_charge (hn : 0 < n) : charge D (v n) ≤ 4*Real.pi*(E/2 + E/2 / a^2) :=
  (h.current n le_rfl).trans (mul_le_mul_of_nonneg_left
    (last_coefficient h.charges h.last hn) (by positivity))

variable [SigmaCompactSpace M]

include h in
theorem profile_family (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hR : 0 < R) (hd : 0 ≤ d) (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (hε : 0 < ε) : ∃ L : Fin n → ℝ≥0, ∀ i, Potential
      (adjusted ((1+ε)*d) (padCost R ε) C i) (L i) (profiles R c v i) := by
  choose L hL using fun i : Fin n => potential_on_end hi ho hR hd hg
    (h.cut _ i.isLt.le) (h.sign _ i.isLt.le) (h.limit _ i.isLt)
    (h.grad _ i.isLt) (h.current _ i.isLt.le) hε
  exact ⟨L,hL⟩

omit [SigmaCompactSpace M] in
include h in
theorem sphere_bound (he : EndOfHalf Ω c)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ha : 0 < a) (hR : 0 < R) (hd : 0 < d)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (ho : chartOuterTail c R ⊆ Ω)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R)
    {P : Fin n → ℝ} {L : Fin n → ℝ≥0} (hp : profiles R c v ∈ family P L) :
    ∀ r > R, area D Ω (u n) ≤ d * coordinateSphereIntegral r
      (fun z => (blend (scaleAt a n n) (weight (scaleAt a n)) (profiles R c v (n:=n)) z)^4) := by
  refine sphere_test he hi hd hR hg ho hout (h.cont _ le_rfl)
    ((blend_continuous hp _ _).pow 4) (fun z => ?_) (fun z _ => ?_)
  · have hb := h.charges.blend_range hp z
    exact ⟨pow_nonneg hb.1 _,pow_le_one₀ hb.1 hb.2⟩
  exact pow_le_pow_left₀ (ha.le.trans (h.range n le_rfl _).1) (h.majorize R z) _

end DiscreteFlow
end Diffuse

end JSPPenrose.BrayHalf

