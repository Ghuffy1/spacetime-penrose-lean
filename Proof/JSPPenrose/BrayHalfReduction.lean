import JSPPenrose.BrayHalfIteration

/-! A reduction to a capacitary approximation problem and a one-metric mass bound.
No motion of smooth surfaces or long-time asymptotic convergence is needed. -/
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

local instance BrayHalfReductionMeas : MeasurableSpace M := borel M
local instance BrayHalfReductionBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {E a δ : ℝ} {S : ClosedSurface M} {J : SheetReflection D}

theorem choose_geometry (hm : MinimalHalf D Ω S c b E) :
    ∃ r R q, 1/2 < q ∧ q < 1 ∧ PreparedHeightGeometry D c b r R q := by
  obtain ⟨r,R,q,hq,h⟩ := hm.geometry
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min hq (by norm_num : (1:ℝ)/2 < 1))
  have hpq := hp'.le.trans (min_le_left _ _)
  exact ⟨r,R,p,hp,hp'.trans_le (min_le_right _ _),
    ⟨h.disjoint,by linarith only [hp],h.first_exterior,h.second_exterior,
      h.interior,h.core,h.initial,DerivativeDecay.mono_rate hpq h.first_decay,
      DerivativeDecay.mono_rate hpq h.second_decay,h.tensor_support⟩⟩

theorem Source.obstacle_seam (h : Source D Ω c q a F) (ha : 0 < a)
    (hΩ : SmoothHalf J Ω S c) (hz : ∀ p, D.secondFundamentalForm p = 0) :
    frontier Ω ⊆ obstacle (h.physical ha) :=
  obstacle_contains (by rw [hΩ.boundary]; exact S.isCompact) (h.seam ha hΩ hz 0)

theorem local_bound (hm : MinimalHalf D Ω S c b E)
    (hg : PreparedHeightGeometry D c b r R q)
    (happ : ∀ K : Set M, IsCompact K → frontier Ω ⊆ K →
      ∀ δ > (0:ℝ), ∃ f, Cut D Ω c q f ∧ Disjoint (tsupport f) K ∧
        charge D f ≤ dirichlet D Ω K + δ)
    (hcap : ∀ a : ℝ, ∀ ha : 0 < a, ∀ F, ∀ h : Source D Ω c q a F,
      ∀ H, Window (h.physical ha) H →
        dirichlet D Ω (obstacle (h.physical ha)) ≤ 4*Real.pi*(E + coefficient D F/a)) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  let : SigmaCompactSpace M := sigma hg
  obtain ⟨J,hex,hΩ⟩ := hm.symmetry
  have he := of_half hg hΩ hex
  apply variational_bound hm
  intro E' hE a ha
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply iterate he hΩ hg.interior hm.zero hg.positive_rate hg.first_decay ha hn
  intro t ht F h
  obtain ⟨H,hH⟩ := h.window ht hg he (opposite_tail hΩ hex) hm.zero
  exact h.motion ht hg.interior hΩ.isOpen
    (happ _ hH.compact (h.obstacle_seam ht hΩ hm.zero))
    (hcap t ht F h H hH) hE (inv_pos.mpr (Nat.cast_pos.mpr hn))

end Diffuse

end JSPPenrose.BrayHalf

