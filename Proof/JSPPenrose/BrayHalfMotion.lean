import JSPPenrose.BrayHalfObstacleSet
import JSPPenrose.BrayHalfMinFlow

/-! One conformal update, with no regularity or connectedness assumption on the maximal
obstacle. The energy estimates use only near-minimality of the chosen cut. -/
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

local instance BrayHalfMotionMeas : MeasurableSpace M := borel M
local instance BrayHalfMotionBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {a A δ d E E' : ℝ} {g : M → ℝ} {S : ClosedSurface M} {J : SheetReflection D}

structure Motion (h : Source D Ω c q a F) (ha : 0 < a) (E δ : ℝ) (f : M → ℝ) : Prop where
  cut : Cut D Ω c q f
  trial : Trial D Ω (obstacle (h.physical ha)) f
  near : energy D f ≤ dirichlet D Ω (obstacle (h.physical ha)) + δ
  comparison : capacity a (coefficient D F) (coefficient D f) ≤ mass E a (coefficient D F)

theorem Source.motion [SigmaCompactSpace M] (h : Source D Ω c q a F) (ha : 0 < a)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (ho : IsOpen Ω)
    (happ : ∀ ε > (0:ℝ), ∃ f, Cut D Ω c q f ∧ Disjoint (tsupport f) (obstacle (h.physical ha)) ∧
      charge D f ≤ dirichlet D Ω (obstacle (h.physical ha)) + ε)
    (hmass : dirichlet D Ω (obstacle (h.physical ha)) ≤
      4*Real.pi*(E + coefficient D F/a))
    (hE : E < E') (hδ : 0 < δ) :
    ∃ f, Motion h ha E' δ f := by
  have hp : 0 < 4*Real.pi := by positivity
  let ε := min δ (4*Real.pi*(E'-E))
  have he : 0 < ε := lt_min hδ (mul_pos hp (sub_pos.mpr hE))
  obtain ⟨f,hf,hs,hc⟩ := happ ε he
  obtain ⟨hi',hle⟩ := total_energy hi ho hf.toEndCutoff hf.subharmonic
  refine ⟨f,hf,⟨hf.toEndCutoff,hi',hs⟩,(hle.trans hc).trans (add_le_add_right
    (show ε ≤ δ from min_le_left _ _) _),?_⟩
  have h₁ : coefficient D f ≤ E' + coefficient D F/a := by
    rw [coefficient,div_le_iff₀ hp]
    linarith only [hc,hmass,show ε ≤ 4*Real.pi*(E'-E) from min_le_right _ _]
  unfold capacity mass
  have hh := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)
  have hd : a^2 * (coefficient D F/a) = a * coefficient D F := by field_simp
  rw [mul_add,hd] at hh
  linarith only [hh]

theorem Motion.away [SigmaCompactSpace M] {h : Source D Ω c q a F} {ha : 0 < a}
    (m : Motion h ha E δ f)
    (he : EndOfHalf Ω c) (hΩ : SmoothHalf J Ω S c)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hz : ∀ p, D.secondFundamentalForm p = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    Away D Ω (factor F) f := by
  have hne := transition_exists (Ω:=Ω) (by rw [hΩ.boundary]; exact S.isCompact)
  have hc := h.compact ha he hΩ.isOpen hne hi hz hq hg
  have hs := obstacle_contains hc (h.expansion ha hi hΩ hz 0)
  exact h.away ha hi fun _ hx =>
    ⟨m.cut.inside hx,fun ht => Set.disjoint_left.mp m.trial.off hx (hs ht)⟩

theorem Motion.grows {h : Source D Ω c q a F} {ha : 0 < a}
    (m : Motion h ha E δ f) (h' : Source D Ω c q A g) (hA : 0 < A)
    (hz : ∀ p, D.secondFundamentalForm p = 0)
    (he : A = a-d) (hf : g = advance F d f) :
    obstacle (h.physical ha) ⊆ obstacle (h'.physical hA) := by
  subst A g
  rintro x ⟨K,hK,hE,hx⟩
  exact ⟨K,hK,h.transport ha h' hA hz hE
    (m.trial.off.mono_right (obstacle_contains hK hE)),hx⟩

theorem Motion.increment {h : Source D Ω c q a F} {ha : 0 < a}
    {h' : Source D Ω c q A g} {hA : 0 < A}
    (m : Motion h ha E δ f) (m' : Motion h' hA E δ w)
    (hz : ∀ p, D.secondFundamentalForm p = 0)
    (he : A = a-d) (hf : g = advance F d f) :
    energy D (fun x => f x - w x) ≤ 2 * (energy D w - energy D f) + 4*δ :=
  variational_increment m.trial m'.trial (m.grows h' hA hz he hf) m.near

end Diffuse

end JSPPenrose.BrayHalf

