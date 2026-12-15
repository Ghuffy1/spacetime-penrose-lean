import JSPPenrose.SmoothWindowCut

/-! A smooth shift of the expansion level makes a prescribed regular wall a strict barrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable [SigmaCompactSpace M] {c : SmoothCoordinateChart M} {g : M → ℝ}


omit [T2Space M] [SigmaCompactSpace M] in
theorem Cut.bounded (h : Cut f) (data : SmoothInitialData M) (σ : HorizonSign) (k : ℝ) :
    ∃ C > (0:ℝ), ∀ p, f p = 0 → k - C < lev data σ f p ∧ lev data σ f p < k + C := by
  have hc : ContinuousOn (fun p => |lev data σ f p - k|) {p | f p = 0} :=
    fun p hp => ContinuousAt.continuousWithinAt
      (((show ContinuousAt (lev data σ f) p from
        (data.levelExpansion_smoothAt f h.smooth σ (h.regular p hp)).continuousAt).sub
          continuousAt_const).abs)
  have hcomp : IsCompact {p | f p = 0} :=
    h.compact.of_isClosed_subset (isClosed_eq h.smooth.continuous continuous_const)
      (fun p hp => (show f p = 0 from hp).le)
  obtain ⟨d,hd⟩ := hcomp.bddAbove_image hc
  refine ⟨|d|+1,by positivity,?_⟩
  intro p hp
  have ha : |lev data σ f p - k| ≤ d := hd (mem_image_of_mem _ hp)
  rw [abs_le] at ha
  constructor <;> linarith [le_abs_self d]

theorem wall_forcing (h : Cut f) (data : SmoothInitialData M) (σ : HorizonSign)
    (k : ℝ) (ho : IsOpen V) (hi : {p | f p = 0} ⊆ V) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u ∧ (∀ p, 0 ≤ u p) ∧
      (∀ p ∉ V, u p = 0) ∧ ∀ p, f p = 0 → k - u p < lev data σ f p ∧ lev data σ f p < k + u p := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨C,hC,hb⟩ := h.bounded data σ k
  obtain ⟨ρ,hρ,hz,hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_eq h.smooth.continuous continuous_const) (show {p | f p = 0} ⊆ interior V by rwa [ho.interior_eq])
    (n := (⊤ : ℕ∞))
  refine ⟨fun p => C*ρ p,contMDiff_const.mul ρ.property,fun p => mul_nonneg hC.le (hr p).1,
    fun p hp => by simp only [hz p hp,mul_zero],?_⟩
  intro p hp
  simpa only [hρ.self_of_nhdsSet p hp,mul_one] using hb p hp

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
