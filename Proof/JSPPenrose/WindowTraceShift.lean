import JSPPenrose.SmoothWindowReduction

/-! Absorb a variable prescribed expansion into a smooth isotropic tensor shift. -/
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
    [IsManifold (𝓡∂ 3) ∞ M] 
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField



open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable (data : SmoothInitialData M) (σ : HorizonSign)
    {u : M → ℝ} (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u)


set_option synthInstance.maxHeartbeats 180000 in
def shifted (data : SmoothInitialData M) (σ : HorizonSign) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) : SmoothInitialData M where
  metric := data.metric
  secondFundamentalForm p := (data.traceShift σ (u p)).secondFundamentalForm p
  tensor_symmetric p := (data.traceShift σ (u p)).tensor_symmetric p
  tensor_smooth := by
    have ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => σ.factor) := contMDiff_const
    have hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun p => -(u p / 2)) :=
      (hu.div_const _).neg
    exact (ha.smul_section data.tensor_smooth).add_section
      (hb.smul_section data.metric.contMDiff)
  compact_boundary := data.compact_boundary

theorem shifted_trace (hf : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    (shifted data σ hu).levelTensorTrace f p = σ.factor * data.levelTensorTrace f p - u p := by
  change (data.traceShift σ (u p)).intrinsicTrace
      (data.traceShift σ (u p)).secondFundamentalForm p -
    (data.traceShift σ (u p)).secondFundamentalForm p
      (data.unitGradient f p) (data.unitGradient f p) = _
  rw [data.traceShift_trace,data.traceShift_apply,data.unitGradient_unit hf,levelTensorTrace]
  ring

theorem shifted_lev (hf : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    lev (shifted data σ hu) .future f p = lev data σ f p - u p := by
  rw [lev,shifted_trace data σ hu hf,lev]
  change data.levelMeanCurvature f p + 1 * _ = _
  ring

theorem shifted_boundary [T2Space M] (z : BoundaryPoint M) :
    (shifted data σ hu).boundaryUnitNormal.nullExpansion .future z =
      data.boundaryUnitNormal.nullExpansion σ z - u z := by
  obtain ⟨f,hf⟩ := boundary_height data
  have h : BoundaryHeight (shifted data σ hu) f := ⟨hf.smooth,hf.nonneg,hf.vanish,hf.speed⟩
  rw [h.expansion,hf.expansion]
  exact shifted_lev data σ hu (hf.regular z)

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
