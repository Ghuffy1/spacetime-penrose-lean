import JSPPenrose.SpatialAffineRegular

/-! Ambient coordinate variations and the coefficients of an affine perturbation. -/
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


open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}


abbrev Index := Option SpatialIndex

def coeff (v : Affine) : Index → ℝ
  | none => v.1
  | some i => v.2 (spatialDirection i)

theorem coeff_continuous : Continuous coeff := by
  apply continuous_pi
  rintro (_|i) <;> simp only [coeff] <;> fun_prop

@[simp] theorem coeff_zero : coeff 0 = 0 := by
  funext i
  cases i <;> rfl

def frame (c : SmoothCoordinateChart M) : Index → M → ℝ
  | none => fun _ => 1
  | some i => fun z => c.chart z i

theorem frame_smooth (c : SmoothCoordinateChart M) (i : Index) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (frame c i) c.chart.source := by
  cases i with
  | none => exact contMDiffOn_const
  | some i => exact (EuclideanSpace.proj (𝕜:=ℝ) i).contMDiff.comp_contMDiffOn c.chart_smooth

theorem coeff_frame (c : SmoothCoordinateChart M) (v : Affine) (p : M) :
    ∑ i, coeff v i * frame c i p = v.1 + v.2 (c.chart p) := by
  rw [Fintype.sum_option]
  conv_rhs => rw [decompose_direction (c.chart p)]
  simp only [frame,coeff,mul_one,map_sum,map_smul,smul_eq_mul]
  exact congrArg (v.1+·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
