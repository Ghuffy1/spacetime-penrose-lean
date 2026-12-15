module

public import JSPPenrose.BoundaryCoordinateMetric

/-!
The connection drift has a continuous extension to a boundary chart
when its metric derivatives are taken within that chart. On the open
interior this extension gives the usual coordinate elliptic operator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def partialDerivativeWithin (region : Set SpatialPoint) (index : SpatialIndex)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  fderivWithin ℝ function region point (spatialDirection index)

def coordinateChristoffelWithin (metric : TensorField) (region : Set SpatialPoint)
    (point : SpatialPoint) (a i j : SpatialIndex) : ℝ :=
  (∑ l, (metric point)⁻¹ a l *
    (partialDerivativeWithin region i (fun other => metric other l j) point +
      partialDerivativeWithin region j (fun other => metric other i l) point -
      partialDerivativeWithin region l (fun other => metric other i j) point)) / 2

def coordinateLaplacianDriftWithin (metric : TensorField) (region : Set SpatialPoint)
    (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun a => ∑ i, ∑ j,
    (metric point)⁻¹ i j * coordinateChristoffelWithin metric region point a i j)

theorem partialDerivativeWithin_eq {region : Set SpatialPoint} {point : SpatialPoint}
    (hregion : region ∈ 𝓝 point) (index : SpatialIndex) (function : SpatialPoint → ℝ) :
    partialDerivativeWithin region index function point = partialDerivative index function point := by
  rw [partialDerivativeWithin, fderivWithin_of_mem_nhds hregion]
  rfl

theorem coordinateChristoffelWithin_eq {region : Set SpatialPoint} {point : SpatialPoint}
    (hregion : region ∈ 𝓝 point) (metric : TensorField) (a i j : SpatialIndex) :
    coordinateChristoffelWithin metric region point a i j = coordinateChristoffel metric point a i j := by
  simp only [coordinateChristoffelWithin, coordinateChristoffel, partialDerivativeWithin_eq hregion]

theorem coordinateLaplacianDriftWithin_eq {region : Set SpatialPoint} {point : SpatialPoint}
    (hregion : region ∈ 𝓝 point) (metric : TensorField) :
    coordinateLaplacianDriftWithin metric region point = coordinateLaplacianDrift metric point := by
  simp only [coordinateLaplacianDriftWithin, coordinateLaplacianDrift,
    coordinateChristoffelWithin_eq hregion]

theorem partialDerivative_congr {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (index : SpatialIndex) :
    partialDerivative index first point = partialDerivative index second point :=
  congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    (hequal.fderiv_eq (𝕜 := ℝ))

theorem coordinateChristoffel_congr {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (a i j : SpatialIndex) :
    coordinateChristoffel first point a i j = coordinateChristoffel second point a i j := by
  have hpoint : first point = second point := hequal.eq_of_nhds
  have hpartial (index row column : SpatialIndex) :
      partialDerivative index (fun other => first other row column) point =
        partialDerivative index (fun other => second other row column) point := by
    apply partialDerivative_congr _ index
    filter_upwards [hequal] with other hother
    exact congrArg (fun matrix => matrix row column) hother
  simp only [coordinateChristoffel, hpoint, hpartial]

theorem coordinateLaplacianDrift_congr {first second : TensorField} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    coordinateLaplacianDrift first point = coordinateLaplacianDrift second point := by
  simp only [coordinateLaplacianDrift, hequal.eq_of_nhds, coordinateChristoffel_congr hequal]

theorem partialDerivativeWithin_continuousOn {region : Set SpatialPoint}
    {function : SpatialPoint → ℝ} (hsmooth : ContDiffOn ℝ ∞ function region)
    (hunique : UniqueDiffOn ℝ region) (index : SpatialIndex) :
    ContinuousOn (partialDerivativeWithin region index function) region :=
  (hsmooth.continuousOn_fderivWithin hunique (by simp)).clm_apply continuousOn_const

theorem tensorInverse_continuousOn {region : Set SpatialPoint} {metric : TensorField}
    (hcontinuous : ContinuousOn metric region) (hdet : ∀ point ∈ region, (metric point).det ≠ 0) :
    ContinuousOn (fun point => (metric point)⁻¹) region := by
  intro point hpoint
  apply (continuousAt_matrix_inv (metric point) ?_).comp_continuousWithinAt
    (hcontinuous point hpoint)
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet point hpoint)

theorem coordinateChristoffelWithin_continuousOn {region : Set SpatialPoint}
    {metric : TensorField} (hsmooth : ContDiffOn ℝ ∞ metric region)
    (hunique : UniqueDiffOn ℝ region) (hdet : ∀ point ∈ region, (metric point).det ≠ 0)
    (a i j : SpatialIndex) :
    ContinuousOn (fun point => coordinateChristoffelWithin metric region point a i j) region := by
  have hinverse := tensorInverse_continuousOn hsmooth.continuousOn hdet
  have hentry (row column : SpatialIndex) :=
    (continuousOn_pi.mp (continuousOn_pi.mp hinverse row) column)
  have hpartial (index row column : SpatialIndex) := partialDerivativeWithin_continuousOn
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hsmooth row)) column) hunique index
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro l _
  exact (hentry a l).mul (((hpartial i l j).add (hpartial j i l)).sub (hpartial l i j))

theorem coordinateLaplacianDriftWithin_continuousOn {region : Set SpatialPoint}
    {metric : TensorField} (hsmooth : ContDiffOn ℝ ∞ metric region)
    (hunique : UniqueDiffOn ℝ region) (hdet : ∀ point ∈ region, (metric point).det ≠ 0) :
    ContinuousOn (coordinateLaplacianDriftWithin metric region) region := by
  have hinverse := tensorInverse_continuousOn hsmooth.continuousOn hdet
  have hcomponents : ContinuousOn (fun point a => ∑ i, ∑ j,
      (metric point)⁻¹ i j * coordinateChristoffelWithin metric region point a i j) region := by
    apply continuousOn_pi.mpr
    intro a
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (continuousOn_pi.mp (continuousOn_pi.mp hinverse i) j).mul
      (coordinateChristoffelWithin_continuousOn hsmooth hunique hdet a i j)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)).symm.continuous.comp_continuousOn
    hcomponents

end

end JSPPenrose
