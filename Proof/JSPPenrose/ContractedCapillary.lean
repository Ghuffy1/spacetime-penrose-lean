import JSPPenrose.JointPrincipal

/-! Recover the contracted Euclidean Hessian from the algebraic height relation and the classical capillary equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CoupledWarp
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open CompactFlatHessian

def capillaryPrincipal (n : ℝ) (hn : 0 < n) (g : TensorField)
    (Z u : SpatialPoint → ℝ) : TensorField := fun x =>
  rawCoordinatePrincipal n hn (g x)⁻¹ (Z x) (gradient u x)

def capillaryWeight (n : ℝ) (hn : 0 < n) (g : TensorField)
    (Z u : SpatialPoint → ℝ) (x : SpatialPoint) :=
  rawCoordinateFluxWeight n hn (g x)⁻¹ (Z x) (gradient u x)

def capillaryLower (g K a : TensorField) (u : SpatialPoint → ℝ) (w τ : ℝ)
    (x : SpatialPoint) : ℝ :=
  ((∑ i, ∑ j, a x i j * (K x i j - w *
    ∑ k, coordinateChristoffel g x k i j * gradient u x k)) - τ * u x) / w

theorem capillary_contraction (n : ℝ) (hn : 0 < n) (g K : TensorField)
    (Z u h : SpatialPoint → ℝ) (x : SpatialPoint) (τ : ℝ)
    (hg : (g x).PosDef) (hu : ContDiffAt ℝ 2 u x)
    (hh : heightResidual (profileLapse n) (WarpedGraph.gradientPairing g u u x) (h x) = Z x)
    (he : (∑ i : SpatialIndex, ∑ j : SpatialIndex, coordinateCoupledPrincipal g
      (profileLapse n) h u x i j * (K x i j + coordinateFluxWeight g
        (profileLapse n) h u x * coordinateHessian g u x i j)) = τ * u x) :
    weakPrincipalValue (capillaryPrincipal n hn g Z u) (classicalSecond u) x =
      capillaryLower g K (capillaryPrincipal n hn g Z u) u (capillaryWeight n hn g Z u x) τ x := by
  have height := frame_coordinate_height g h Z u hg n hn hh
  rw [frame_raw_height _ hg.inv] at height
  have pair : inner ℝ (gradient u x) (Elliptic.matrixCLM (g x)⁻¹ (gradient u x)) =
      WarpedGraph.gradientPairing g u u x := by
    rw [← positiveMatrixFrame_norm_sq _ hg.inv.posSemidef]
    exact frame_coordinate_norm_sq g u hg
  have weight : capillaryWeight n hn g Z u x = coordinateFluxWeight g (profileLapse n) h u x := by
    unfold capillaryWeight rawCoordinateFluxWeight coordinateFluxWeight
    rw [height,pair]
  have raised : (Elliptic.matrixCLM (g x)⁻¹ (gradient u x)).ofLp = coordinateGradient g u x := by
    funext i
    simp only [Elliptic.matrixCLM_apply, gradient_coordinate_apply, coordinateGradient]
  have matrix : capillaryPrincipal n hn g Z u x =
      coordinateCoupledPrincipal g (profileLapse n) h u x := by
    unfold capillaryPrincipal rawCoordinatePrincipal coordinateCoupledPrincipal
    dsimp only
    rw [height,pair,raised]
    have hw : rawCoordinateFluxWeight n hn (g x)⁻¹ (Z x) (gradient u x) =
        coordinateFluxWeight g (profileLapse n) h u x := weight
    rw [hw]
  have pos : 0 < capillaryWeight n hn g Z u x :=
    rawCoordinateFluxWeight_pos n hn _ hg.inv _ _
  unfold capillaryLower
  rw [eq_div_iff pos.ne',← he,weakPrincipalValue,matrixContraction,matrix,weight,
    neg_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [classicalSecond,partialD_commute_at hu j i,coordinateHessian]
  simp only [gradient_coordinate_apply,partialD_eq_partialDerivative]
  ring

end JSPPenrose.CoupledWarp
