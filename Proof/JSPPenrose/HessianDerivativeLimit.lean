module

public import JSPPenrose.CoordinateDerivativeLimit

/-!
At an interior chart point, convergence of the first two coordinate
derivatives gives convergence of the actual intrinsic Hessian. Finite
dimensionality turns convergence on a basis into operator-norm convergence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Module
open scoped BigOperators Topology ContDiff Manifold

theorem tendsto_clm_of_tendsto_apply
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {sequence : ℕ → V →L[ℝ] W} {limit : V →L[ℝ] W}
    (happly : ∀ vector, Tendsto (fun index => sequence index vector) atTop (𝓝 (limit vector))) :
    Tendsto sequence atTop (𝓝 limit) := by
  let dimension := Module.finrank ℝ V
  let equivalence : V ≃L[ℝ] (Fin dimension → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let coordinates : (V →L[ℝ] W) ≃L[ℝ] (Fin dimension → W) :=
    (equivalence.arrowCongr (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing _)
  have hcoordinates : Tendsto (fun index => coordinates (sequence index)) atTop
      (𝓝 (coordinates limit)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact happly (equivalence.symm (Pi.single i 1))
  have h := coordinates.symm.continuous.continuousAt.tendsto.comp hcoordinates
  simpa only [Function.comp_def, coordinates.symm_apply_apply] using h

theorem tendsto_bilinear_of_tendsto_basis
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (basis : Basis ι ℝ V)
    {sequence : ℕ → V →L[ℝ] V →L[ℝ] ℝ} {limit : V →L[ℝ] V →L[ℝ] ℝ}
    (hbasis : ∀ i j, Tendsto (fun index => sequence index (basis i) (basis j)) atTop
      (𝓝 (limit (basis i) (basis j)))) :
    Tendsto sequence atTop (𝓝 limit) := by
  apply tendsto_clm_of_tendsto_apply
  intro first
  apply tendsto_clm_of_tendsto_apply
  intro second
  have hexpand (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
      tensor first second = ∑ i, ∑ j, basis.repr first i * basis.repr second j * tensor (basis i) (basis j) := by
    conv_lhs => rw [← basis.sum_repr first, ← basis.sum_repr second]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (hbasis i j).const_mul _

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hessian_tendsto_of_coordinate_tendsto (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (hsequence : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index))
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hfirst : Tendsto (fun index => fderiv ℝ (sequence index ∘ coordinateChart.chart.symm) point)
      atTop (𝓝 (fderiv ℝ (limit ∘ coordinateChart.chart.symm) point)))
    (hsecond : Tendsto (fun index =>
        fderiv ℝ (fderiv ℝ (sequence index ∘ coordinateChart.chart.symm)) point) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (limit ∘ coordinateChart.chart.symm)) point))) :
    Tendsto (fun index => data.hessianTensor (sequence index) (coordinateChart.chart.symm point)) atTop
      (𝓝 (data.hessianTensor limit (coordinateChart.chart.symm point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply tendsto_bilinear_of_tendsto_basis (coordinateChart.coordinateBasis hpoint)
  intro i j
  simp only [← coordinateChart.coordinateVector_eq_basis,
    coordinateChart.hessianTensor_eq_coordinates_two data _ (hsequence _) i j hpoint,
    coordinateChart.hessianTensor_eq_coordinates_two data _ hlimit i j hpoint]
  have hpartial (a : SpatialIndex) :
      Tendsto (fun index => partialDerivative a (sequence index ∘ coordinateChart.chart.symm) point) atTop
        (𝓝 (partialDerivative a (limit ∘ coordinateChart.chart.symm) point)) := by
    have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection a)) :=
      continuous_id.clm_apply continuous_const
    exact hcontinuous.continuousAt.tendsto.comp hfirst
  have hsecondPartial : Tendsto
      (fun index => partialDerivative i (partialDerivative j (sequence index ∘ coordinateChart.chart.symm)) point)
      atTop (𝓝 (partialDerivative i (partialDerivative j (limit ∘ coordinateChart.chart.symm)) point)) := by
    have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ =>
        derivative (spatialDirection i) (spatialDirection j)) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    have hsequenceEq : (fun index =>
        partialDerivative i (partialDerivative j (sequence index ∘ coordinateChart.chart.symm)) point) =
        (fun index => fderiv ℝ (fderiv ℝ (sequence index ∘ coordinateChart.chart.symm)) point
          (spatialDirection i) (spatialDirection j)) := by
      funext index
      exact Elliptic.secondPartial_eq_fderiv_fderiv
        (coordinateChart.scalar_contDiffAt_two _ (hsequence index) hpoint) i j
    rw [hsequenceEq, Elliptic.secondPartial_eq_fderiv_fderiv
      (coordinateChart.scalar_contDiffAt_two _ hlimit hpoint) i j]
    exact hcontinuous.continuousAt.tendsto.comp hsecond
  apply hsecondPartial.sub
  apply tendsto_finsetSum
  intro a _
  exact (hpartial a).const_mul _

end SmoothCoordinateChart

end

end JSPPenrose
