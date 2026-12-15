module
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.NonlinearEvansEnergy
public import JSPPenrose.ScalarInteriorH2
public import JSPPenrose.EllipticCoordinateOperator

/-! The actual matrix coordinate equation equals its vector flux equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set EllipticPdes
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped BigOperators RealInnerProductSpace Topology

theorem test_gradient_memLp_two {domain : Set SpatialPoint}
    {test : SpatialPoint → ℝ} (htest : IsTestFn domain test) :
    MemLp (gradient test) 2 (volume.restrict domain) := by
  let C (i : SpatialIndex) := htest.testGraph i.succ
  apply (Lp.memLp (vectorOfClasses C)).ae_eq
  have agrees (i : SpatialIndex) : C i =ᵐ[volume.restrict domain] partialD i test := by
    dsimp only [C]
    rw [IsTestFn.testGraph_succ]
    exact htest.coeFn_partialCls i
  filter_upwards [vectorOfClasses_ae C,ae_all_iff.mpr agrees] with x hx h
  ext i
  rw [hx,gradient_coordinate_apply,← partialD_eq_partialDerivative]
  exact h i

theorem matrix_gradient_pairing_integral
    (domain : Set SpatialPoint) (graph : H1amb domain)
    (coefficient : TensorField)
    (hsymmetric : ∀ᵐ point ∂volume.restrict domain,
      ∀ row column, coefficient point row column = coefficient point column row)
    (hmatrix : AEStronglyMeasurable (fun point => Elliptic.matrixCLM (coefficient point))
      (volume.restrict domain))
    (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume.restrict domain, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      ∫ point in domain, coefficient point row column * graph row.succ point * partialD column test point) =
    ∫ point in domain, inner ℝ
      (Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point))
      (gradient test point) := by
  have hentry (row column : SpatialIndex) :
      MemLp (fun point => coefficient point row column * graph row.succ point) 2
        (volume.restrict domain) := by
    have hcoefficient : AEStronglyMeasurable (fun point => coefficient point row column)
        (volume.restrict domain) := by
      have hcontinuous : Continuous (fun linear : SpatialPoint →L[ℝ] SpatialPoint =>
          (linear (EuclideanSpace.single column 1)) row) := by fun_prop
      convert hcontinuous.comp_aestronglyMeasurable hmatrix using 1
      funext point
      simp [Elliptic.matrixCLM_apply, EuclideanSpace.single]
    apply (Lp.memLp (graph row.succ)).of_le_mul (c := bound)
      (hcoefficient.mul (Lp.aestronglyMeasurable (graph row.succ)))
    filter_upwards [hbound] with point hp
    have hcoordinate : |coefficient point row column| ≤ bound := by
      have hentryBound := PiLp.norm_apply_le
        (Elliptic.matrixCLM (coefficient point) (EuclideanSpace.single column 1)) row
      have hoperator := (Elliptic.matrixCLM (coefficient point)).le_opNorm
        (EuclideanSpace.single column 1)
      have hequal : (Elliptic.matrixCLM (coefficient point) (EuclideanSpace.single column 1)) row =
          coefficient point row column := by simp [Elliptic.matrixCLM_apply]
      have hoperator' :
          ‖Elliptic.matrixCLM (coefficient point) (EuclideanSpace.single column 1)‖ ≤ bound := by
        apply (le_trans ?_ hp)
        simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using hoperator
      simpa only [hequal, Real.norm_eq_abs] using hentryBound.trans hoperator'
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hcoordinate (abs_nonneg (graph row.succ point))
  have hintegrable (row column : SpatialIndex) : Integrable
      (fun point => coefficient point row column * graph row.succ point * partialD column test point)
        (volume.restrict domain) :=
    (hentry row column).integrable_mul (htest.memLp_partialD column)
  simp_rw [← integral_finsetSum Finset.univ (fun column _ => hintegrable _ column)]
  rw [← integral_finsetSum Finset.univ (fun row _ =>
    integrable_finsetSum Finset.univ (fun column _ => hintegrable row column))]
  apply integral_congr_ae
  filter_upwards [hsymmetric, vectorOfClasses_ae (fun row => graph row.succ)] with point hs hv
  simp only [PiLp.inner_apply, Real.inner_apply,
    Elliptic.matrixCLM_apply, Finset.sum_mul, hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  rw [hs column row, gradient_coordinate_apply, partialD_eq_partialDerivative] <;> ring

theorem exists_matrix_gradient_flux
    (domain : Set SpatialPoint) (graph : H1amb domain)
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (hmatrix : AEStronglyMeasurable (fun point => Elliptic.matrixCLM (coefficient point))
      (volume.restrict domain))
    (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume.restrict domain, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hdrift : MemLp drift 2 (volume.restrict domain)) :
    ∃ flux : Lp SpatialPoint 2 (volume.restrict domain),
      flux =ᵐ[volume.restrict domain] (fun point =>
        Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point) +
          drift point) := by
  let derivative := vectorOfClasses (fun row => graph row.succ)
  have hprincipal : MemLp (fun point => Elliptic.matrixCLM (coefficient point) (derivative point)) 2
      (volume.restrict domain) := by
    apply (Lp.memLp derivative).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hmatrix.prodMk (Lp.aestronglyMeasurable derivative)))
    filter_upwards [hbound] with point hp
    exact ((Elliptic.matrixCLM (coefficient point)).le_opNorm (derivative point)).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hflux := hprincipal.add hdrift
  exact ⟨hflux.toLp _, hflux.coeFn_toLp⟩

theorem matrix_coordinate_equation_has_vector_flux
    (domain : Set SpatialPoint) (graph : H1amb domain)
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (hmatrix : AEStronglyMeasurable (fun point => Elliptic.matrixCLM (coefficient point))
      (volume.restrict domain))
    (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume.restrict domain, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hsymmetric : ∀ᵐ point ∂volume.restrict domain,
      ∀ row column, coefficient point row column = coefficient point column row)
    (hdrift : MemLp drift 2 (volume.restrict domain))
    (source : SpatialPoint → ℝ)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn domain test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in domain, coefficient point row column * graph row.succ point * partialD column test point) +
        (∫ point in domain, inner ℝ (drift point) (gradient test point)) =
          -(∫ point in domain, source point * test point)) :
    ∃ flux : Lp SpatialPoint 2 (volume.restrict domain),
      (flux =ᵐ[volume.restrict domain] (fun point =>
        Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point) +
          drift point)) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn domain test →
        (∫ point in domain, inner ℝ (flux point) (gradient test point)) =
          -(∫ point in domain, source point * test point) := by
  obtain ⟨flux, hflux⟩ := exists_matrix_gradient_flux domain graph coefficient drift hmatrix bound hbound hdrift
  refine ⟨flux, hflux, ?_⟩
  intro test htest
  let driftClass := hdrift.toLp drift
  let testClass := (test_gradient_memLp_two htest).toLp (gradient test)
  have htestClass : testClass =ᵐ[volume.restrict domain] gradient test :=
    (test_gradient_memLp_two htest).coeFn_toLp
  have hprincipal : (fun point => (flux - driftClass) point) =ᵐ[volume.restrict domain]
      (fun point => Elliptic.matrixCLM (coefficient point)
        (vectorOfClasses (fun row => graph row.succ) point)) := by
    filter_upwards [Lp.coeFn_sub flux driftClass, hflux, hdrift.coeFn_toLp] with point hs hf hd
    rw [hs, Pi.sub_apply, hf, hd]
    abel
  have hprincipalIntegrable : Integrable (fun point => inner ℝ
      (Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point))
        (gradient test point)) (volume.restrict domain) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (flux - driftClass) testClass).congr
    filter_upwards [hprincipal, htestClass] with point hp ht
    rw [hp, ht]
  have hdriftIntegrable : Integrable (fun point => inner ℝ (drift point) (gradient test point))
      (volume.restrict domain) := by
    apply (L2.integrable_inner (𝕜 := ℝ) driftClass testClass).congr
    filter_upwards [hdrift.coeFn_toLp, htestClass] with point hd ht
    rw [hd, ht]
  calc
    _ = ∫ point in domain, inner ℝ
        (Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point) +
          drift point) (gradient test point) := integral_congr_ae (hflux.mono fun point hp => by rw [hp])
    _ = (∫ point in domain, inner ℝ
        (Elliptic.matrixCLM (coefficient point) (vectorOfClasses (fun row => graph row.succ) point))
          (gradient test point)) + (∫ point in domain, inner ℝ (drift point) (gradient test point)) := by
      simp only [inner_add_left]
      exact integral_add hprincipalIntegrable hdriftIntegrable
    _ = _ := by
      rw [← matrix_gradient_pairing_integral domain graph coefficient hsymmetric hmatrix bound hbound test htest]
      exact hequation test htest

end

end JSPPenrose.NonlinearEvans
