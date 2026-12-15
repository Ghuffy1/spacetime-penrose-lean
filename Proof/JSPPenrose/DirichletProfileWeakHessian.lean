module

public import JSPPenrose.DirichletProfileC1Witness
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.NonlinearFluxH2
public import JSPPenrose.ArtificialDirichletWeakReflection

/-! The retained nonlinear equation gives the same Dirichlet representative an L2 weak Hessian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp.DirichletProfileC1Witness

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans ManifoldMixedGraph.ArtificialDirichlet

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ} {viscosity : ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound : ℝ}

theorem exists_weak_hessian
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound)
    (innerRadius : ℝ) (hinner : 0 < innerRadius) (hradii : innerRadius < radius / 8) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base innerRadius),
      (∀ row, HasWeakGradOn (ball base innerRadius) (partialD row witness.representative)
        (fun direction => hessian row direction)) ∧
      (∀ row, MemLp (partialD row witness.representative) 2
        (volume.restrict (ball base innerRadius))) ∧
      ∀ row direction, MemLp (hessian row direction : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius)) := by
  have hradius : 0 < radius := by linarith
  let domain := ball base radius
  let flux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity
  have hflux : Measurable (Function.uncurry flux) := witness.flux_continuous.measurable
  have hzero (point : SpatialPoint) : dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point 0 = 0 :=
    metricViscousProfileFlux_zero scale hscale _ _ _ viscosity point
  have hfluxLp (current : H1amb domain) :
      MemLp (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
        2 (volume.restrict domain) := by
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (vectorOfClasses (fun index => current index.succ) point)) (volume.restrict domain) := (hflux.comp (measurable_id.prodMk
      (Lp.stronglyMeasurable (vectorOfClasses (fun index => current index.succ))).measurable)).aestronglyMeasurable
    apply (Lp.memLp (vectorOfClasses (fun index => current index.succ))).of_le_mul
      (c := witness.vectorLip) hmeasurable
    exact Eventually.of_forall fun point => by
      simpa only [hzero, sub_zero] using!
        witness.flux_lipschitz point (vectorOfClasses (fun index => current index.succ) point) 0
  let fluxClasses := fun index => ((hfluxLp witness.extension).eval_piLp index).toLp
    (fun point => flux point (vectorOfClasses (fun index => witness.extension index.succ) point) index)
  have hfluxClasses (index : SpatialIndex) : (fluxClasses index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict domain]
        fun point => flux point (vectorOfClasses (fun index => witness.extension index.succ) point) index :=
    ((hfluxLp witness.extension).eval_piLp index).coeFn_toLp
  have htestEquation (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∑ index, ∫ point in domain, fluxClasses index point * partialD index test point) =
        ∫ point in domain, witness.forcing point * test point := by
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => fluxClasses index point * partialD index test point) domain volume :=
      (Lp.memLp (fluxClasses index)).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in domain, ∑ index : SpatialIndex, fluxClasses index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ => hterm index)).symm
      _ = ∫ point in domain, inner ℝ
          (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
            (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hfluxClasses] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := witness.weak_equation test htest
  have hcompletedEquation (test : H01 domain) :
      (∫ point in domain, inner ℝ
        (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb domain) index.succ) point)) =
          inner ℝ witness.forcing ((test : H1amb domain) 0) := by
    have h := flux_identity_on_H01_of_tests fluxClasses witness.forcing htestEquation test.property
    rw [← vectorOfClasses_inner, L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [vectorOfClasses_ae fluxClasses, ae_all_iff.mpr hfluxClasses]
      with point hvector hclasses
    rw [hvector]
    congr 1
    ext index
    exact (hclasses index).symm
  have hsecond : ∀ compact : Set SpatialPoint, IsCompact compact → compact ⊆ domain →
      ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
        HasWeakDerivOn compact direction
          (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet
            (witness.extension index.succ))) derivative := by
    intro compact hcompact hinside
    exact exists_second_weak_derivatives_of_nonlinear_flux base radius flux
      witness.monotonicity witness.vectorLip witness.spatialLip witness.monotonicity_pos
      witness.vectorLip_nonneg witness.spatialLip_nonneg
      (fun point _ => hzero point) (fun point _ => witness.flux_monotone point)
      (fun point _ => witness.flux_lipschitz point) (fun first _ second _ => witness.flux_spatial first second)
      (fun current => (hfluxLp current).aestronglyMeasurable) witness.extension
      witness.extension_mem witness.forcing hcompletedEquation hcompact hinside
  obtain ⟨hessian, hweak⟩ := exists_weak_hessian_on_inner_ball base radius innerRadius
    hinner (by linarith) witness.extension hsecond
  have hpartial (row : SpatialIndex) : (fun point => partialD row witness.representative point)
      =ᵐ[volume.restrict (ball base innerRadius)] (witness.extension row.succ : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le)
      (witness.representative_derivative row)
  refine ⟨hessian, ?_, ?_, fun row direction => Lp.memLp (hessian row direction)⟩
  · intro row
    exact (hweak row).congr_ae (hpartial row).symm (fun _ => Filter.EventuallyEq.rfl)
  · intro row
    have hsmall : ball base innerRadius ⊆ domain := ball_subset_ball (by linarith)
    have hmem : MemLp (witness.extension row.succ : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius)) :=
      MemLp.mono_measure (Measure.restrict_mono_set volume hsmall) (Lp.memLp (witness.extension row.succ))
    exact hmem.ae_eq (hpartial row).symm

end

end JSPPenrose.CoupledWarp.DirichletProfileC1Witness
