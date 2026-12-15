module

public import JSPPenrose.UniformDirichletProfileStructure
public import JSPPenrose.UniformC1GradientHolder
public import JSPPenrose.ZeroDirichletProfileC1Witness
public import JSPPenrose.LocalW12Restriction

/-! The actual retained Dirichlet representatives share one derivative Holder modulus. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set Matrix NeumannReflection NonlinearEvans
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem exists_uniform_dirichlet_witness_holder
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound slopeBound ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip sourceBound : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hprescribedLip : 0 ≤ prescribedLip) (hsourceBound : 0 ≤ sourceBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ),
      (∀ point, 0 ≤ point normal → (matrix point).PosDef) →
      (∀ point, 0 ≤ point normal → ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) →
      (∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ matrixBound) →
      (∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) →
      (∀ row column, ¬(row = normal ↔ column = normal) →
        ∀ point, point normal = 0 → matrix point row column = 0) →
      (∀ point, 0 ≤ point normal → densityLower ≤ density point) →
      (∀ point, 0 ≤ point normal → |density point| ≤ densityUpper) →
      (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |density first - density second| ≤ densityLip * ‖first - second‖) →
      (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) →
      (∀ point, 0 ≤ point normal → |prescribed point| ≤ valueBound) →
      ∀ (outerRadius : ℝ) (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
        (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
          matrix density prescribed graph sourceBound slopeBound),
        ∀ direction, ∀ first ∈ ball base (radius / 32), ∀ second ∈ ball base (radius / 32),
          |partialD direction witness.representative second - partialD direction witness.representative first| ≤
            constant * dist second first ^ exponent := by
  obtain ⟨monotonicity, hmonotonicity, vectorLip, hvectorLip, spatialLip, hspatialLip, hstructure⟩ :=
    exists_uniform_dirichlet_profile_tail_bounds normal scale hscale valueBound (slopeBound + 1)
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip
      hvalueBound (by linarith) hellipticity hdensityLower hdensityUpper hmatrixBound
      hmatrixLip hdensityLip hprescribedLip
  obtain ⟨exponent, hexponent, constant, hconstant, huniform⟩ :=
    exists_uniform_C1_gradient_holder base (radius / 8) monotonicity (max vectorLip monotonicity)
      spatialLip sourceBound slopeBound (by positivity) hmonotonicity
      (hvectorLip.trans (le_max_left _ _)) (le_max_right _ _) hspatialLip hsourceBound hslopeBound
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro matrix density prescribed hpositive hcoercive hentries hmatrix hmixed hdensityLowerAt
    hdensityUpperAt hdensity hprescribed hprescribedBound outerRadius graph witness
  obtain ⟨hcontinuous, hzero, hmonotone, hlipschitz, hspatial⟩ :=
    hstructure matrix density prescribed hpositive hcoercive hentries hmatrix hmixed
      hdensityLowerAt hdensityUpperAt hdensity hprescribed hprescribedBound
  let outer := ball base radius
  let region := ball base (radius / 8)
  let flux := witness.toZeroDirichletProfileWeakData.ellipticFlux
  have hsubset : region ⊆ outer := ball_subset_ball (by linarith)
  let restricted := localGraphRestriction isOpen_ball.measurableSet region witness.extension
  have hrestricted := localGraphRestriction_mem_W12 isOpen_ball.measurableSet
    isOpen_ball.measurableSet hsubset witness.extension witness.extension_mem
  have hcomponents := localGraphRestriction_ae isOpen_ball.measurableSet
    isOpen_ball.measurableSet hsubset witness.extension
  have hvector : (fun point => vectorOfClasses (fun index => restricted index.succ) point)
      =ᵐ[volume.restrict region]
        (fun point => vectorOfClasses (fun index => witness.extension index.succ) point) := by
    filter_upwards [vectorOfClasses_ae (fun index => restricted index.succ),
      ae_restrict_of_ae_restrict_of_subset hsubset
        (vectorOfClasses_ae (fun index => witness.extension index.succ)),
      ae_all_iff.mpr (fun index : SpatialIndex => hcomponents index.succ)]
      with point hlocal houter hentriesAt
    rw [hlocal, houter]
    ext index
    exact hentriesAt index
  have hfluxMeasurable : Measurable (Function.uncurry flux) := hcontinuous.measurable
  have hfluxLp : MemLp
      (fun point => flux point (vectorOfClasses (fun index => restricted index.succ) point))
      2 (volume.restrict region) := by
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (vectorOfClasses (fun index => restricted index.succ) point)) (volume.restrict region) := (hfluxMeasurable.comp (measurable_id.prodMk
      (Lp.stronglyMeasurable (vectorOfClasses (fun index => restricted index.succ))).measurable)).aestronglyMeasurable
    apply (Lp.memLp (vectorOfClasses (fun index => restricted index.succ))).of_le_mul
      (c := vectorLip) hmeasurable
    exact Eventually.of_forall fun point => by
      simpa only [flux, hzero, sub_zero] using!
        hlipschitz point (vectorOfClasses (fun index => restricted index.succ) point) 0
  let originalFlux := hfluxLp.toLp
    (fun point => flux point (vectorOfClasses (fun index => restricted index.succ) point))
  obtain ⟨source, hsource, hsourcePointwise, hsourceAE⟩ := bounded_source_representative
    (Lp.stronglyMeasurable witness.forcing).measurable hsourceBound witness.forcing_bound
  have hweak (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∫ point in region, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in region, source point * test point := by
    have hgradientZero (point : SpatialPoint) (hp : point ∉ region) : gradient test point = 0 := by
      change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point) = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun hm => hp (htest.tsupport_subset hm)), map_zero]
    have htestZero (point : SpatialPoint) (hp : point ∉ region) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hp (htest.tsupport_subset hm))
    have hfluxZero (point : SpatialPoint) (hp : point ∉ region) :
        inner ℝ (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
          (gradient test point) = 0 := by rw [hgradientZero point hp, inner_zero_right]
    have hsourceZero (point : SpatialPoint) (hp : point ∉ region) :
        witness.forcing point * test point = 0 := by rw [htestZero point hp, mul_zero]
    calc
      _ = ∫ point in region, inner ℝ
          (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxLp.coeFn_toLp, hvector] with point hactual hvectorAt
        rw [hactual, hvectorAt]
      _ = ∫ point in outer, inner ℝ
          (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
          (gradient test point) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfluxZero,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun point hp => hfluxZero point (fun hm => hp (hsubset hm)))]
      _ = ∫ point in outer, witness.forcing point * test point :=
        witness.toZeroDirichletProfileWeakData.elliptic_weak_equation test (htest.mono hsubset)
      _ = ∫ point in region, witness.forcing point * test point := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun point hp => hsourceZero point (fun hm => hp (hsubset hm))),
          setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hsourceAE] with point hpoint
        rw [hpoint]
  have hvalue : witness.representative =ᵐ[volume.restrict region] restricted 0 :=
    witness.representative_value.trans (hcomponents 0).symm
  have hholder := huniform restricted hrestricted witness.representative witness.representative_C1
    hvalue witness.representative_gradient_bound flux hfluxMeasurable
    (fun point _ => hmonotone point)
    (fun point _ first second => (hlipschitz point first second).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun first _ second _ => hspatial first second)
    originalFlux hfluxLp.coeFn_toLp source hsource hsourcePointwise hweak
  simpa only [div_div, show (8 : ℝ) * 4 = 32 by norm_num] using hholder

end

end JSPPenrose.CoupledWarp
