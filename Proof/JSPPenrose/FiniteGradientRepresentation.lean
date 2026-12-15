module

public import JSPPenrose.IntrinsicConormalExtension
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Every smooth compactly supported tangent field is a finite sum of smooth
compactly supported scalar coefficients times gradients of smooth scalars.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Module Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_local_gradient_frame (data : SmoothInitialData M) (center : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      IsCompact (closure neighborhood) ∧
      ∃ potential : SpatialIndex → M → ℝ,
        (∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (potential index)) ∧
        IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ (fun index => data.gradient (potential index)) neighborhood := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let chart := extChartAt (𝓡∂ 3) center
  obtain ⟨cutoff, _, hsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) center).mem_iff.mp
    ((isOpen_extChartAt_source (I := 𝓡∂ 3) center).mem_nhds (mem_extChartAt_source (I := 𝓡∂ 3) center))
  let potential (index : SpatialIndex) (point : M) := cutoff point * chart point index
  have hcoordinate (index : SpatialIndex) {point : M} (hpoint : point ∈ chart.source) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun other => chart other index) point := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
      (contMDiffAt_extChartAt' (by simpa only [chart, extChartAt_source] using hpoint))
  have hpotential (index : SpatialIndex) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (potential index) := by
    apply contMDiff_of_tsupport
    intro point hpoint
    exact cutoff.contMDiffAt.mul (hcoordinate index (hsupport (tsupport_mul_subset_left hpoint)))
  let neighborhood := interior {point | cutoff point = 1} ∩ chart.source
  have hopen : IsOpen neighborhood := isOpen_interior.inter (isOpen_extChartAt_source (I := 𝓡∂ 3) center)
  have hcenter : center ∈ neighborhood :=
    ⟨mem_interior_iff_mem_nhds.mpr cutoff.eventuallyEq_one, mem_extChartAt_source (I := 𝓡∂ 3) center⟩
  have hcompact : IsCompact (closure neighborhood) := by
    apply cutoff.hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_tsupport (cutoff : M → ℝ))
    intro point hpoint
    apply subset_tsupport
    change cutoff point ≠ 0
    rw [show cutoff point = 1 from interior_subset hpoint.1]
    exact one_ne_zero
  have hderivative (point : M) (hpoint : point ∈ neighborhood) (index : SpatialIndex)
      (vector : SpatialTangent point) :
      mvfderiv (I := 𝓡∂ 3) (potential index) point vector =
        (show SpatialPoint from mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point vector) index := by
    have hnear : potential index =ᶠ[𝓝 point] (fun other => chart other index) := by
      filter_upwards [hopen.mem_nhds hpoint] with other hother
      change cutoff other * _ = _
      rw [show cutoff other = 1 from interior_subset hother.1,one_mul]
    have hder : mvfderiv (I := 𝓡∂ 3) (potential index) point = mvfderiv (I := 𝓡∂ 3) (fun other => chart other index) point := by
      ext v
      exact congrArg (fun D => D v) (hnear.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ,ℝ)))
    rw [hder]
    let projection := EuclideanSpace.proj (𝕜 := ℝ) index
    have hchain := mvfderiv_comp_apply point projection.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (by simpa only [chart, extChartAt_source] using hpoint.2)) vector
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hchain
    exact hchain
  have hindependent (point : M) (hpoint : point ∈ neighborhood) :
      LinearIndependent ℝ (fun index => data.gradient (potential index) point) := by
    apply Fintype.linearIndependent_iff.mpr
    intro coefficients hzero index
    let derivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point
    have hinvertible := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 3) (x := center) hpoint.2
    let vector := derivative.inverse (spatialDirection index)
    have hvector : derivative vector = spatialDirection index := hinvertible.self_apply_inverse _
    have hpairing := congrArg (fun tangent => data.metric.inner point tangent vector) hzero
    simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, map_zero, ContinuousLinearMap.zero_apply] at hpairing
    simp_rw [data.gradient_pairing, hderivative point hpoint] at hpairing
    change (∑ other, coefficients other * (show SpatialPoint from derivative vector) other) = 0 at hpairing
    rw [hvector] at hpairing
    simpa only [spatialDirection, EuclideanSpace.single, PiLp.single, PiLp.toLp_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hpairing
  refine ⟨neighborhood, hopen, hcenter, hcompact, potential, hpotential, ?_⟩
  exact {
    linearIndependent := fun hpoint => hindependent _ hpoint
    generating := fun hpoint =>
      ((hindependent _ hpoint).span_eq_top_of_card_eq_finrank (by
        change Fintype.card SpatialIndex = Module.finrank ℝ SpatialPoint
        simp only [finrank_euclideanSpace])).ge
    contMDiffOn := fun index point _ => (data.gradient_smooth (hpotential index point)).contMDiffWithinAt }

theorem exists_finite_gradient_representation (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (field : SpatialVectorField M)
    (hfield : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point)))
    (hcompact : IsCompact (closure {point | field point ≠ 0})) :
    ∃ indices : Finset M, ∃ potential coefficient : (indices × SpatialIndex) → M → ℝ,
      (∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (potential index)) ∧
      (∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (coefficient index)) ∧
      (∀ index, HasCompactSupport (coefficient index)) ∧
      ∀ point, field point = ∑ index, coefficient index point • data.gradient (potential index) point := by
  classical
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  choose neighborhood hopen hcenter hneighborhood potential hpotential hframe using
    data.exists_local_gradient_frame
  let compact := closure {point | field point ≠ 0}
  obtain ⟨indices, hcover⟩ := hcompact.elim_finite_subcover neighborhood hopen (by
    intro point _
    exact mem_iUnion.mpr ⟨point, hcenter point⟩)
  have hfiniteCover : compact ⊆ ⋃ center : indices, neighborhood center.val := by
    intro point hpoint
    obtain ⟨center, hmem, hpoint⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hmem⟩, hpoint⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3)
    hcompact.isClosed (fun center : indices => neighborhood center.val)
      (fun center => hopen center.val) hfiniteCover
  let coefficients (center : indices) (index : SpatialIndex) (point : M) : ℝ :=
    ∑ other, (data.frameGram (fun i => data.gradient (potential center.val i)) point)⁻¹ index other *
      data.metric.inner point (field point) (data.gradient (potential center.val other) point)
  let weighted (index : indices × SpatialIndex) (point : M) : ℝ :=
    partition index.1 point * coefficients index.1 index.2 point
  have hcoefficients (center : indices) (index : SpatialIndex) {point : M}
      (hpoint : point ∈ neighborhood center.val) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (coefficients center index) point := by
    apply ContMDiffAt.sum (t := Finset.univ)
    intro other _
    exact (data.frameInverseGram_smoothAt (hframe center.val) (hopen center.val) hpoint index other).mul
      (tensorEvaluation_smoothAt (data.metric.contMDiff point) (hfield point)
        (data.gradient_smooth (hpotential center.val other point)))
  have hweighted (index : indices × SpatialIndex) :
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (weighted index) := by
    apply contMDiff_of_tsupport
    intro point hpoint
    exact (partition index.1).2.contMDiffAt.mul
      (hcoefficients index.1 index.2 (hsubordinate index.1 (tsupport_mul_subset_left hpoint)))
  have hweightedSupport (index : indices × SpatialIndex) : HasCompactSupport (weighted index) :=
    (hneighborhood index.1.val).of_isClosed_subset (isClosed_tsupport _) 
      ((tsupport_mul_subset_left.trans (hsubordinate index.1)).trans subset_closure)
  have hlocal (center : indices) (point : M) :
      partition center point • field point =
        ∑ index, weighted (center, index) point • data.gradient (potential center.val index) point := by
    by_cases hpoint : point ∈ neighborhood center.val
    · have hsum := (hframe center.val).coeff_sum_eq field hpoint
      have hcoeff := data.frameCoefficients_eq_inverse_gram (hframe center.val) hpoint field
      rw [hsum]
      simp only [Finset.smul_sum, smul_smul, weighted]
      apply Finset.sum_congr rfl
      intro index _
      change (partition center point * (hframe center.val).coeff index point (field point)) •
          data.gradient (potential center.val index) point =
        (partition center point * coefficients center index point) •
          data.gradient (potential center.val index) point
      rw [congrFun hcoeff index]
      rfl
    · have hzero : partition center point = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => hpoint (hsubordinate center hs))
      simp only [hzero, zero_smul, weighted, zero_mul, Finset.sum_const_zero]
  refine ⟨indices, (fun index => potential index.1.val index.2), weighted,
    (fun index => hpotential index.1.val index.2), hweighted, hweightedSupport, ?_⟩
  intro point
  have hpartition : (∑ center : indices, partition center point) • field point = field point := by
    by_cases hpoint : point ∈ compact
    · have hone : ∑ center : indices, partition center point = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hpoint
      rw [hone, one_smul]
    · have hzero : field point = 0 := by
        by_contra hne
        exact hpoint (subset_closure hne)
      simp only [hzero, smul_zero]
  rw [← hpartition, Finset.sum_smul]
  simp_rw [hlocal]
  exact (Fintype.sum_prod_type (fun x : indices × SpatialIndex =>
    weighted x point • data.gradient (potential x.1.val x.2) point)).symm

end

end JSPPenrose.SmoothInitialData
