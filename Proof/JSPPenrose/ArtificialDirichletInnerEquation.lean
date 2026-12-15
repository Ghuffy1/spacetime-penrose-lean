module

public import JSPPenrose.ArtificialDirichletWeakSolution

/-!
The artificial-boundary H01 graph can be localized on a larger half-ball.
Its odd weak gradient persists on each smaller ball. The local equation
is needed only on that smaller half-ball, where the cutoff is one.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

def restrictHalfBallGraph (normal : SpatialIndex) (outerRadius radius : ℝ)
    (graph : H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal)) :
    H1amb (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) :=
  WithLp.toLp 2 (fun index : Fin 4 =>
    restrictL2 (Ω := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)
      (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (graph index)))

theorem restricted_zeroExtension_ae_on_ball
    (normal : SpatialIndex) {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (value : L2D (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal)) :
    let outer := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal
    let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    (extendL2 hinner (restrictL2 (Ω := inner) (extendL2 houter value)) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] (extendL2 houter value : SpatialPoint → ℝ) := by
  classical
  let outer := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal
  let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let restricted := restrictL2 (Ω := inner) (extendL2 houter value)
  have hrestricted : (restricted : SpatialPoint → ℝ) =ᵐ[volume.restrict inner] value :=
    coeFn_restrictL2_extendL2_of_subset houter hinner
      (inter_subset_inter_left _ (ball_subset_ball hradii)) value
  have hrestrictedGlobal := (ae_restrict_iff' hinner).mp hrestricted
  filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hinner restricted),
    ae_restrict_of_ae (coeFn_extendL2 houter value),
    ae_restrict_of_ae hrestrictedGlobal, ae_restrict_mem isOpen_ball.measurableSet]
      with point hsmall hlarge hrestrictedPoint hball
  by_cases hpositive : 0 < point normal
  · have hsmallMember : point ∈ inner := ⟨hball, hpositive⟩
    have hlargeMember : point ∈ outer := ⟨ball_subset_ball hradii hball, hpositive⟩
    rw [hsmall, indicator_of_mem hsmallMember, hrestrictedPoint hsmallMember,
      hlarge, indicator_of_mem hlargeMember]
  · have hnotSmall : point ∉ inner := fun hpoint => hpositive hpoint.2
    have hnotLarge : point ∉ outer := fun hpoint => hpositive hpoint.2
    rw [hsmall, indicator_of_notMem hnotSmall, hlarge, indicator_of_notMem hnotLarge]

theorem restricted_odd_hasWeakGradOn
    (normal : SpatialIndex) {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (graph : H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal)) :
    let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    let restricted := restrictHalfBallGraph normal outerRadius radius graph
    HasWeakGradOn (ball (0 : SpatialPoint) radius)
      (oddScalar normal (extendL2 hinner (restricted 0)))
      (oddGradient normal (fun direction => extendL2 hinner (restricted direction.succ))) := by
  let outer := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal
  let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let restricted := restrictHalfBallGraph normal outerRadius radius graph
  have hpreimage : reflection normal ⁻¹' ball (0 : SpatialPoint) radius =
      ball (0 : SpatialPoint) radius := by
    ext point
    simp only [mem_preimage, mem_ball, dist_zero_right, (reflection normal).norm_map]
  have hmeasure : MeasurePreserving (reflection normal)
      (volume.restrict (ball (0 : SpatialPoint) radius))
      (volume.restrict (ball (0 : SpatialPoint) radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball (0 : SpatialPoint) radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hcomponent (index : Fin 4) :
      (extendL2 hinner (restricted index) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] (extendL2 houter (graph index) : SpatialPoint → ℝ) :=
    restricted_zeroExtension_ae_on_ball normal hradii (graph index)
  have hvalue : oddScalar normal (extendL2 hinner (restricted 0))
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] oddScalar normal (extendL2 houter (graph 0)) := by
    filter_upwards [hcomponent 0, hmeasure.quasiMeasurePreserving.ae_eq_comp (hcomponent 0)]
      with point hpoint hreflected
    change extendL2 hinner (restricted 0) point - extendL2 hinner (restricted 0) (reflection normal point) = _
    change extendL2 hinner (restricted 0) (reflection normal point) =
      extendL2 houter (graph 0) (reflection normal point) at hreflected
    rw [hpoint, hreflected]
    rfl
  have hgradient (direction : SpatialIndex) :
      oddGradient normal (fun index => extendL2 hinner (restricted index.succ)) direction
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          oddGradient normal (fun index => extendL2 houter (graph index.succ)) direction := by
    filter_upwards [hcomponent direction.succ,
      hmeasure.quasiMeasurePreserving.ae_eq_comp (hcomponent direction.succ)] with point hpoint hreflected
    change extendL2 hinner (restricted direction.succ) point -
      reflectionSign normal direction * extendL2 hinner (restricted direction.succ) (reflection normal point) = _
    change extendL2 hinner (restricted direction.succ) (reflection normal point) =
      extendL2 houter (graph direction.succ) (reflection normal point) at hreflected
    rw [hpoint, hreflected]
    rfl
  exact (HasWeakGradOn.mono (subset_univ _) (oddExtension_hasWeakGradOn houter hgraph normal)).congr_ae
    hvalue.symm (fun direction => (hgradient direction).symm)

theorem odd_inner_isLocalWeakSolution_of_outer_H01
    (normal : SpatialIndex) {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (graph : H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (source : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hlocal :
      let restricted := restrictHalfBallGraph normal outerRadius radius graph
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
          (∑ row, matrix point row column * restricted row.succ point) * partialD column test point) =
          ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal, source point * test point) :
    let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    let restricted := restrictHalfBallGraph normal outerRadius radius graph
    ∃ extension : H1amb (ball (0 : SpatialPoint) radius),
      ∃ extendedSource : L2D (ball (0 : SpatialPoint) radius),
        IsLocalWeakSolution operator (ball (0 : SpatialPoint) radius) extension extendedSource ∧
        ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          oddScalar normal (extendL2 hinner (restricted 0))) ∧
        (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
            oddGradient normal (fun index => extendL2 hinner (restricted index.succ)) direction) ∧
        ((extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension normal (-1) (extendL2 hinner source)) := by
  let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let whole := ball (0 : SpatialPoint) radius
  let restricted := restrictHalfBallGraph normal outerRadius radius graph
  let scalar := oddScalar normal (extendL2 hinner (restricted 0))
  let derivative := oddGradient normal (fun direction => extendL2 hinner (restricted direction.succ))
  let forcing := signedExtension normal (-1) (extendL2 hinner source)
  have hpositive : ∀ point ∈ inner, 0 < point normal := fun _ hpoint => hpoint.2
  have hscalar : MemLp scalar 2 (volume.restrict whole) :=
    (oddScalar_memLp normal (Lp.memLp (extendL2 hinner (restricted 0)))).mono_measure Measure.restrict_le_self
  have hderivative (direction : SpatialIndex) : MemLp (derivative direction) 2 (volume.restrict whole) :=
    (oddGradient_memLp normal (fun index => Lp.memLp (extendL2 hinner (restricted index.succ))) direction).mono_measure
      Measure.restrict_le_self
  have hforcing : MemLp forcing 2 (volume.restrict whole) :=
    ((oddScalar_memLp normal (Lp.memLp (extendL2 hinner source))).ae_eq
      (oddScalar_zeroExtension_signed_ae hinner normal hpositive source)).mono_measure Measure.restrict_le_self
  have hweak := restricted_odd_hasWeakGradOn normal hradii graph hgraph
  have hsolution := odd_matrix_localWeakSol_of_local_tests normal radius matrix operator hprincipal
    htransport hzeroth restricted source hlocal
  let extension : H1amb whole := WithLp.toLp 2
    (Fin.cons (hscalar.toLp scalar) (fun direction => (hderivative direction).toLp (derivative direction)))
  refine ⟨extension, hforcing.toLp forcing, ?_, ?_, ?_, hforcing.coeFn_toLp⟩
  · exact isLocalWeakSolution_of_localWeakSol operator hscalar hderivative hforcing hweak hsolution
  · change (hscalar.toLp scalar : SpatialPoint → ℝ) =ᵐ[volume.restrict whole] scalar
    exact hscalar.coeFn_toLp
  · intro direction
    change ((hderivative direction).toLp (derivative direction) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] derivative direction
    exact (hderivative direction).coeFn_toLp

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
