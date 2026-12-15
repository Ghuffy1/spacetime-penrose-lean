module

public import JSPPenrose.LocalHalfBallSourceAlgebra
public import JSPPenrose.ClassicalHalfBallWeakJets

/-!
The actual coordinate regularized source has every finite weak order
available from the scalar gradient. Coefficient fields are smooth from
the upper side, the scalar is C1 there, and the weak scalar family has
one additional derivative. The compact positive regularizer supplies
the interval required by the square-root composition theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.HalfBallSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding JSPPenrose.WeakRegularizedSource

private theorem classical_local_Hk
    (normal : SpatialIndex) (base : SpatialPoint) (outerRadius : ℝ) (order : ℕ)
    (function : SpatialPoint → ℝ)
    (hsmooth : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ function (closedUpperHalfSpace normal) point) :
    LocalHalfBallHk normal base outerRadius order function := by
  intro radius hradius hradii
  obtain ⟨hmem, family, _⟩ := exists_iteratedWeakDerivatives_of_contDiffWithinAt_halfBall
    order normal base radius function (fun point hp =>
      (hsmooth point ⟨closedBall_subset_closedBall hradii.le hp.1, hp.2⟩).of_le (by simp))
  exact ⟨hmem, ⟨family⟩⟩

private theorem first_partial_local_Hk
    (normal : SpatialIndex) (base : SpatialPoint) (outerRadius : ℝ) (order : ℕ)
    (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hmem : MemLp function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius)
      (order + 1) (hmem.toLp function)) (index : SpatialIndex) :
    LocalHalfBallHk normal base outerRadius order (withinPartial normal index function) := by
  let outer := openUpperHalfBall normal base outerRadius
  have hopen := isOpen_openUpperHalfBall normal base outerRadius
  have hfunctionOn : ContDiffOn ℝ 1 function outer := by
    intro point hp
    exact ((hfunction point ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hp.2))).contDiffWithinAt
  have hclassical := hasWeakGradOn_of_coordinate_contDiffOn hopen hfunctionOn
  have hwithin : HasWeakGradOn outer function (fun next => withinPartial normal next function) := by
    apply hclassical.congr_ae EventuallyEq.rfl
    intro next
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact (withinPartial_eq_partialDerivative normal next function (show 0 < point normal from hp.2)).symm
  have hgradientMem (next : SpatialIndex) : MemLp (withinPartial normal next function) 2
      (volume.restrict outer) := by
    have hcompact : IsCompact (closedBall base outerRadius ∩ closedUpperHalfSpace normal) :=
      (isCompact_closedBall base outerRadius).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
    have hcontinuous : ContinuousOn (withinPartial normal next function)
        (closedBall base outerRadius ∩ closedUpperHalfSpace normal) := by
      intro point hp
      exact (((hfunction point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
          continuousWithinAt_const).mono inter_subset_right
    apply memLp_of_continuousOn_compact hopen.measurableSet hcompact
      (fun point hp => ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩) hcontinuous 2
  have hclassicalClass : HasWeakDerivOn outer index (hmem.toLp function)
      ((hgradientMem index).toLp (withinPartial normal index function)) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hmem hgradientMem hwithin index
  have hfirstEq : family.D [index] = (hgradientMem index).toLp (withinPartial normal index function) :=
    NormalFourthDerivative.weakDerivOn_unique_of_isOpen hopen index
      (family.hasWeakDerivOn_D_singleton index) hclassicalClass
  have hfirstRep : (family.D [index] : SpatialPoint → ℝ) =ᵐ[volume.restrict outer]
      withinPartial normal index function := by
    rw [hfirstEq]
    exact (hgradientMem index).coeFn_toLp
  intro radius hradius hradii
  have hsubset : openUpperHalfBall normal base radius ⊆ outer :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  let value := restrictL2 (Ω := openUpperHalfBall normal base radius)
    (extendL2 hopen.measurableSet (family.D [index]))
  have hvalue : value =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      withinPartial normal index function :=
    (coeFn_restrictL2_extendL2_of_subset hopen.measurableSet
      (isOpen_openUpperHalfBall normal base radius).measurableSet hsubset _).trans
      (ae_restrict_of_ae_restrict_of_subset hsubset hfirstRep)
  have hvalueMem := (Lp.memLp value).ae_eq hvalue
  have hvalueEq : value = hvalueMem.toLp (withinPartial normal index function) :=
    Lp.ext (hvalue.trans hvalueMem.coeFn_toLp.symm)
  exact ⟨hvalueMem, ⟨((family.deriv index).restrict hopen.measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet hsubset).congr hvalueEq⟩⟩

/-- H^(k+1) of the C1 scalar gives H^k of its actual regularized source,
for every integer k at least two, with all coefficient/radicand data derived. -/
theorem coordinate_regularized_source_local_Hk
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ forcing (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hmem : MemLp function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius)
      (order + 2 + 1) (hmem.toLp function))
    (hpositive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (scale : ℝ)
    (hnonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      scale * regularizer point ≠ 0) :
    LocalHalfBallHk normal base outerRadius (order + 2)
      (RegularizedNorm.weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing function scale) := by
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  let entry (first second : SpatialIndex) (point : SpatialPoint) := coefficient point first second
  let vector (index : SpatialIndex) := withinPartial normal index function
  let scaledRegularizer := fun point => scale * regularizer point
  let scaledForcing := fun point => scale * forcing point
  let radicand := fun point => (∑ first, ∑ second,
    entry first second point * vector first point * vector second point) + scaledRegularizer point ^ 2
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hentry (first second : SpatialIndex) : LocalHalfBallHk normal base outerRadius (order + 2)
      (entry first second) := classical_local_Hk normal base outerRadius (order + 2) _
    (fun point hp => (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point
      (hcoefficient point hp))
  have hvector (index : SpatialIndex) : LocalHalfBallHk normal base outerRadius (order + 2) (vector index) :=
    first_partial_local_Hk normal base outerRadius (order + 2) function hfunction hmem family index
  have hreg : LocalHalfBallHk normal base outerRadius (order + 2) scaledRegularizer :=
    classical_local_Hk normal base outerRadius (order + 2) _
      (fun point hp => contDiffWithinAt_const.mul (hregularizer point hp))
  have hw : LocalHalfBallHk normal base outerRadius (order + 2) weight :=
    classical_local_Hk normal base outerRadius (order + 2) _ hweight
  have hf : LocalHalfBallHk normal base outerRadius (order + 2) scaledForcing :=
    classical_local_Hk normal base outerRadius (order + 2) _
      (fun point hp => contDiffWithinAt_const.mul (hforcing point hp))
  have hgradient : ContinuousOn (gradientWithin function (closedUpperHalfSpace normal)) compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function (closedUpperHalfSpace normal) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hp
    exact ((hfunction point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).mono inter_subset_right
  have hoperator : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousWithinAt.mono inter_subset_right)
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradientWithin function (closedUpperHalfSpace normal) point),
        gradientWithin function (closedUpperHalfSpace normal) point⟫ + scaledRegularizer point ^ 2 := by
    change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient point first second * withinPartial normal first function point *
        withinPartial normal second function point) + scaledRegularizer point ^ 2 = _
    simp_rw [← gradientWithin_coordinate_apply]
    rw [coordinate_quadratic_eq_inner]
  have hradicandContinuous : ContinuousOn radicand compact := by
    have hregContinuous : ContinuousOn scaledRegularizer compact :=
      fun point hp => (contDiffWithinAt_const.mul (hregularizer point hp)).continuousWithinAt.mono inter_subset_right
    exact (((hoperator.clm_apply hgradient).inner hgradient).add (hregContinuous.pow 2)).congr
      (fun point _ => hradicandEq point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicandEq]
    exact add_pos_of_nonneg_of_pos (hpositive point hp _) (sq_pos_of_ne_zero (hnonzero point hp))
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := hcompact.exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base outerRadius),
      radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base outerRadius).measurableSet]
      with point hp
    have hpoint : point ∈ compact := ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩
    exact ⟨hlowerBound point hpoint, (le_abs_self _).trans (hupper point hpoint)⟩
  have hresult := regularized_quadratic_source_local_Hk order normal base hbase outerRadius
    entry vector scaledRegularizer weight scaledForcing hentry hvector hreg hw hf hlower hvalues
  have hsourceEq : (fun point => weight point * Real.sqrt (radicand point) + scaledForcing point) =
      RegularizedNorm.weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing function scale := by
    funext point
    rw [hradicandEq]
    rfl
  change LocalHalfBallHk normal base outerRadius (order + 2)
    (fun point => weight point * Real.sqrt (radicand point) + scaledForcing point) at hresult
  rw [hsourceEq] at hresult
  exact hresult

end JSPPenrose.HalfBallSobolevAlgebra
