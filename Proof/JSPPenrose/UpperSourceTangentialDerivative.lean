module

public import JSPPenrose.BoundaryLinearH2Base
public import JSPPenrose.SecondTangentialWeakEquation

/-!
A full-ball even L2 source with a genuine upper-side H1 family has a
full-ball tangential weak derivative on each smaller ball. The equality
between the original L2 source and the even extension of its upper
restriction is proved through the measure-preserving reflection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

private theorem reflection_preserves_upper_lower
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ) :
    MeasurePreserving (reflection normal)
      (volume.restrict (ball base radius ∩ lowerHalfSpace normal))
      (volume.restrict (openUpperHalfBall normal base radius)) := by
  have hpreimage : reflection normal ⁻¹' openUpperHalfBall normal base radius =
      ball base radius ∩ lowerHalfSpace normal := by
    ext point
    simp only [openUpperHalfBall, mem_preimage, mem_inter_iff, mem_ball,
      reflection_dist_center normal base hbase, upperHalfSpace, lowerHalfSpace,
      mem_setOf_eq, reflection_apply_normal, neg_pos]
  have h := (reflection normal).measurePreserving.restrict_preimage
    (s := openUpperHalfBall normal base radius)
    (isOpen_openUpperHalfBall normal base radius).measurableSet
  rwa [hpreimage] at h

/-- The upper L2 representative reconstructs an even full-ball class. -/
theorem evenExtension_restrictUpper_ae_eq
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (value : L2D (ball base radius))
    (heven : (fun point => value (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] value) :
    evenExtension normal (restrictUpper normal base radius value)
      =ᵐ[volume.restrict (ball base radius)] value := by
  let upper := openUpperHalfBall normal base radius
  let lower := ball base radius ∩ lowerHalfSpace normal
  have hupper : (restrictUpper normal base radius value : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall normal base radius).measurableSet inter_subset_left value
  have hlower := (reflection_preserves_upper_lower normal base hbase radius).quasiMeasurePreserving.ae hupper
  have hupperAlmost : ∀ᵐ point ∂(volume.restrict (ball base radius)),
      point ∈ upper → restrictUpper normal base radius value point = value point := by
    have h := (ae_restrict_iff' (isOpen_openUpperHalfBall normal base radius).measurableSet).mp hupper
    exact ae_restrict_of_ae h
  have hlowerMeas : MeasurableSet lower := isOpen_ball.measurableSet.inter
    (measurableSet_lowerHalfSpace normal)
  have hlowerAlmost : ∀ᵐ point ∂(volume.restrict (ball base radius)),
      point ∈ lower → restrictUpper normal base radius value (reflection normal point) =
        value (reflection normal point) := by
    have h := (ae_restrict_iff' hlowerMeas).mp hlower
    exact ae_restrict_of_ae h
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hupperAlmost, hlowerAlmost, heven, ae_restrict_of_ae hnonzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hupperPoint hlowerPoint hevenPoint hnonzeroPoint hball
  rcases lt_or_gt_of_ne hnonzeroPoint with hnegative | hpositive
  · change signedExtension normal 1 (restrictUpper normal base radius value) point = value point
    rw [signedExtension_of_neg normal 1 _ hnegative, one_mul,
      hlowerPoint ⟨hball, hnegative⟩, hevenPoint]
  · change signedExtension normal 1 (restrictUpper normal base radius value) point = value point
    rw [signedExtension_of_nonneg normal 1 _ hpositive.le, hupperPoint ⟨hball, hpositive⟩]

/-- A genuine one-sided source family supplies the next full-ball tangential
weak derivative, with no assumption on the normal derivative across the face. -/
theorem exists_tangential_source_derivative
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (source : L2D (ball base outerRadius))
    (heven : (fun point => source (reflection normal point))
      =ᵐ[volume.restrict (ball base outerRadius)] source)
    (order : ℕ)
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius)
      (order + 1) (restrictUpper normal base outerRadius source)) :
    ∃ derivative : L2D (ball base radius),
      HasWeakDerivOn (ball base radius) tangent
        (restrictBall base outerRadius radius source) derivative := by
  let upper := openUpperHalfBall normal base outerRadius
  let upperSource := restrictUpper normal base outerRadius source
  let gradient (index : SpatialIndex) := hsource.D [index]
  have hgradient (index : SpatialIndex) : HasWeakDerivOn upper index upperSource (gradient index) :=
    hsource.hasWeakDerivOn_D_singleton index
  have hweak : HasWeakGradOn upper upperSource (fun index => gradient index) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  obtain ⟨value, derivative, hvalue, _hderivative, hderivativeWeak⟩ :=
    BoundaryH3.exists_tangential_weak_derivative_of_evenExtension normal tangent htangent base hbase
      outerRadius radius hradius hradii upperSource (fun index => gradient index)
      (Lp.memLp upperSource) (fun index => Lp.memLp (gradient index)) hweak
  have hsourceEven := evenExtension_restrictUpper_ae_eq normal base hbase outerRadius source heven
  have hrestrict : (restrictBall base outerRadius radius source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] source :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hradii.le) source
  have hsourceEvenSmall :
      evenExtension normal (restrictUpper normal base outerRadius source)
        =ᵐ[volume.restrict (ball base radius)] (source : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le) hsourceEven
  have hvalueEq : value = restrictBall base outerRadius radius source := by
    apply Lp.ext
    exact hvalue.trans (hsourceEvenSmall.trans hrestrict.symm)
  exact ⟨derivative, hvalueEq ▸ hderivativeWeak⟩

end JSPPenrose.BoundaryHigherRegularity
