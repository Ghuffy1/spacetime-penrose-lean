module

public import JSPPenrose.IntrinsicBoundaryReflection

/-!
The reflected intrinsic source is the shifted regularized metric source
of the reflected graph. Almost-everywhere identities on the strict upper
half-ball pass through even reflection because reflection preserves
Lebesgue measure. The flat interface has measure zero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.NeumannReflection

private theorem reflection_preserves_lower_to_upper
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

theorem evenExtension_congr_ae_on_upperHalfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] second) :
    evenExtension normal first =ᵐ[volume.restrict (ball base radius)]
      evenExtension normal second := by
  let upper := openUpperHalfBall normal base radius
  let lower := ball base radius ∩ lowerHalfSpace normal
  have hupper : ∀ᵐ point ∂(volume.restrict (ball base radius)),
      point ∈ upper → first point = second point := by
    exact ae_restrict_of_ae
      ((ae_restrict_iff' (isOpen_openUpperHalfBall normal base radius).measurableSet).mp hequal)
  have hreflected :=
    (reflection_preserves_lower_to_upper normal base hbase radius).quasiMeasurePreserving.ae hequal
  have hlower : ∀ᵐ point ∂(volume.restrict (ball base radius)),
      point ∈ lower → first (reflection normal point) = second (reflection normal point) := by
    exact ae_restrict_of_ae
      ((ae_restrict_iff' (isOpen_ball.measurableSet.inter
        (measurableSet_lowerHalfSpace normal))).mp hreflected)
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hupper, hlower, ae_restrict_of_ae hnonzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hupperPoint hlowerPoint hnonzeroPoint hball
  rcases lt_or_gt_of_ne hnonzeroPoint with hnegative | hpositive
  · simp only [evenExtension, signedExtension_of_neg normal 1 first hnegative,
      signedExtension_of_neg normal 1 second hnegative, one_mul,
      hlowerPoint ⟨hball, hnegative⟩]
  · simp only [evenExtension, signedExtension_of_nonneg normal 1 first hpositive.le,
      signedExtension_of_nonneg normal 1 second hpositive.le,
      hupperPoint ⟨hball, hpositive⟩]

theorem even_ae_of_eq_evenExtension
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    {function upperValue : SpatialPoint → ℝ}
    (hvalue : function =ᵐ[volume.restrict (ball base radius)] evenExtension normal upperValue) :
    (fun point => function (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] function := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal)
      (volume.restrict (ball base radius)) (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hpullback := hmeasure.quasiMeasurePreserving.ae_eq_comp hvalue
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hpullback, hvalue, ae_restrict_of_ae hnonzero]
    with point hfirst hsecond hnonzeroPoint
  change function (reflection normal point) =
    evenExtension normal upperValue (reflection normal point) at hfirst
  rw [hfirst, hsecond]
  rcases lt_or_gt_of_ne hnonzeroPoint with hnegative | hpositive
  · have hreflection : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      exact (neg_pos.mpr hnegative).le
    simp only [evenExtension, signedExtension_of_nonneg normal 1 upperValue hreflection,
      signedExtension_of_neg normal 1 upperValue hnegative, one_mul]
  · have hreflection : reflection normal point normal < 0 := by
      rw [reflection_apply_normal]
      exact neg_neg_of_pos hpositive
    simp only [evenExtension, signedExtension_of_neg normal 1 upperValue hreflection,
      signedExtension_of_nonneg normal 1 upperValue hpositive.le, one_mul, reflection_involutive]

end JSPPenrose.NeumannReflection

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE

open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem reflected_coordinateSource_eq
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {radius reflectedRadius : ℝ} (hradii : reflectedRadius ≤ radius)
    (graph : H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (reflectedGraph : H1amb (ball patch.base reflectedRadius))
    (reflectedSource : L2D (ball patch.base reflectedRadius))
    (drift regularizer forcing lift : M → ℝ)
    (hgradient : ∀ direction : SpatialIndex,
      (reflectedGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball patch.base reflectedRadius)]
          gradientExtension 0 (fun index => graph index.succ) direction)
    (hsource : (reflectedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball patch.base reflectedRadius)]
        evenExtension 0 (coordinateSource data patch graph drift regularizer forcing lift)) :
    (reflectedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball patch.base reflectedRadius)]
      evenExtension 0 (fun point =>
        (Real.sqrt (patch.regularityMetric point).det * drift (patch.coordinates.parametrization point)) *
          RegularizedNorm.metricValue (Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹))
            (WithLp.toLp 2 (fun index => reflectedGraph index.succ point) +
              gradientWithin (lift ∘ patch.coordinates.parametrization)
                (closedUpperHalfSpace (0 : SpatialIndex)) point)
            (regularizer (patch.coordinates.parametrization point)) +
          Real.sqrt (patch.regularityMetric point).det * forcing (patch.coordinates.parametrization point)) := by
  let upper := openUpperHalfBall (0 : SpatialIndex) patch.base reflectedRadius
  have hsubset : upper ⊆ openUpperHalfBall (0 : SpatialIndex) patch.base radius :=
    fun _ hpoint => ⟨ball_subset_ball hradii hpoint.1, hpoint.2⟩
  have hgradientUpper (direction : SpatialIndex) :=
    ae_restrict_of_ae_restrict_of_subset (show upper ⊆ ball patch.base reflectedRadius from inter_subset_left)
      (hgradient direction)
  have hvector := ae_restrict_of_ae_restrict_of_subset hsubset
    (coordinateGradientMap_ae _ graph)
  have hformula : coordinateSource data patch graph drift regularizer forcing lift
      =ᵐ[volume.restrict upper]
        (fun point =>
          (Real.sqrt (patch.regularityMetric point).det * drift (patch.coordinates.parametrization point)) *
            RegularizedNorm.metricValue (Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹))
              (WithLp.toLp 2 (fun index => reflectedGraph index.succ point) +
                gradientWithin (lift ∘ patch.coordinates.parametrization)
                  (closedUpperHalfSpace (0 : SpatialIndex)) point)
              (regularizer (patch.coordinates.parametrization point)) +
            Real.sqrt (patch.regularityMetric point).det * forcing (patch.coordinates.parametrization point)) := by
    filter_upwards [Filter.eventually_all.mpr hgradientUpper, hvector,
      ae_restrict_mem (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base reflectedRadius).measurableSet]
      with point hgradientPoint hvectorPoint hpoint
    have hgradientVector :
        (coordinateGradientMap (openUpperHalfBall (0 : SpatialIndex) patch.base radius) graph :
          SpatialPoint → SpatialPoint) point =
            WithLp.toLp 2 (fun index => reflectedGraph index.succ point) := by
      rw [hvectorPoint]
      apply PiLp.ext
      intro direction
      simp only [PiLp.toLp_apply]
      have h := hgradientPoint direction
      rw [gradientExtension, signedExtension_of_nonneg 0 _ _ (show 0 < point 0 from hpoint.2).le] at h
      exact h.symm
    change Real.sqrt (patch.regularityMetric point).det *
      (drift (patch.coordinates.parametrization point) * RegularizedNorm.metricValue
        (coordinatePrincipal patch.regularityMetric point)
        ((coordinateGradientMap (openUpperHalfBall (0 : SpatialIndex) patch.base radius) graph :
          SpatialPoint → SpatialPoint) point +
            gradientWithin (lift ∘ patch.coordinates.parametrization)
              (closedUpperHalfSpace (0 : SpatialIndex)) point)
        (regularizer (patch.coordinates.parametrization point)) +
        forcing (patch.coordinates.parametrization point)) = _
    rw [hgradientVector]
    unfold coordinatePrincipal
    ring
  exact hsource.trans (evenExtension_congr_ae_on_upperHalfBall 0 patch.base patch.base_normal
    reflectedRadius hformula)

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
