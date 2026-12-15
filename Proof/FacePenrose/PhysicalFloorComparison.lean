module

public import FacePenrose.PhysicalFaceHeight
public import FacePenrose.WeakFloorBall
public import JSPPenrose.HalfSpaceTangentBall

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open Filter Manifold MeasureTheory Metric Set
open scoped Manifold Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open BoundaryModel (tangentBallCenter)
open NeumannReflection (closedUpperHalfSpace)

/-- A positive continuous source at an interior point gives a strict height floor
through the weak comparison on a small ball centered at that point. -/
theorem strict_height_at_interior_of_positive_weak_source
    {contact : SpatialPoint} {region : Set SpatialPoint} (hregion : region ∈ 𝓝 contact)
    {height source : SpatialPoint → ℝ} {floor : ℝ}
    (hheight : ContinuousOn height region) (hfloor : ∀ point ∈ region, floor ≤ height point)
    (hsource : ContinuousAt source contact) (hpositive : 0 < source contact)
    (hweak : ∀ radius > 0, closedBall contact radius ⊆ region →
      ∃ (operator : FullEllipticOp 3) (_hoperator : IsLipCoeff operator.toEllipticCoeff),
        operator.c = (fun _ => 0) ∧
        ∃ (weakHeight : H1amb (ball contact radius)) (weakSource : L2D (ball contact radius)),
          IsLocalWeakSolution operator (ball contact radius) weakHeight weakSource ∧
          (weakHeight 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball contact radius)] height ∧
          weakSource =ᵐ[volume.restrict (ball contact radius)] source) :
    floor < height contact := by
  let margin := source contact / 2
  have hmargin : 0 < margin := half_pos hpositive
  have hnear : {point : SpatialPoint | margin < source point} ∈ 𝓝 contact :=
    hsource.tendsto.eventually (eventually_gt_nhds (half_lt_self hpositive))
  obtain ⟨distance, hdistance, hnearBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hregion hnear)
  let radius := distance / 2
  have hradius : 0 < radius := half_pos hdistance
  have hball : closedBall contact radius ⊆ region ∩ {point | margin < source point} :=
    (closedBall_subset_ball (half_lt_self hdistance)).trans hnearBall
  have hballRegion : closedBall contact radius ⊆ region := hball.trans inter_subset_left
  obtain ⟨operator, hoperator, hpotential, weakHeight, weakSource, hsolution, hheightAe, hsourceAe⟩ :=
    hweak radius hradius hballRegion
  have hsourceLower : ∀ᵐ point ∂volume.restrict (ball contact radius),
      margin ≤ (weakSource point : ℝ) := by
    filter_upwards [hsourceAe, ae_restrict_mem (isOpen_ball : IsOpen (ball contact radius)).measurableSet]
      with point heq hpoint
    change weakSource point = source point at heq
    rw [heq]
    have hstrict : margin < source point := (hball (ball_subset_closedBall hpoint)).2
    exact hstrict.le
  obtain ⟨amplitude, hamplitude, hbarrier⟩ := WeakComparison.weak_floor_ball_barrier operator
    hoperator hpotential contact hradius hmargin (hheight.mono hballRegion)
    (fun point hpoint => hfloor point (hballRegion (sphere_subset_closedBall hpoint)))
    hsolution hsourceLower hheightAe
  have hbarrierPositive : 0 < Elliptic.barrier 1 radius contact contact := by
    simp only [Elliptic.barrier, Elliptic.barrierExp, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, sub_pos, Real.exp_lt_exp, neg_mul, one_mul]
    exact neg_lt_zero.mpr (sq_pos_of_pos hradius)
  linarith only [hbarrier contact (mem_closedBall_self hradius.le),
    mul_pos hamplitude hbarrierPositive]

/-- The positive source at a critical physical-face point gives a strict floor
inequality through comparison on a sufficiently small interior tangent ball. -/
theorem strict_height_at_physical_face_of_positive_weak_source
    {contact : SpatialPoint} (hcontact : contact 0 = 0)
    {region : Set SpatialPoint} (hregion : region ∈ 𝓝[closedUpperHalfSpace 0] contact)
    {height source : SpatialPoint → ℝ} {floor : ℝ}
    (hheight : ContinuousOn height region) (hfloor : ∀ point ∈ region, floor ≤ height point)
    (hsource : ContinuousWithinAt source (closedUpperHalfSpace 0) contact)
    (hpositive : 0 < source contact)
    (hcritical : HasFDerivWithinAt height (0 : SpatialPoint →L[ℝ] ℝ)
      (closedUpperHalfSpace 0) contact)
    (hweak : ∀ radius > 0, closedBall (tangentBallCenter contact radius) radius ⊆ region →
      ∃ (operator : FullEllipticOp 3) (_hoperator : IsLipCoeff operator.toEllipticCoeff),
        operator.c = (fun _ => 0) ∧
        ∃ (weakHeight : H1amb (ball (tangentBallCenter contact radius) radius))
          (weakSource : L2D (ball (tangentBallCenter contact radius) radius)),
          IsLocalWeakSolution operator (ball (tangentBallCenter contact radius) radius)
            weakHeight weakSource ∧
          (weakHeight 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball
            (tangentBallCenter contact radius) radius)] height ∧
          weakSource =ᵐ[volume.restrict (ball (tangentBallCenter contact radius) radius)] source) :
    floor < height contact := by
  let margin := source contact / 2
  have hmargin : 0 < margin := half_pos hpositive
  have hnear : {point : SpatialPoint | margin < source point} ∈ 𝓝[closedUpperHalfSpace 0] contact :=
    hsource.tendsto.eventually (eventually_gt_nhds (half_lt_self hpositive))
  have hnearRegion : region ∩ {point : SpatialPoint | margin < source point} ∈
      𝓝[range (𝓡∂ 3)] contact := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact inter_mem hregion hnear
  obtain ⟨radius, hradius, hball, _, hdist⟩ := BoundaryModel.exists_tangent_ball hcontact hnearRegion
  let center := tangentBallCenter contact radius
  have hballRegion : closedBall center radius ⊆ region := hball.trans inter_subset_left
  obtain ⟨operator, hoperator, hpotential, weakHeight, weakSource, hsolution, hheightAe, hsourceAe⟩ :=
    hweak radius hradius hballRegion
  have hsourceLower : ∀ᵐ point ∂volume.restrict (ball center radius),
      margin ≤ (weakSource point : ℝ) := by
    filter_upwards [hsourceAe, ae_restrict_mem (isOpen_ball : IsOpen (ball center radius)).measurableSet]
      with point heq hpoint
    change weakSource point = source point at heq
    rw [heq]
    have hstrict : margin < source point := (hball (ball_subset_closedBall hpoint)).2
    exact hstrict.le
  have hclosed : closedBall center radius ⊆ closedUpperHalfSpace (0 : SpatialIndex) :=
    closed_tangent_ball_subset_closedUpperHalfSpace 0 (BoundaryModel.tangentBallCenter_height hcontact radius)
  exact WeakComparison.weak_floor_tangent_contact_excluded operator hoperator hpotential center contact
    hradius hdist hmargin (hheight.mono hballRegion)
    (fun point hpoint => hfloor point (hballRegion (sphere_subset_closedBall hpoint)))
    (hcritical.mono hclosed) hsolution hsourceLower hheightAe

end JSPPenrose.ClosedFloorEstimates
