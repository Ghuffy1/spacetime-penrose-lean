module

public import JSPPenrose.SmoothHalfBallMultiplier
public import EllipticPdes.Regularity.IteratedSum

/-!
All finite weak orders are recovered from a smooth positive diagonal
coefficient and a genuine weighted identity. This is the algebraic
normal-derivative step used after tangential elliptic estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HigherNormalRecovery

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding

/-- Dividing by a smooth coefficient that is nonzero on the compact patch
preserves every known weak order of the weighted product. -/
theorem hasIteratedWeakDerivOn_of_weighted_product
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (coefficient : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace normal) point)
    (hnonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      coefficient point ≠ 0)
    (unknown weighted : L2D (openUpperHalfBall normal base radius))
    (hweighted : (weighted : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        fun point => coefficient point * unknown point)
    (derivatives : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order weighted) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order unknown) := by
  have hinverse (point : SpatialPoint)
      (hpoint : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal) :
      ContDiffWithinAt ℝ ∞ (fun other => (coefficient other)⁻¹)
        (closedUpperHalfSpace normal) point :=
    (hcoefficient point hpoint).inv (hnonzero point hpoint)
  have hrepresentation : (unknown : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        fun point => (coefficient point)⁻¹ * weighted point := by
    filter_upwards [hweighted,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hweightedPoint hpoint
    have hpointClosed : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal :=
      ⟨ball_subset_closedBall hpoint.1, by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint.2).le⟩
    rw [hweightedPoint, ← mul_assoc, inv_mul_cancel₀ (hnonzero point hpointClosed), one_mul]
  exact hasIteratedWeakDerivOn_mul_smooth_halfBall normal base hbase radius hradius order
    (fun point => (coefficient point)⁻¹) hinverse weighted unknown derivatives hrepresentation

private def zeroDerivatives {region : Set SpatialPoint} (order : ℕ) :
    HasIteratedWeakDerivOn region order (0 : L2D region) where
  D _ := 0
  D_nil := rfl
  D_step _ _ _ := HasWeakDerivOn.zero

private theorem hasIteratedWeakDerivOn_finsetSum
    {I : Type*} {region : Set SpatialPoint} (order : ℕ)
    (indices : Finset I) (terms : I → L2D region)
    (hterms : ∀ index ∈ indices, Nonempty (HasIteratedWeakDerivOn region order (terms index))) :
    Nonempty (HasIteratedWeakDerivOn region order (∑ index ∈ indices, terms index)) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Nonempty.intro (zeroDerivatives (region := region) order)
  | @insert index indices hnotMem ih =>
    obtain ⟨hfirst⟩ := hterms index (Finset.mem_insert_self _ _)
    obtain ⟨hrest⟩ := ih (fun next hnext => hterms next (Finset.mem_insert_of_mem hnext))
    simpa only [Finset.sum_insert hnotMem] using Nonempty.intro (hfirst.add hrest)

/-- Smooth weighted lower-order terms recover every weak order of the
unknown isolated by the elliptic normal diagonal. -/
theorem hasIteratedWeakDerivOn_of_weighted_sum
    {I : Type*} [Fintype I]
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (coefficient : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace normal) point)
    (hnonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      coefficient point ≠ 0)
    (weights : I → SpatialPoint → ℝ)
    (hweights : ∀ index, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ (weights index) (closedUpperHalfSpace normal) point)
    (unknown : L2D (openUpperHalfBall normal base radius))
    (terms : I → L2D (openUpperHalfBall normal base radius))
    (hterms : ∀ index, HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
      order (terms index))
    (hidentity : (fun point => coefficient point * unknown point)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        fun point => ∑ index, weights index point * terms index point) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order unknown) := by
  classical
  let upper := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let projection := upperHalfBallProjection normal base radius hradius
  have hweightOn (index : I) : ContDiffOn ℝ 1 (weights index) compact :=
    fun point hpoint => ((hweights index point hpoint).of_le (by simp)).mono inter_subset_right
  have hextensions (index : I) := BoundaryH3.exists_bounds_comp_upperHalfBallProjection
    normal base hbase radius hradius (weights index) (hweightOn index)
  choose constants bounds _hbounds hregular hbounded using hextensions
  let weightedTerms (index : I) : L2D upper :=
    mulCoeffL (hregular index).continuous.measurable
      (ae_restrict_of_ae (Eventually.of_forall (hbounded index))) (terms index)
  have hrepresentations (index : I) : (weightedTerms index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] fun point => weights index point * terms index point := by
    filter_upwards [mulCoeffL_coeFn (hregular index).continuous.measurable
      (ae_restrict_of_ae (Eventually.of_forall (hbounded index))) (terms index),
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hproduct hpoint
    change weightedTerms index point = _
    rw [hproduct]
    simp only [Function.comp_apply]
    rw [upperHalfBallProjection_eq_self normal base radius hradius
      ⟨ball_subset_closedBall hpoint.1, by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint.2).le⟩]
  have hweightedTerms (index : I) : Nonempty (HasIteratedWeakDerivOn upper order (weightedTerms index)) :=
    hasIteratedWeakDerivOn_mul_smooth_halfBall normal base hbase radius hradius order
      (weights index) (hweights index) (terms index) (weightedTerms index)
      (hterms index) (hrepresentations index)
  let weighted : L2D upper := ∑ index, weightedTerms index
  obtain ⟨hweightedDerivatives⟩ := hasIteratedWeakDerivOn_finsetSum order Finset.univ weightedTerms
    (fun index _ => hweightedTerms index)
  have hweighted : (weighted : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
      fun point => coefficient point * unknown point := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ weightedTerms,
      Filter.eventually_all.mpr hrepresentations, hidentity] with point hsum htermsPoint hidentityPoint
    change (∑ index, weightedTerms index) point = _
    rw [hsum]
    exact (Finset.sum_congr rfl (fun index _ => htermsPoint index)).trans hidentityPoint.symm
  exact hasIteratedWeakDerivOn_of_weighted_product normal base hbase radius hradius order
    coefficient hcoefficient hnonzero unknown weighted hweighted hweightedDerivatives

end

end JSPPenrose.HigherNormalRecovery
