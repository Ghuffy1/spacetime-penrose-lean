import JSPPenrose.TimeExpansionCompact

/-! The interpolated expansion stays inside any open convex interval containing the original values and the joined seam values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

variable {D P₀ B₀ : TensorField}

variable {J Q : TensorField} {V : Set ℝ}

attribute [local irreducible] timeExpansion levelTest

theorem seam_derivatives (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ J)
    (he : ∀ z, J (leafInclusion 0 z) = G (leafInclusion 0 z)) {c d : ℝ}
    (hc : 0 < c) (hd : c < d) (hy : y 0 = 0) :
    J y = G y ∧ ∀ i, tensorPartialDerivative i J y = tensorPartialDerivative i G y +
      (spatialDirection i) 0 • fullCutoffDifference (fullMetricQuotient G J) c d y := by
  have h := gaussianCoordinates_inverse y
  rw [hy] at h
  have hfirst := (full_difference_seam_jets G (fullMetricQuotient G J) J hG
    (fullMetricQuotient_contDiff G J hG hJ) hJ (fullMetricQuotient_identity G J hG hJ he)
    (BoundaryModel.projection y)).1
  have hmatch := he (BoundaryModel.projection y)
  rw [h] at hmatch
  simp_rw [h] at hfirst
  rw [(fullCutoffDifference_germ _ _ _ hc hd y hy.le).self_of_nhds]
  exact ⟨hmatch,hfirst⟩

theorem time_expansion_range (s : ℝ) (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ J)
    (he : ∀ z, J (leafInclusion 0 z) = G (leafInclusion 0 z))
    (hP : Continuous P₀) (hQ : Continuous Q)
    (hK : IsCompact K₀) (ht : ∀ y ∈ K₀, 0 ≤ y 0) (hg : ∀ y ∈ K₀, (G y).PosDef)
    (hn : ∀ y ∈ K₀, y 0 = 0 → ∀ i, G y 0 i = if i = 0 then 1 else 0)
    (hm : ∀ y ∈ K₀, y 0 = 0 → P₀ y 0 0 = Q y 0 0)
    (hV : IsOpen V) (hv : Convex ℝ V)
    (hf : ∀ y ∈ K₀, levelTest G (fullInverseTraceReversal G P₀) s (fun z => z 0) y ∈ V)
    (hj : ∀ y ∈ K₀, y 0 = 0 →
      levelTest J (fullInverseTraceReversal J Q) s (fun z => z 0) y ∈ V)
    {c d : ℝ} (hc : 0 < c) (hd : c < d) :
    ∃ L > (0:ℝ), ∀ l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ y ∈ K₀,
      let F := fullSmoothedMetric G (fullCutoffDifference (fullMetricQuotient G J) c d) scale
      let mom := gaussianSmoothedMomentum P₀ (fun z => Q z - P₀ z) l u scale
      levelTest F (fullInverseTraceReversal F mom) s (fun z => z 0) y ∈ V := by
  let D := fullCutoffDifference (fullMetricQuotient G J) c d
  let B : TensorField := fun z => Q z - P₀ z
  have hD : ContDiff ℝ ∞ D :=
    fullCutoffDifference_contDiff _ (fullMetricQuotient_contDiff G J hG hJ) _ _
  have hB : Continuous B := hQ.sub hP
  apply layer_compact s hG hD hP hB hK ht hg hV
  intro x hx hz
  obtain ⟨ha,htime|hweights⟩ := layer_zero hx (ht _ hx.1) hz
  · obtain ⟨hg',hder⟩ := seam_derivatives hG hJ he hc hd htime
    have hb : B x.1 0 0 = 0 := by
      change Q x.1 0 0 - P₀ x.1 0 0 = 0
      rw [hm _ hx.1 htime,sub_self]
    have hsum : (fun y => P₀ y + B y) = Q := by funext z; simp [B]
    rw [layer_expansion_seam s G D J P₀ B ha (hg _ hx.1) (hn _ hx.1 htime) hb hg' hder,hsum]
    exact hv (hf _ hx.1) (hj _ hx.1 htime) (sub_nonneg.mpr hx.2.2.1.2)
      hx.2.2.1.1 (sub_add_cancel 1 _)
  rw [layer_expansion_base _ _ _ _ _ ha hweights]
  exact hf _ hx.1

end JSPPenrose.FixedProfileJet.ExhaustionData
