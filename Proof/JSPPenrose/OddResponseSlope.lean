import JSPPenrose.LinearChartSlope
import JSPPenrose.OddAffineWeakReflection

/-! The norm of an odd Sobolev extension's scaled gradient is controlled by its upper half. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open NeumannReflection ViscousJangReflection ManifoldMixedGraph.ArtificialDirichlet
open EllipticPdes.Embedding

theorem odd_slope_control {n : SpatialIndex} {r t H : ℝ}
    (U D : SpatialPoint → SpatialPoint)
    (same : U =ᵐ[volume.restrict (ball 0 r)] oddVector n D)
    (bound : ∀ᵐ x ∂volume.restrict (openUpperHalfBall n 0 r), ‖t • U x‖ ≤ H) :
    ∀ᵐ x ∂volume.restrict (ball 0 r), ‖t • U x‖ ≤ H := by
  have b : ∀ᵐ x ∂volume, x ∈ openUpperHalfBall n 0 r → ‖t • U x‖ ≤ H :=
    (ae_restrict_iff' (isOpen_openUpperHalfBall _ _ _).measurableSet).mp bound
  have eq := (ae_restrict_iff' isOpen_ball.measurableSet).mp same
  have mp := (reflection n).measurePreserving.quasiMeasurePreserving
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,ae_restrict_of_ae b,
    ae_restrict_of_ae (mp.ae b),same,ae_restrict_of_ae (mp.ae eq),
    ae_restrict_of_ae (univ_ae_eq_union n)] with x hx hu hl he hf ha
  have sides : x ∈ upperHalfSpace n ∪ lowerHalfSpace n := ha.mp (mem_univ x)
  rcases sides with pos|neg
  · exact hu ⟨hx,pos⟩
  have hr : reflection n x ∈ ball (0:SpatialPoint) r := by
    simpa only [mem_ball,dist_zero_right,(reflection n).norm_map] using hx
  have hpos : 0 < reflection n x n := by rw [reflection_apply_normal];exact neg_pos.mpr neg
  have h := hl ⟨hr,hpos⟩
  rw [hf hr] at h
  rw [he]
  have hn : ¬ 0 ≤ x n := not_le.mpr neg
  simpa only [oddVector,ite_eq_right hn,ite_eq_left hpos.le,norm_smul,norm_neg,(reflection n).norm_map] using h

theorem odd_gradient_vector_ae {n : SpatialIndex} {r R : ℝ}
    {g : H1amb (openUpperHalfBall n 0 R)} {w : H1amb (ball (0:SpatialPoint) r)}
    (ho : MeasurableSet (openUpperHalfBall n (0:SpatialPoint) R))
    (d : ∀ j : SpatialIndex, (w j.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball 0 r)]
      oddGradient n (fun k => extendL2 ho (g k.succ)) j) :
    ∃ D, vectorOfClasses (fun i => w i.succ) =ᵐ[volume.restrict (ball 0 r)] oddVector n D := by
  let D := fun x => WithLp.toLp 2 (fun k : SpatialIndex => extendL2 ho (g k.succ) x)
  refine ⟨D,?_⟩
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr (fun k =>
    oddGradient_zeroExtension_signed_ae ho n (fun _ h => h.2) g k)),ae_all_iff.mpr d,
    vectorOfClasses_ae (fun i => w i.succ)] with x he hd hv
  rw [hv,oddVector_eq_signed_components]
  congr 1
  funext k
  exact (hd k).trans (he k)

theorem signed_eq_ae_ball {n : SpatialIndex} {r : ℝ} {f g : SpatialPoint → ℝ}
    (sign : ℝ) (h : f =ᵐ[volume.restrict (openUpperHalfBall n 0 r)] g) :
    signedExtension n sign f =ᵐ[volume.restrict (ball 0 r)] signedExtension n sign g := by
  have b := (ae_restrict_iff' (isOpen_openUpperHalfBall n 0 r).measurableSet).mp h
  have mp := (reflection n).measurePreserving.quasiMeasurePreserving
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,ae_restrict_of_ae b,
    ae_restrict_of_ae (mp.ae b),ae_restrict_of_ae (univ_ae_eq_union n)] with x hx hu hl ha
  have sides : x ∈ upperHalfSpace n ∪ lowerHalfSpace n := ha.mp (mem_univ x)
  rcases sides with pos|neg
  · rw [signedExtension_of_nonneg _ _ _ pos.le,signedExtension_of_nonneg _ _ _ pos.le]
    exact hu ⟨hx,pos⟩
  have hr : reflection n x ∈ ball (0:SpatialPoint) r := by
    simpa only [mem_ball,dist_zero_right,(reflection n).norm_map] using hx
  have hpos : 0 < reflection n x n := by rw [reflection_apply_normal]; exact neg_pos.mpr neg
  rw [signedExtension_of_neg _ _ _ neg,signedExtension_of_neg _ _ _ neg,hl ⟨hr,hpos⟩]

end JSPPenrose.CompactFlatHessian
