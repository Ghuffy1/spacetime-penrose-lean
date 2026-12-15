import JSPPenrose.AMExampleExterior

/-! The Euclidean pullback metric on the closed exterior and connectedness of its full domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Solid

def euclidean : ContMDiffRiemannianMetric Iₑ ∞ V (TangentSpace Iₑ : V → Type) where
  inner := (riemannianMetricVectorSpace V).inner
  symm := (riemannianMetricVectorSpace V).symm
  pos := (riemannianMetricVectorSpace V).pos
  isVonNBounded := (riemannianMetricVectorSpace V).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace V).contMDiff.of_le (by simp)

def flat : SmoothInitialData Exterior where
  metric := SmoothMetricPullback.metric euclidean pos regular immersion
  secondFundamentalForm := 0
  tensor_symmetric _ _ _ := rfl
  tensor_smooth := Bundle.contMDiff_zeroSection ℝ
    (fun p : Exterior => SpatialTangent p →L[ℝ] SpatialTangent p →L[ℝ] ℝ)
  compact_boundary := compact_bd

lemma flat_inner (p : Exterior) (v w : SpatialTangent p) :
    flat.metric.inner p v w = ⟪δ pos p v, δ pos p w⟫ := rfl

lemma preconnected : IsPreconnected (range pos) := by
  have ho : {v : V | 1 < ‖v‖} = (closedBall 0 1)ᶜ := by
    ext v
    simp
  have hs := (isPreconnected_norm_exterior 1 zero_le_one).closure
  rw [ho,closure_compl,interior_closedBall _ one_ne_zero] at hs
  have hh : (ball (0:V) 1)ᶜ = {v : V | 1 ≤ ‖v‖} := by
    ext v
    simp
  rwa [hh,← image_pos] at hs

lemma distinct_point : ∃ p : Exterior, 1 < ‖pos p‖ := by
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ V 1
  obtain ⟨p,hp⟩ := image_pos.symm.subset (show v ∈ {v : V | 1 ≤ ‖v‖} from hv.le)
  exact ⟨p,by rwa [hp]⟩

instance connected : ConnectedSpace Exterior where
  isPreconnected_univ := closed.isEmbedding.isInducing.isPreconnected_image.mp
    (by rw [image_univ]; exact preconnected)
  toNonempty := distinct_point.nonempty

end Solid

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
