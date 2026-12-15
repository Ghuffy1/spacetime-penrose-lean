module

public import JSPPenrose.OriginalABFrame

@[expose] public section

namespace JSPPenrose.FixedProfileJet

noncomputable section

open Matrix
open scoped BigOperators Topology

def densityPrincipal (density : ℝ) (metric inverseMetric : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (jet : Input) : CovariantTensor :=
  fun row column => density * tensorPairing (weightedTensor metric inverseMetric scale hscale jet)
    (fun index => inverseMetric index row) (fun index => inverseMetric index column)

def densityDrift (density : ℝ) (inverseMetric tensor : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ) (jet : Input) : CartesianPoint :=
  density • vectorLoad inverseMetric tensor scale hscale homotopy jet

theorem densityPrincipal_first_jet (density : ℝ) (metric inverseMetric : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (value : ℝ)
    (firstPrescribed firstPrescribed' first : CartesianPoint) (second second' : CovariantTensor) :
    densityPrincipal density metric inverseMetric scale hscale (value, firstPrescribed, first, second) =
      densityPrincipal density metric inverseMetric scale hscale (value, firstPrescribed', first, second') := rfl

theorem densityDrift_first_jet (density : ℝ) (inverseMetric tensor : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (homotopy value : ℝ)
    (firstPrescribed firstPrescribed' first : CartesianPoint) (second second' : CovariantTensor) :
    densityDrift density inverseMetric tensor scale hscale homotopy (value, firstPrescribed, first, second) =
      densityDrift density inverseMetric tensor scale hscale homotopy (value, firstPrescribed', first, second') := rfl

end

end JSPPenrose.FixedProfileJet

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem densityPrincipal_frame (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame region)
    {point : M} (hpoint : point ∈ region)
    (prescribed function : M → ℝ) (density scale : ℝ) (hscale : 0 < scale)
    (row column : SpatialIndex) :
    FixedProfileJet.densityPrincipal density (data.frameGram frame point)
        (data.frameGram frame point)⁻¹ scale hscale (frameJet data frame prescribed function point)
        row column =
      density * (4 * conformalWeight data prescribed function scale hscale point) *
        principalTensor data prescribed function scale hscale point
          (∑ index : SpatialIndex, (data.frameGram frame point)⁻¹ index row • frame index point)
          (∑ index : SpatialIndex, (data.frameGram frame point)⁻¹ index column • frame index point) := by
  unfold FixedProfileJet.densityPrincipal FixedProfileJet.tensorPairing
  simp_rw [frame_weighted_tensor data hframe hpoint prescribed function scale hscale]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

theorem densityDrift_frame (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame region)
    {point : M} (hpoint : point ∈ region)
    (prescribed function : M → ℝ) (density scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ) :
    FixedProfileJet.densityDrift density (data.frameGram frame point)⁻¹
        (tensorFrame frame data.secondFundamentalForm point) scale hscale homotopy
        (frameJet data frame prescribed function point) =
      density • vectorFrame data frame (vectorLoad data prescribed function scale hscale homotopy) point := by
  rw [FixedProfileJet.densityDrift, frame_vector_load data hframe hpoint]

end
end JSPPenrose.IntrinsicFixedProfileSecondMap
