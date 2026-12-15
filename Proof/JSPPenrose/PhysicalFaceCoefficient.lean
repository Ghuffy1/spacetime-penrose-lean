module
public import JSPPenrose.OuterWeakPhysicalLoad
public import ReflectedCenteredBalance
import all OddDirichletC1

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open Metric MeasureTheory Set Filter Manifold Matrix SmoothCoordinateChart NeumannReflection OuterFace FixedProfileJet CoupledWarp
open EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- On the physical Dirichlet face the raised first gradient is normal.
Thus the rank-one axial term, and the complete weighted principal coefficient,
have vanishing mixed components in the boundary-orthogonal chart. -/
theorem physical_coefficient_face_parity (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0<scale) (f z : SpatialPoint → ℝ) (U : Set SpatialPoint) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hfce : ∀ y∈U, y 0=0 → f y=0)
    (hmixed : ∀ y∈U, y 0=0 → ∀ i k : SpatialIndex, ¬(i=0 ↔ k=0) → (c.metricInCoordinates data y)⁻¹ i k=0) :
    ∀ x∈U, x 0=0 → ∀ i k : SpatialIndex,
      (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k =
      entrySign i k*(secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k := by
  intro x hx hp i k
  have hd := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have htan (j : SpatialIndex) (hj : j≠0) : fderiv ℝ f x (spatialDirection j)=0 :=
    plane_partial_zero ho f _ x hx hp hfce hd.hasFDerivWithinAt j hj
  have hra (j : SpatialIndex) (hj : j≠0) : jetGradient (c.metricInCoordinates data) x (fderiv ℝ f x) j=0 := by
    apply Finset.sum_eq_zero
    intro l hl
    by_cases h : l=0
    · exact mul_eq_zero_of_left (hmixed x hx hp j l (by simp [h,hj])) _
    · exact mul_eq_zero_of_right _ (htan l h)
  by_cases hi : i=0 <;> by_cases hk : k=0
  · simp [entrySign,reflectionSign,hi,hk]
  · have h := hmixed x hx hp i k (by simp [hi,hk])
    simp [secondFluxStateMaps,stateAxial,fieldFluxState,h,hra k hk]
  · have h := hmixed x hx hp i k (by simp [hi,hk])
    simp [secondFluxStateMaps,stateAxial,fieldFluxState,h,hra i hi]
  · simp [entrySign,reflectionSign,hi,hk]

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.physical_coefficient_face_parity

