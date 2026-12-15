module
public import JSPPenrose.SchwarzschildShiftCharts
public import JSPPenrose.SchwarzschildLieCoordinates

/-! Recovery of the original tensors from a static exterior with vanishing twist. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Filter Topology
open scoped Topology ContDiff InnerProductSpace

/-- The normalized shift covector in the classified static quotient. -/
def staticShiftForm (m : ℝ) (g : MetricField) (X : SpatialPoint → SpatialPoint)
    (x : SpatialPoint) : SpatialPoint →L[ℝ] ℝ := (lapseSq m x)⁻¹ • g x (X x)

/-- The closed shift on the full positive-mass exterior produces the time
coordinate, the embedded spacelike graph and both prescribed tensors. -/
theorem recover_original_tensors_of_closed_shift {m : ℝ} (hm : 0<m)
    (g : MetricField) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ) (u : SpatialPoint → ℝ)
    (X : SpatialPoint → SpatialPoint)
    (hg : ∀ y∈exterior m, ContDiffAt ℝ 1 g y) (hX : ∀ y∈exterior m, ContDiffAt ℝ 1 X y)
    (hsym : ∀ y∈exterior m, ∀ v w, g y v w = g y w v)
    (hu : ∀ y∈exterior m, 0<u y) (hpos : ∀ y∈exterior m, ∀ v : SpatialPoint, v≠0 → 0<g y v v)
    (hstatic : ∀ y∈exterior m, ∀ v w, spatialFactor m y * ⟪v,w⟫_ℝ =
      g y v w + (g y (X y) v)*(g y (X y) w)/lapseSq m y)
    (hnorm : ∀ y∈exterior m, lapseSq m y=u y ^ 2-g y (X y) (X y))
    (hstationary : ∀ y∈exterior m, ∀ v w, lieDerivative g X y v w + 2*u y*K y v w=0)
    (htwist : ∀ y∈exterior m, ∀ v w, fderiv ℝ (staticShiftForm m g X) y v w =
      fderiv ℝ (staticShiftForm m g X) y w v) :
    ∃ H : SpatialPoint → ℝ, (∀ y∈exterior m, ContDiffAt ℝ 2 H y) ∧
      (∀ y∈exterior m, HasFDerivAt H (-staticShiftForm m g X y) y) ∧
      IsEmbedding (fun y : exterior m => graph H y.val) ∧ ∀ x∈exterior m,
      0<cone m H x ∧ ∀ v w, g x v w = metric m x (fderiv ℝ (graph H) x v) (fderiv ℝ (graph H) x w) ∧
        K x v w = -metric m x (unitNormal m H x) (graphAcceleration m H x v w) := by
  let form := staticShiftForm m g X
  have reg (x : SpatialPoint) (hx : x∈exterior m) : ContDiffAt ℝ 1 form x :=
    (((smooth_coefficients hm hx).2.of_le (by norm_num)).inv (exterior_parameters hm hx).2.1.ne').smul
      ((hg x hx).clm_apply (hX x hx))
  obtain ⟨F,hF⟩ := exterior_closed_shift_primitive hm form
    (fun y hy => (reg y hy).differentiableAt_one) htwist
  let H := fun y => -F y
  have hopen : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
  have hH (x : SpatialPoint) (hx : x∈exterior m) : ContDiffAt ℝ 2 H x := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n:=1)).2
    exact ⟨fun y => -form y,⟨exterior m,hopen.mem_nhds hx,fun y hy => (hF y hy).neg⟩,(reg x hx).neg⟩
  refine ⟨H,hH,fun y hy => (hF y hy).neg,recover_original_tensors_of_killing hm g K u H X (fun y hy => (hg y hy).differentiableAt_one)
    (fun y hy => (hX y hy).differentiableAt_one) hsym hu hpos hstatic ?_ hnorm hstationary hH⟩
  intro y hy v
  have hder : fderiv ℝ H y = -form y := (hF y hy).neg.fderiv
  rw [hder]
  change g y (X y) v = -lapseSq m y * (-((lapseSq m y)⁻¹ * g y (X y) v))
  field_simp [(exterior_parameters hm hy).2.1.ne']

end JSPPenrose.SchwarzschildGraph
