module
public import JSPPenrose.SchwarzschildOriginalTensors
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Filter Topology
open scoped Topology InnerProductSpace Gradient ContDiff

abbrev MetricField := SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ

/-- Ordinary coordinate Lie derivative of a covariant two-tensor. -/
def lieDerivative (g : MetricField) (X : SpatialPoint → SpatialPoint) (x v w : SpatialPoint) :=
  fderiv ℝ (fun y => g y v w) x (X x) +
    g x (fderiv ℝ X x v) w + g x v (fderiv ℝ X x w)

private theorem covector_derivative (g : MetricField) (X : SpatialPoint → SpatialPoint)
    (x v w : SpatialPoint) (hg : DifferentiableAt ℝ g x) (hX : DifferentiableAt ℝ X x) :
    fderiv ℝ (fun y => g y (X y) w) x v =
    fderiv ℝ (fun y => g y (X x) w) x v + g x (fderiv ℝ X x v) w := by
  rw [fderiv_clm_apply (hg.clm_apply hX) (differentiableAt_const w),
    fderiv_clm_apply (hg.clm_apply (differentiableAt_const (X x))) (differentiableAt_const w),
    fderiv_clm_apply hg hX,fderiv_clm_apply hg (differentiableAt_const (X x))]
  simp [add_comm]

theorem shiftLie_eq_lieDerivative (g : MetricField) (X : SpatialPoint → SpatialPoint)
    (x v w : SpatialPoint) (hg : DifferentiableAt ℝ g x) (hX : DifferentiableAt ℝ X x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) :
    shiftLie (fun y a b => g y a b) (fun y a => g y (X y) a) x (X x) v w = lieDerivative g X x v w := by
  have hjet a b : fderiv ℝ (fun y => g y a b) x = fderiv ℝ (fun y => g y b a) x :=
    (show (fun y => g y a b) =ᶠ[𝓝 x] (fun y => g y b a) from hsym.mono (fun y h => h a b)).fderiv_eq
  unfold shiftLie lieDerivative
  rw [covector_derivative g X x v w hg hX, covector_derivative g X x w v hg hX,
    hjet (X x) w, hjet (X x) v, hsym.self_of_nhds (fderiv ℝ X x w) v]
  ring

/-- Interior recovery for the original symmetric metric with the usual
stationary equation expressed directly as L_X g + 2 u K = 0.
Static classification and a primitive of the shift are still required. -/
theorem recover_original_tensors_of_killing {m : ℝ} (hm : 0 < m)
    (g : MetricField) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ) (u H : SpatialPoint → ℝ)
    (X : SpatialPoint → SpatialPoint)
    (hgd : ∀ y ∈ exterior m, DifferentiableAt ℝ g y) (hXd : ∀ y ∈ exterior m, DifferentiableAt ℝ X y)
    (hsym : ∀ y ∈ exterior m, ∀ v w, g y v w = g y w v)
    (hu : ∀ y ∈ exterior m, 0 < u y)
    (hpos : ∀ y ∈ exterior m, ∀ v : SpatialPoint, v ≠ 0 → 0 < g y v v)
    (hstatic : ∀ y ∈ exterior m, ∀ v w, spatialFactor m y * ⟪v,w⟫_ℝ =
      g y v w + (g y (X y) v)*(g y (X y) w)/lapseSq m y)
    (hprimitive : ∀ y ∈ exterior m, ∀ v, g y (X y) v = -lapseSq m y*fderiv ℝ H y v)
    (hnorm : ∀ y ∈ exterior m, lapseSq m y = u y ^2-g y (X y) (X y))
    (hstationary : ∀ y ∈ exterior m, ∀ v w, lieDerivative g X y v w + 2*u y*K y v w = 0)
    (hs : ∀ y ∈ exterior m, ContDiffAt ℝ 2 H y) :
    IsEmbedding (fun y : exterior m => graph H y.val) ∧ ∀ x ∈ exterior m,
      0 < cone m H x ∧ ∀ v w, g x v w = metric m x (fderiv ℝ (graph H) x v) (fderiv ℝ (graph H) x w) ∧
        K x v w = -metric m x (unitNormal m H x) (graphAcceleration m H x v w) := by
  apply recover_original_tensors hm (fun y a b => g y a b) K u H X hu hpos hstatic hprimitive hnorm _ hs
  intro y hy v w
  have hopen : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
  have hlocal : ∀ᶠ z in 𝓝 y, ∀ a b, g z a b = g z b a :=
    Filter.mem_of_superset (hopen.mem_nhds hy) (fun z hz => hsym z hz)
  rw [shiftLie_eq_lieDerivative g X y v w (hgd y hy) (hXd y hy) hlocal]
  exact hstationary y hy v w

/-- The isotropic metric used in the graph calculation has the radial and
angular coefficients of the Schwarzschild areal-radius metric. -/
theorem isotropic_areal_metric {m ρ : ℝ} (hm : 0 < m) (hρ : m/2 < ρ) :
    let Φ (r : ℝ) := 1+m/(2*r)
    let R (r : ℝ) := r*(Φ r)^2
    let N := ((1-m/(2*ρ))/Φ ρ)^2
    0 < deriv R ρ ∧ (deriv R ρ)^2/N = (Φ ρ)^4 ∧ R ρ ^2/ρ^2 = (Φ ρ)^4 := by
  intro Φ R N
  have hr : 0 < ρ := by linarith
  have hp : 0 < Φ ρ := by dsimp [Φ]; positivity
  have ht : m/(2*ρ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : 0 < 1-m/(2*ρ) := by linarith
  have hphi : HasDerivAt Φ (-(m/2)/ρ^2) ρ := by
    have h := ((hasDerivAt_const ρ (m/2)).div (hasDerivAt_id' ρ) hr.ne').const_add 1
    convert h using 1
    · ext r; dsimp [Φ]; ring
    · simp
  have hR := (hasDerivAt_id' ρ).mul (hphi.pow 2)
  have he : deriv R ρ = (1-m/(2*ρ))*Φ ρ := by
    change deriv (fun r => r * Φ r^2) ρ = _
    rw [show deriv (fun r => r * Φ r^2) ρ = _ from hR.deriv]
    dsimp [Φ]; field_simp; ring
  rw [he]
  refine ⟨mul_pos hs hp,?_,?_⟩
  · have hn : 2*ρ-m ≠ 0 := by linarith
    dsimp only [N]; field_simp
  · dsimp only [R]; field_simp

end JSPPenrose.SchwarzschildGraph

