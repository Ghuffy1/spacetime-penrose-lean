import JSPPenrose.DeformationTotalFlux
import JSPPenrose.ConformalChartCurvature

/-! Local curvature identity. The divergence and quadratic expressions here are written geometrically and have no singular factors at zero slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def quadraticForm (g B : TensorField) (l f t F : SpatialPoint → ℝ) (p : ℝ)
    (x : SpatialPoint) : ℝ :=
  defect (g x) (B x) / 2 + 2 * mixed g (traceReverse g B) (slope g l f) t x +
    4 * (p+1) * gradientPairing (metric g l f) t t x +
    F x * (tensorTrace g B x + 2 * along (slope g l f) t x)

variable {g T K : TensorField} {l f t F : SpatialPoint → ℝ} {x : SpatialPoint}

theorem trace_sub (g K T : TensorField) (x : SpatialPoint) :
    tensorTrace g (K-T) x = tensorTrace g K x - tensorTrace g T x :=
  contract_sub _ _ _

theorem reverse_sub (g K T : TensorField) :
    traceReverse g (K-T) = traceReverse g K - traceReverse g T := by
  funext y
  ext i j
  simp only [traceReverse,trace_sub,Pi.sub_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem mixed_sub (g K T : TensorField) (s : SpatialPoint → CartesianPoint)
    (t : SpatialPoint → ℝ) (x : SpatialPoint) :
    mixed g (K-T) s t x = mixed g K s t x - mixed g T s t x := by
  simp only [mixed,Pi.sub_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem geometric_curvature (ha : ∀ᶠ y in 𝓝 x, Patch g l f t y) :
    let A := auxiliaryTensor g l f
    let G := metric g l f
    Real.exp (4*t x) * coordinateScalarCurvature (rescale G t) x =
      coordinateScalarCurvature g x - defect (g x) (A x) +
      2 * momentum g A (slope g l f) x -
      8 * coordinateLaplacian G t x - 8 * gradientPairing G t t x := by
  intro A G
  have a := ha.self_of_nhds
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ha
  have u : ∀ y ∈ U, Patch g l f t y := fun _ hy => hU hy
  have hreg : ∀ᶠ y in 𝓝 x, CoordinateConformal.Regular G t y := ha.mono fun y h =>
    ⟨metric_posDef _ _ _ h.positive,h.graph,h.height⟩
  have hc : coordinateScalarCurvature G x =
      coordinateScalarCurvature g x - defect (g x) (A x) +
        2 * momentum g A (slope g l f) x := by
    have h := scalarCurvature_identity g l f ho hx (fun _ hy => (u _ hy).positive)
      a.symm (fun _ hy => (u _ hy).base) (fun _ hy => (u _ hy).lapse) (fun _ hy => (u _ hy).field)
    apply h.trans
    have eq : (∑ i, (l x / weight g l f x * coordinateGradient g f x i) *
        momentumDensity g A x i) = momentum g A (slope g l f) x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    rfl
  rw [CoordinateConformal.curvature hreg a.graph_symm,hc]

theorem geometric_identity (ha : ∀ᶠ y in 𝓝 x, Patch g l f t y)
    (dk : ContDiffAt ℝ 1 K x) (sk : (K x).IsSymm) (dF : DifferentiableAt ℝ F x)
    (p : ℝ) (hp : ∀ i, partialDerivative i l x = l x * p * partialDerivative i t x) :
    let A := auxiliaryTensor g l f
    let s := slope g l f
    let G := metric g l f
    charge g l f t x * (Real.exp (4*t x) * coordinateScalarCurvature (rescale G t) x / 2) +
      div (totalFlux g K l f t F) x = charge g l f t x *
        (energyDensity g K x + momentum g K s x + quadraticForm g (K-A) l f t F p x +
          along s F x - F x * tensorTrace g K x) := by
  intro A s G
  have a := ha.self_of_nhds
  have pol : defect (g x) ((K-A) x) = defect (g x) (K x) + defect (g x) (A x) -
      2 * pairing (g x) (traceReverse g K x) (A x) := polarization a.positive _ _
  have en : energyDensity g K x = (coordinateScalarCurvature g x - defect (g x) (K x)) / 2 := by
    change (_ + tensorTrace g K x ^ 2 - tensorNormSq g K x) / 2 =
      (_ - (tensorNormSq g K x - tensorTrace g K x ^ 2)) / 2
    ring
  rw [geometric_curvature ha,a.div_total dk sk dF p hp,en]
  unfold quadraticForm
  rw [pol,reverse_sub,mixed_sub,trace_sub]
  dsimp only [A,G,s]
  ring

end JSPPenrose.Deformation
