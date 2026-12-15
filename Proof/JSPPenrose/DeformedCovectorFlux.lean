import JSPPenrose.DeformedFluxCalculus

/-! Conversion from density-weighted coordinate divergence to the divergence of a covector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def covectorFlux (g : TensorField) (q : SpatialPoint → CartesianPoint) :=
  vectorFlux g (fun y => (g y)⁻¹ *ᵥ q y)

variable {g : TensorField} {v w : SpatialPoint → CartesianPoint} {x : SpatialPoint}

theorem D1.covector (hv : D1 v x) (hd : ContDiffAt ℝ 1 g x) (hp : (g x).PosDef) :
    D1 (covectorFlux g v) x := (hv.raised hd hp).flux hd hp

theorem covariant_div_congr (h : v =ᶠ[𝓝 x] w) :
    covectorDivergence g v x = covectorDivergence g w x := by
  have eq (i : SpatialIndex) : (fun y => v y i) =ᶠ[𝓝 x] (fun y => w y i) :=
    h.mono fun y hy => congrFun hy i
  unfold covectorDivergence
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold covectorDerivative partialDerivative
  rw [(eq j).fderiv_eq,h.self_of_nhds]

theorem covectorDivergence_loweredVector (base : TensorField)
    (vector : SpatialPoint → CartesianPoint) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hbase : ∀ first second, DifferentiableAt ℝ (fun other => base other first second) point)
    (hvector : ∀ output, DifferentiableAt ℝ (fun other => vector other output) point) :
    WarpedGraph.covectorDivergence base (WarpedGraph.tensorVectorCovector base vector) point =
      ∑ index, WarpedGraph.vectorDerivative base vector point index index := by
  unfold WarpedGraph.covectorDivergence
  simp_rw [WarpedGraph.covectorDerivative_loweredVector base vector hpositive hsymmetric hbase hvector]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ first, ∑ output, (∑ second, (base point)⁻¹ first second * base point second output) *
        WarpedGraph.vectorDerivative base vector point first output := by
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro output _
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      have hinverse := Matrix.nonsing_inv_mul (base point) (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')
      have hinverseEntry (first output : SpatialIndex) :
          (∑ second, (base point)⁻¹ first second * base point second output) =
            (1 : CovariantTensor) first output := by
        exact congrArg (fun matrix : CovariantTensor => matrix first output) hinverse
      simp_rw [hinverseEntry]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem div_covector (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i))
    (hd : ContDiffAt ℝ 1 g x) (hv : D1 v x) :
    div (covectorFlux g v) x = density g x * covectorDivergence g v x := by
  let u := fun y => (g y)⁻¹ *ᵥ v y
  have h := hp.self_of_nhds
  have hu : D1 u x := hv.raised hd h
  have eq : tensorVectorCovector g u =ᶠ[𝓝 x] v := hp.mono fun y hy => lower_inverse hy (v y)
  have id := covectorDivergence_loweredVector g u h hs (component_differentiable hd) hu
  rw [covariant_div_congr eq] at id
  rw [id]
  exact density_divergence g u hd h hu

theorem div_covector_scalar (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i))
    (hd : ContDiffAt ℝ 1 g x) (hv : D1 v x) {r : SpatialPoint → ℝ}
    (hr : DifferentiableAt ℝ r x) :
    div (fun y => r y • covectorFlux g v y) x =
      density g x * ((∑ i, partialDerivative i r x * ((g x)⁻¹ *ᵥ v x) i) +
        r x * covectorDivergence g v x) := by
  rw [div_smul hr (hv.covector hd hp.self_of_nhds),div_covector hp hs hd hv]
  simp only [covectorFlux,vectorFlux,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  ring

end JSPPenrose.Deformation
