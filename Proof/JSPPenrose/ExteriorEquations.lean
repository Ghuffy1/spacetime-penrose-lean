import JSPPenrose.ExteriorSource
import JSPPenrose.CompactNondivergenceCalculus

/-! Coordinate form used for end comparisons. Both scalar equations are expressed in the same nondivergence operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def grad (f : SpatialPoint → ℝ) (x : SpatialPoint) : CartesianPoint :=
  fun i => partialD i f x

def hess (f : SpatialPoint → ℝ) : TensorField :=
  fun x i j => partialD i (partialD j f) x

def L (A : TensorField) (f : SpatialPoint → ℝ) (x : SpatialPoint) :=
  ∑ i, ∑ j, A x i j * hess f x i j

def pair (A : CovariantTensor) (p v : CartesianPoint) :=
  ∑ i, ∑ j, A i j * p i * v j

def gamma (g : TensorField) (x : SpatialPoint) (k i j : SpatialIndex) :=
  coordinateChristoffel g x k i j

def connection (A g : TensorField) (x : SpatialPoint) (k : SpatialIndex) :=
  ∑ i, ∑ j, A x i j * gamma g x k i j

theorem L_eq (A : TensorField) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    L A f x = -principalValue A f x := (neg_neg _).symm

theorem L_covariant (A g : TensorField) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    (∑ i, ∑ j, A x i j * coordinateHessian g f x i j) =
      L A f x - ∑ k, connection A g x k * grad f x k := by
  simp only [coordinateHessian,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg₂ (·-·) rfl ?_
  simp only [connection,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun k i =>
    ∑ j, A x i j * gamma g x k i j * grad f x k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).symm

structure Fields where
  g : TensorField
  f : SpatialPoint → ℝ
  z : SpatialPoint → ℝ
  q : SpatialPoint → ℝ
  r : SpatialPoint → ℝ

variable (D : Parameters) (U : Fields)

def Fields.state := mkState U.g U.f U.z

def Fields.jet (x : SpatialPoint) :=
  full (U.state x) (grad U.z x) (coordinateHessian U.g U.f x)

def Parameters.A : TensorField := mat D.n D.hn ∘ U.state
def Parameters.B : TensorField := fluxMat D.n D.hn ∘ U.state
def Parameters.c (x : SpatialPoint) := D.τ * mass D.n D.hn (U.state x)

def Parameters.firstRhs (x : SpatialPoint) :=
  D.c U x * U.f x + ∑ i, connection (D.A U) U.g x i * partialD i U.f x

def Parameters.secondRhs (x : SpatialPoint) :=
  D.source (U.state x) (grad U.z x) (coordinateHessian U.g U.f x) (U.q x) (U.r x)

structure Parameters.Solves (x : SpatialPoint) : Prop where
  metric : ContDiffAt ℝ ∞ U.g x
  positive : (U.g x).PosDef
  first : ContDiffAt ℝ 3 U.f x
  second : ContDiffAt ℝ 2 U.z x
  trace : L (D.A U) U.f =ᶠ[𝓝 x] D.firstRhs U
  divergence : spatialDivergence (coordinateFlux (D.B U) U.z) x = D.secondRhs U x

theorem Parameters.first_eq {x : SpatialPoint}
    (h : traceValue (U.g x)⁻¹ 0 D.n D.hn (U.jet x) = D.τ * U.f x) :
    L (D.A U) U.f x = D.firstRhs U x := by
  rw [traceValue_zeroTensor_contraction] at h
  let w := D.weight (U.state x)
  have hp : 0 < w := (EndBarrier.flux_range _ D.n D.hn _).1
  change w * (∑ i, ∑ j, D.A U x i j * coordinateHessian U.g U.f x i j) = _ at h
  rw [L_covariant] at h
  change _ = D.τ * w⁻¹ * U.f x + ∑ k, connection (D.A U) U.g x k * grad U.f x k
  field_simp
  linarith only [h]

end JSPPenrose.FixedProfileJet.Exterior
