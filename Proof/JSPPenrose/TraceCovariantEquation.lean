import JSPPenrose.TraceReparametrize
import JSPPenrose.TraceProjectionScale

/-! The first scalar equation as a covariant Hessian trace, retaining the full background tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def traceJet (g : TensorField) (f z : SpatialPoint → ℝ) (x : SpatialPoint) : Input :=
  (z x,grad z x,grad f x,coordinateHessian g f x)

def traceMatrix (g : TensorField) (f z : SpatialPoint → ℝ) (n : ℝ) (hn : 0 < n)
    (x : SpatialPoint) :=
  tracePrincipal (g x)⁻¹ n hn (traceJet g f z x)

theorem trace_split (m K : CovariantTensor) (n : ℝ) (hn : 0 < n) (j : Input) :
    traceValue m K n hn j =
      tensorTrace (tracePrincipal m n hn j) K +
        fluxWeight m n hn j * tensorTrace (tracePrincipal m n hn j) j.2.2.2 := by
  simp only [traceValue,tensorTrace,tensorPairing,tracePrincipal,sumTensor,Matrix.add_apply,
    Matrix.smul_apply,Matrix.sub_apply,vecMulVec_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem trace_covar (g K : TensorField) (f z : SpatialPoint → ℝ)
    (n : ℝ) (hn : 0 < n) (x : SpatialPoint) :
    let j := traceJet g f z x
    let A := traceMatrix g f z n hn
    traceValue (g x)⁻¹ (K x) n hn j =
      tensorTrace (A x) (K x) + fluxWeight (g x)⁻¹ n hn j * covL A g f x := by
  intro j A
  rw [covL_eq,trace_split]
  rfl

structure TraceAt (g K : TensorField) (f z : SpatialPoint → ℝ)
    (n τ : ℝ) (hn : 0 < n) (x : SpatialPoint) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  positive : (g x).PosDef
  equation : traceValue (g x)⁻¹ (K x) n hn (traceJet g f z x) = τ * f x

theorem trace_sign (A K : CovariantTensor) (s : ℝ) :
    tensorTrace A (s • K) = s * tensorTrace A K := by
  simp only [tensorTrace,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end JSPPenrose.FixedProfileJet.Exterior
