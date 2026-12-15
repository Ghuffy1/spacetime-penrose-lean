import JSPPenrose.GapNonlinearTransport

/-! Compact parameters for the exact transport on a coordinate neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


theorem self_dot (n : SpatialPoint) : n.ofLp ⬝ᵥ n.ofLp = ‖n‖^2 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] using
    real_inner_self_eq_norm_sq n

theorem symmetric_real (hg : G.PosDef) : Gᵀ = G := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hg.isHermitian.eq

def rowData (a₀ x : SpatialPoint) : CartesianPoint := (-4:ℝ) • (x-a₀).ofLp

def input (g : TensorField) (a₀ : SpatialPoint)
    (z : SpatialPoint × SpatialPoint × CovariantTensor) : TransportInput :=
  ((g z.1)⁻¹,g z.1,z.2.2,z.2.1.ofLp,rowData a₀ z.1)

theorem input_continuous (a₀ : SpatialPoint)
    (hg : ContinuousOn g A) (hi : ContinuousOn (fun x => (g x)⁻¹) A) (L : ℝ) :
    ContinuousOn (input g a₀) (A ×ˢ sphere 0 1 ×ˢ closedBall 0 L) := by
  have hLp : Continuous (fun z : SpatialPoint => z.ofLp) := by fun_prop
  have he : Continuous (rowData a₀) :=
    (continuous_const (y:=(-4:ℝ))).smul (hLp.comp (continuous_id.sub (continuous_const (y:=a₀))))
  have hm : MapsTo Prod.fst (A ×ˢ sphere (0:SpatialPoint) 1 ×ˢ closedBall (0:CovariantTensor) L) A :=
    fun _ hz => hz.1
  exact (hi.comp continuous_fst.continuousOn hm).prodMk
    ((hg.comp continuous_fst.continuousOn hm).prodMk
      ((continuous_snd.comp continuous_snd).continuousOn.prodMk
        ((hLp.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
          (he.comp continuous_fst).continuousOn)))


end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
