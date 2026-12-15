import JSPPenrose.TraceProjection
import JSPPenrose.ExteriorRayLimits

/-! Continuity of the tangential projection and of the signed expansion at a nonzero test covector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem square_continuous :
    Continuous (fun p : CovariantTensor × CartesianPoint => covSquare p.1 p.2) := by
  simp only [covSquare,mulVec,dotProduct]
  fun_prop

theorem outer_continuous :
    Continuous (fun p : CovariantTensor × CartesianPoint =>
      vecMulVec (p.1 *ᵥ p.2) (p.1 *ᵥ p.2)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [vecMulVec_apply,mulVec,dotProduct]
  fun_prop

theorem contraction_continuous :
    Continuous (fun p : CovariantTensor × CovariantTensor => tensorTrace p.1 p.2) := by
  unfold tensorTrace
  fun_prop

variable {ι : Type*} {l : Filter ι} {G K H : ι → CovariantTensor} {v : ι → CartesianPoint}
  {e b : ι → ℝ} {g k h : CovariantTensor} {w : CartesianPoint}

attribute [local irreducible] covSquare tangentialValue

theorem root_inverse_limit (hg : Tendsto G l (𝓝 g)) (hv : Tendsto v l (𝓝 w))
    (hb : Tendsto b l (𝓝 0)) (h : 0 < covSquare g w) :
    Tendsto (fun i => (Real.sqrt (covSquare (G i) (v i) + b i))⁻¹)
      l (𝓝 (Real.sqrt (covSquare g w + 0))⁻¹) := by
  have hs : Tendsto (fun i => covSquare (G i) (v i)) l (𝓝 (covSquare g w)) :=
    (square_continuous.tendsto (g,w)).comp (hg.prodMk_nhds hv)
  exact (hs.add hb).sqrt.inv₀ (Real.sqrt_pos.mpr (by simpa only [add_zero] using h)).ne'

theorem tangential_limit (hg : Tendsto G l (𝓝 g)) (hv : Tendsto v l (𝓝 w))
    (hk : Tendsto K l (𝓝 k)) (hh : Tendsto H l (𝓝 h))
    (he : Tendsto e l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hp : 0 < covSquare g w) :
    Tendsto (fun i => tangentialValue (G i) (K i) (v i) (H i) (e i) (b i))
      l (𝓝 (tangentialValue g k w h 0 0)) := by
  have hs : Tendsto (fun i => covSquare (G i) (v i)) l (𝓝 (covSquare g w)) :=
    (square_continuous.tendsto (g,w)).comp (hg.prodMk_nhds hv)
  have hvv := (outer_continuous.tendsto (g,w)).comp (hg.prodMk_nhds hv)
  have ha : Tendsto (fun i => tangentMatrix (G i) (v i) (e i)) l (𝓝 (tangentMatrix g w 0)) :=
    hg.sub (((hs.add he).inv₀ (by simpa only [add_zero] using hp.ne')).smul hvv)
  have h₁ := (contraction_continuous.tendsto (tangentMatrix g w 0,k)).comp (ha.prodMk_nhds hk)
  have h₂ := (contraction_continuous.tendsto (tangentMatrix g w 0,h)).comp (ha.prodMk_nhds hh)
  unfold tangentialValue
  exact h₁.add ((root_inverse_limit hg hv hb hp).mul h₂)

end JSPPenrose.FixedProfileJet.Exterior
