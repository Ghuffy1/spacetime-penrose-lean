import JSPPenrose.ExteriorRayLimits

/-! A normalization of arbitrary second jets with compact range, including the residual weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def scaleJet (b : ℝ) (H : CovariantTensor) (v : CartesianPoint) := b + ‖H‖ + ‖v‖

theorem scale_pos {b : ℝ} (hb : 0 < b) (H : CovariantTensor) (v : CartesianPoint) :
    0 < scaleJet b H v := by unfold scaleJet; positivity

theorem norm_scale {b : ℝ} (hb : 0 < b) (H : CovariantTensor) (v : CartesianPoint) :
    let a := scaleJet b H v
    a⁻¹ * b + ‖a⁻¹ • H‖ + ‖a⁻¹ • v‖ = 1 := by
  intro a
  have ha : 0 < a := scale_pos hb _ _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),← mul_add,← mul_add]
  exact inv_mul_cancel₀ ha.ne'

theorem capture {u : ℕ → Fields} {x : ℕ → SpatialPoint} {b : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) {C : ℝ} (hz : ∀ i, |(u i).z (x i)| ≤ C) :
    let H := fun i => hess (u i).f (x i)
    let v := fun i => grad (u i).z (x i)
    let a := fun i => scaleJet (b i) (H i) (v i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (t e : ℝ) (T : CovariantTensor) (p : CartesianPoint),
      Tendsto (fun i => (u (φ i)).z (x (φ i))) atTop (𝓝 t) ∧
      Tendsto (fun i => (a (φ i))⁻¹ * b (φ i)) atTop (𝓝 e) ∧
      Tendsto (fun i => (a (φ i))⁻¹ • H (φ i)) atTop (𝓝 T) ∧
      Tendsto (fun i => (a (φ i))⁻¹ • v (φ i)) atTop (𝓝 p) ∧
      e + ‖T‖ + ‖p‖ = 1 := by
  intro H v a
  let Y := fun i => ((u i).z (x i),(a i)⁻¹ * b i,(a i)⁻¹ • H i,(a i)⁻¹ • v i)
  have one (i) : (a i)⁻¹ * b i + ‖(a i)⁻¹ • H i‖ + ‖(a i)⁻¹ • v i‖ = 1 :=
    norm_scale (hb i) _ _
  have mem (i) : Y i ∈ closedBall 0 (max C 1) := by
    have ha : 0 < a i := scale_pos (hb i) _ _
    have he := mul_pos (inv_pos.mpr ha) (hb i)
    have ht := norm_nonneg ((a i)⁻¹ • H i)
    have hv := norm_nonneg ((a i)⁻¹ • v i)
    simp only [Y,mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
      abs_of_pos he]
    refine ⟨(hz i).trans (le_max_left _ _),?_,?_,?_⟩ <;>
      exact le_trans (by linarith only [one i,he,ht,hv]) (le_max_right C 1)
  obtain ⟨⟨t,e,T,p⟩,_,φ,hφ,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq mem
  have ht := hy.fst_nhds
  have he := hy.snd_nhds.fst_nhds
  have hT := hy.snd_nhds.snd_nhds.fst_nhds
  have hp := hy.snd_nhds.snd_nhds.snd_nhds
  refine ⟨φ,hφ,t,e,T,p,ht,he,hT,hp,?_⟩
  exact tendsto_nhds_unique ((he.add hT.norm).add hp.norm)
    (tendsto_const_nhds.congr fun i => (one (φ i)).symm)

end JSPPenrose.FixedProfileJet.Exterior
