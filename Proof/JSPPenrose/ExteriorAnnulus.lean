import JSPPenrose.ExteriorMax

/-! Maximum principle on a moving annulus. An upper bound continuous at the outer edge replaces differentiability there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def annulus (r R : ℝ) := {x : SpatialPoint | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}

theorem annulus_compact (r R : ℝ) : IsCompact (annulus r R) := by
  have eq : annulus r R = closedBall (0:SpatialPoint) R ∩ {x | r ≤ ‖x‖} := by
    ext x
    simp [annulus,and_comm]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem annulus_compare {r R : ℝ} {A : TensorField} {f g e : SpatialPoint → ℝ}
    (hc : ContinuousOn e (annulus r R))
    (hout : ∀ y ∈ annulus r R, ‖y‖ = R → e y = 0)
    (hi : ∀ y, ‖y‖ = r → ‖y‖ < R → f y ≤ g y)
    (hb : ∀ y, r ≤ ‖y‖ → ‖y‖ < R → f y - g y ≤ e y)
    (hs : ∀ y, r ≤ ‖y‖ → ‖y‖ < R → ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 2 g y)
    (hop : ∀ y, r < ‖y‖ → ‖y‖ < R → (A y).PosDef ∧ L A g y < L A f y)
    {x : SpatialPoint} (hx : r ≤ ‖x‖) (hx' : ‖x‖ < R) : f x ≤ g x := by
  by_contra! h
  let δ := (f x - g x)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr h)
  have hδ' : δ < f x - g x := half_lt_self (sub_pos.mpr h)
  let S := annulus r R ∩ e ⁻¹' Ici δ
  have hK := annulus_compact r R
  have hS : IsCompact S :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  have hmem : x ∈ S := ⟨⟨hx,hx'.le⟩,hδ'.le.trans (hb x hx hx')⟩
  have less (y) (hy : y ∈ S) : ‖y‖ < R := by
    refine hy.1.2.lt_of_ne fun eq => ?_
    exact hδ.not_ge ((show δ ≤ e y from hy.2).trans_eq (hout y hy.1 eq))
  have hcont : ContinuousOn (fun y => f y - g y) S := by
    intro y hy
    obtain ⟨hf,hg⟩ := hs y hy.1.1 (less _ hy)
    exact (hf.continuousAt.sub hg.continuousAt).continuousWithinAt
  obtain ⟨y,hy,hm⟩ := hS.exists_isMaxOn ⟨x,hmem⟩ hcont
  have up := less y hy
  have big : δ < f y - g y := hδ'.trans_le (hm hmem)
  have lo := hy.1.1.lt_of_ne fun eq => (sub_pos.mp (hδ.trans big)).not_ge (hi y eq.symm up)
  have nb : annulus r R ∈ 𝓝 y := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt lo,
      continuous_norm.continuousAt.eventually_lt_const up] with z hl hu
    exact ⟨hl.le,hu.le⟩
  have hv : ContinuousAt e y := hc.continuousAt nb
  have hloc : IsLocalMax (fun z => f z - g z) y :=
    hm.isLocalMax (inter_mem nb (hv (Ici_mem_nhds (big.trans_le (hb y lo.le up)))))
  obtain ⟨pa,lt⟩ := hop y lo up
  obtain ⟨hf,hg⟩ := hs y lo.le up
  exact lt.not_ge (L_max pa hf hg hloc)

end JSPPenrose.FixedProfileJet.Exterior
