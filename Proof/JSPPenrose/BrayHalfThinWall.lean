import JSPPenrose.BrayHalfThinLevel

/-! Each side of the thin neighborhood is a classical wall. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open FixedProfileJet FixedProfileJet.ExhaustionData TopologicalSpace
variable {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

variable {u f : M → ℝ} {p : M} {A C W K L : Set M} {t δ ε : ℝ}
open SmoothInitialData


theorem MinimalLevel.thin [T2Space M] (h : MinimalLevel D A f)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hW : IsOpen W) (ha : A ⊆ W) (hδ : 0 < δ) :
    ∃ K : Set M, IsCompact K ∧ A ⊆ interior K ∧ K ⊆ W ∧ Thin D K δ := by
  obtain ⟨U,ho,hu,hw,hc,hgood,t,ht,ht'⟩ := h.level hW ha hδ
  let K := closure U ∩ {p | |f p| ≤ t}
  have hk : IsCompact K := hc.inter_right (isClosed_le h.smooth.continuous.abs continuous_const)
  have int (x) (hx : x ∈ U) (hy : |f x| < t) : x ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.mem_nhds hx,h.smooth.continuous.abs.continuousAt.eventually_lt_const hy]
      with y hyn hy'
    exact ⟨subset_closure hyn,hy'.le⟩
  refine ⟨K,hk,fun p hp => int p (hu hp) (by rwa [h.zero p hp,abs_zero]),
    inter_subset_left.trans hw,?_⟩
  intro p hp
  have hK := hk.isClosed.frontier_subset hp
  have hx := ht' hK
  have he : |f p| = t := (show |f p| ≤ t from hK.2).eq_of_not_lt fun hn => hp.2 (int p hx hn)
  obtain ⟨hr,hm,_⟩ := hgood p hK.1
  have hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p := (h.smooth p).of_le (by simp)
  have aux (g : M → ℝ) (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p)
      (hr' : mvfderiv (I := 𝓡∂ 3) g p ≠ 0) (hm' : D.levelMeanCurvature g p ≤ δ)
      (hg' : ∀ᶠ q in 𝓝 p, |f q| = g q) :
      ∃ g : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p ∧ mvfderiv (I:=𝓡∂ 3) g p ≠ 0 ∧
        (∀ᶠ q in 𝓝 p, g q ≤ g p → q ∈ K) ∧ (∀ᶠ q in 𝓝 p, g q < g p → q ∈ interior K) ∧
        D.levelMeanCurvature g p ≤ δ := by
    refine ⟨g,hg,hr',?_,?_,hm'⟩
    · filter_upwards [ho.mem_nhds hx,hg'] with y hy hy' hy''
      exact ⟨subset_closure hy,hy'.trans_le (hy''.trans_eq (hg'.self_of_nhds.symm.trans he))⟩
    filter_upwards [ho.mem_nhds hx,hg'] with y hy hy' hy''
    exact int y hy (hy'.trans_lt (hy''.trans_eq (hg'.self_of_nhds.symm.trans he)))
  rcases lt_or_gt_of_ne (abs_pos.mp (he.trans_gt ht)) with hp'|hp'
  · have hn := reverse_level D 0 (hi p) hf
    simp only [zero_mul,neg_zero,add_zero] at hn
    refine aux (-f) hf.neg (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hr) ?_ ?_
    · rw [hn]
      exact (neg_le_abs _).trans hm.le
    exact (h.smooth.continuous.continuousAt.eventually_lt_const hp').mono
      (fun _ hy => abs_of_neg hy)
  exact aux f hf hr ((le_abs_self _).trans hm.le)
    ((h.smooth.continuous.continuousAt.eventually_const_lt hp').mono (fun _ hy => abs_of_pos hy))

end JSPPenrose.BrayHalf.Surf
