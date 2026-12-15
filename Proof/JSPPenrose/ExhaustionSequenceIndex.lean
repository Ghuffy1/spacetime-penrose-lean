import JSPPenrose.ExhaustionTraceAtZero

/-! Joint continuity at the added endpoint of a uniformly convergent sequence on a fixed closed ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

local instance indexTopology : TopologicalSpace ℕ∞ := Preorder.topology ℕ∞
local instance indexOrder : OrderTopology ℕ∞ := ⟨rfl⟩


theorem index_isolated {i : ℕ∞} (hi : i ≠ ⊤) : 𝓝 i = pure i := by
  have e : Topology.IsOpenEmbedding ((↑) : ℕ → ℕ∞) := by
    have r : Set.range ((↑) : ℕ → ℕ∞) = Iio ⊤ := WithTop.range_coe
    exact ⟨Nat.strictMono_cast.isEmbedding_of_ordConnected (r ▸ ordConnected_Iio),r ▸ isOpen_Iio⟩
  rw [← ENat.natCast_toNat hi,← e.map_nhds_eq]
  simp

theorem index_tendsto : Tendsto ((↑) : ℕ → ℕ∞) atTop (𝓝 ⊤) := by
  simp_rw [nhds_top_order,lt_top_iff_ne_top,tendsto_iInf,tendsto_principal,ENat.forall_ne_top,mem_Ioi]
  intro n
  filter_upwards [eventually_gt_atTop n] with m hm
  exact ENat.natCast_lt_natCast.mpr hm

theorem joint_of_sequence {X E : Type*} [TopologicalSpace X] [MetricSpace E] {D : Set X}
    (u : ℕ∞ → X → E) (reg : ∀ i, ContinuousOn (u i) D)
    (lim : TendstoUniformlyOn (fun n : ℕ => u n) (u ⊤) atTop D) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ D) := by
  intro z hz
  have a : Tendsto Prod.fst (𝓝[univ ×ˢ D] z) (𝓝 z.1) := continuousAt_fst.continuousWithinAt
  have b : Tendsto Prod.snd (𝓝[univ ×ˢ D] z) (𝓝[D] z.2) :=
    tendsto_inf.mpr ⟨continuousAt_snd.continuousWithinAt,tendsto_principal.mpr
      (mem_of_superset self_mem_nhdsWithin (fun _ h => h.2))⟩
  by_cases hi : z.1 = ⊤
  · apply Metric.continuousWithinAt_iff'.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp lim (ε/2) (half_pos he))
    have ev : ∀ᶠ y in 𝓝[univ ×ˢ D] z, (N:ℕ∞) < y.1 :=
      a.eventually (lt_mem_nhds (hi.symm ▸ ENat.natCast_lt_top N))
    have cont := (reg ⊤ z.2 hz.2).tendsto.comp b
    filter_upwards [ev,Metric.tendsto_nhds.mp cont (ε/2) (half_pos he),self_mem_nhdsWithin] with y hy d h
    change dist (u y.1 y.2) (u z.1 z.2) < ε
    rw [hi]
    refine (dist_triangle _ (u ⊤ y.2) _).trans_lt (lt_of_lt_of_le (add_lt_add ?_ d) (add_halves ε).le)
    by_cases hj : y.1 = ⊤
    · rw [hj,dist_self]; exact half_pos he
    rw [dist_comm,← ENat.natCast_toNat hj]
    exact hN _ (ENat.natCast_lt_natCast.mp (by rwa [ENat.natCast_toNat hj])).le _ h.2
  have constant : ∀ᶠ y in 𝓝[univ ×ˢ D] z, y.1 = z.1 :=
    a.eventually (p := fun i => i = z.1) (by rw [index_isolated hi]; exact eventually_pure.mpr rfl)
  exact ((reg z.1 z.2 hz.2).tendsto.comp b).congr' (constant.mono fun y hy =>
    show u z.1 y.2 = u y.1 y.2 from by rw [hy])

end JSPPenrose.FixedProfileJet.ExhaustionData
