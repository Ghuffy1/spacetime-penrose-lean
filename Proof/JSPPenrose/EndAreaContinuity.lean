import JSPPenrose.EndComparisonCut

/-! Continuity of the smooth enclosing infimum under local metric convergence and a uniform lower metric bound. Sets of competitors need no regularity beyond their defining smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

variable [T2Space M] {ι : Type*} {l : Filter ι} {G : ι → SmoothInitialData M}

theorem fixed_cut_upper (T : SmoothClosedSurface M)
    {K : Set M} (hk : T.carrier ⊆ interior K) {c : ℝ} (hc : 1 < c)
    (hu : ∀ p ∈ K, ∀ v : SpatialTangent p, D.metric.inner p v v ≤ c * data.metric.inner p v v) :
    T.realArea D ≤ c^2 * T.realArea data := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine surface_real_change (F:=id) (S:=T) (T:=T) (L:=⟨c,hc0.le⟩) (U:=K)
    (by rw [image_id]) (fun _ _ => contMDiffAt_id) ?_
    (fun x hx => mem_interior_iff_mem_nhds.mp (hk hx))
  intro p hp v
  rw [mfderiv_id]
  change D.tangentNorm p v ≤ c * data.tangentNorm p v
  apply le_of_sq_le_sq _ (mul_nonneg hc0.le (data.tangentNorm_nonneg _ _))
  rw [mul_pow,D.tangentNorm_sq,data.tangentNorm_sq,sq]
  exact (hu p hp v).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc0.le hc.le)
    (data.metric_nonneg _ _))

theorem enclosure_area_upper
    (hl : ∀ c > (1:ℝ), ∀ K : Set M, IsCompact K → ∀ᶠ i in l,
      ∀ p ∈ K, ∀ v : SpatialTangent p, (G i).metric.inner p v v ≤ c * data.metric.inner p v v)
    {z : ℝ} (hz : data.minimumSmoothEnclosingArea < z) :
    ∀ᶠ i in l, (G i).minimumSmoothEnclosingArea < z := by
  obtain ⟨_,⟨T,hT,rfl⟩,ht⟩ := (csInf_lt_iff
    (enclosingAreas_bddBelow (admissible:=data.smoothEnclosingSurfaces)
      (area:=fun T => T.realArea data) (fun T _ => T.realArea_nonneg _))
    (data.smoothEnclosingSurfaces_nonempty.image _)).mp hz
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hk⟩ := exists_compact_superset T.isCompact
  have hc : Continuous (fun c : ℝ => c^2 * T.realArea data) := by fun_prop
  have hh : ∀ᶠ c in 𝓝 (1:ℝ), c^2 * T.realArea data < z :=
    hc.continuousAt.eventually_lt_const (by simpa using ht)
  obtain ⟨c,hc',hu⟩ := (eventually_mem_nhdsWithin.and
    (hh.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))).exists
  exact (hl c hc' K hK).mono fun i hi =>
    ((G i).minimumSmoothEnclosingArea_le T hT).trans_lt ((fixed_cut_upper T hk hc' hi).trans_lt hu)

variable [ConnectedSpace M]

theorem enclosure_area_continuity (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty)
    {b : ℝ} (hb : 0 < b)
    (hb' : ∀ᶠ i in l, ∀ p (v : SpatialTangent p), b * data.metric.inner p v v ≤
      (G i).metric.inner p v v)
    (hl : ∀ c > (1:ℝ), ∀ K : Set M, IsCompact K → ∀ᶠ i in l,
      ∀ p ∈ K, ∀ v : SpatialTangent p, data.metric.inner p v v ≤ c * (G i).metric.inner p v v)
    (hu : ∀ c > (1:ℝ), ∀ K : Set M, IsCompact K → ∀ᶠ i in l,
      ∀ p ∈ K, ∀ v : SpatialTangent p, (G i).metric.inner p v v ≤ c * data.metric.inner p v v) :
    Tendsto (fun i => (G i).minimumSmoothEnclosingArea) l (𝓝 data.minimumSmoothEnclosingArea) := by
  refine tendsto_order.mpr ⟨?_,fun _ hz => enclosure_area_upper hu hz⟩
  intro z hz
  have hc : Continuous (fun c : ℝ => c^2 * z) := by fun_prop
  have hh : ∀ᶠ c in 𝓝 (1:ℝ), c^2*z < data.minimumSmoothEnclosingArea :=
    hc.continuousAt.eventually_lt_const (by simpa using hz)
  obtain ⟨c,hc',hc''⟩ := (eventually_mem_nhdsWithin.and
    (hh.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))).exists
  have h1 : 1 < c := hc'
  obtain ⟨K,hK,h⟩ := protected_compact hd he hb h1
  filter_upwards [hb',hl c h1 K hK] with i hi hj
  exact lt_of_mul_lt_mul_left (hc''.trans_le (h _ hi hj)) (sq_nonneg _)

end JSPPenrose.FixedProfileJet.ExhaustionData
