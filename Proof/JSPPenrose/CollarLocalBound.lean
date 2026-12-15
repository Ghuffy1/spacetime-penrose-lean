import JSPPenrose.RiemannianMapLipschitz

/-! A local differential bound controls distances near each point for maps between two different Riemannian manifolds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [EMetricSpace M] [EMetricSpace N]
  [ChartedSpace H M] [ChartedSpace G N] [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (fun point : M => TangentSpace I point)]
  [RiemannianBundle (fun point : N => TangentSpace J point)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]

omit [IsManifold I 1 M] [IsManifold J 1 N]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N] in
theorem local_length_change {map : M → N} {s : Set M}
    (hsmooth : ∀ p ∈ s, ContMDiffAt I J 1 map p)
    {constant : ℝ≥0} (hbound : ∀ point ∈ s, ‖mfderiv I J map point‖ₑ ≤ constant)
    {path : ℝ → M} (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path) (hin : MapsTo path (Icc (0:ℝ) 1) s) :
    pathELength J (map ∘ path) 0 1 ≤ constant * pathELength I path 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro parameter ht
  rw [mfderiv_comp parameter ((hsmooth _ (hin ht)).mdifferentiableAt one_ne_zero)
    (hpath.mdifferentiable (by simp) _)]
  change ‖mfderiv I J map (path parameter) (mfderiv 𝓘(ℝ, ℝ) I path parameter 1)‖ₑ ≤
    constant * ‖mfderiv 𝓘(ℝ, ℝ) I path parameter 1‖ₑ
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  exact hbound (path parameter) (hin ht)

omit [IsManifold I 1 M] [IsManifold J 1 N] in
theorem local_lipschitz_change {f : M → N} {s : Set M} {x : M}
    {constant : ℝ≥0} (hs : s ∈ 𝓝 x)
    (hf : ∀ y ∈ s, ContMDiffAt I J 1 f y)
    (hbound : ∀ y ∈ s, ‖mfderiv I J f y‖ₑ ≤ constant) :
    ∃ u ∈ 𝓝 x, LipschitzOnWith constant f u := by
  obtain ⟨δ, hδ, hδs⟩ := EMetric.mem_nhds_iff.mp hs
  obtain ⟨r, hrpos, hrδ⟩ := exists_between hδ
  lift r to ℝ≥0 using (hrδ.trans_le le_top).ne with r hr
  have hrpositive : (0 : ℝ≥0) < r := by exact_mod_cast hrpos
  let u := eball x ((r / 4 : ℝ≥0) : ℝ≥0∞)
  refine ⟨u, eball_mem_nhds x (by exact_mod_cast (div_pos hrpositive (by norm_num))), ?_⟩
  intro y hy z hz
  have hxy : edist x y < ((r / 4 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [u, mem_eball, edist_comm] using hy
  have hxz : edist x z < ((r / 4 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [u, mem_eball, edist_comm] using hz
  have hd : edist y z < ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    calc
      edist y z ≤ edist x y + edist x z := edist_triangle_left _ _ _
      _ < ((r / 4 : ℝ≥0) : ℝ≥0∞) + ((r / 4 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.add_lt_add hxy hxz
      _ = ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_add]
        congr 1
        ring
  let : NeBot (𝓝[>] (edist y z)) :=
    nhdsWithin_Ioi_neBot' ⟨((r / 2 : ℝ≥0) : ℝ≥0∞), hd⟩ le_rfl
  have hlim : Tendsto (fun b : ℝ≥0∞ => (constant : ℝ≥0∞) * b)
      (𝓝[>] (edist y z)) (𝓝 ((constant : ℝ≥0∞) * edist y z)) :=
    (ENNReal.continuous_const_mul (a := (constant : ℝ≥0∞)) ENNReal.coe_ne_top).tendsto
      (edist y z) |>.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hd)] with b hdb hbr
  have hdist : riemannianEDist I y z < b := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact Set.mem_Ioi.mp hdb
  obtain ⟨γ, hγy, hγz, hγ, hlength, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
  have hγs : MapsTo γ (Icc (0 : ℝ) 1) s := by
    intro t ht
    apply hδs
    change edist (γ t) x < δ
    rw [edist_comm]
    calc
      edist x (γ t) ≤ edist x y + edist y (γ t) := edist_triangle _ _ _
      _ ≤ edist x y + pathELength I γ 0 t := by
        gcongr
        rw [IsRiemannianManifold.out (I := I)]
        exact riemannianEDist_le_pathELength hγ.contMDiffOn hγy rfl ht.1
      _ ≤ edist x y + pathELength I γ 0 1 := by
        gcongr
        exact ht.2
      _ < ((r / 4 : ℝ≥0) : ℝ≥0∞) + ((r / 2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.add_lt_add hxy (hlength.trans hbr)
      _ ≤ (r : ℝ≥0∞) := by
        rw [← ENNReal.coe_add]
        have hreal : (r : ℝ) / 4 + (r : ℝ) / 2 ≤ r := by
          calc
            (r : ℝ) / 4 + (r : ℝ) / 2 = (3 / 4 : ℝ) * r := by ring
            _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) r.property
            _ = r := one_mul _
        exact_mod_cast hreal
      _ < δ := hrδ
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (f ∘ γ) (Icc (0 : ℝ) 1) :=
    (show ContMDiffOn I J 1 f s from fun p hp => (hf p hp).contMDiffWithinAt).comp
      hγ.contMDiffOn hγs
  rw [IsRiemannianManifold.out (I := J)]
  refine (riemannianEDist_le_pathELength hcomp (congrArg f hγy)
    (congrArg f hγz) zero_le_one).trans ?_
  exact (local_length_change hf hbound hγ hγs).trans (by gcongr)

end JSPPenrose.FixedProfileJet.ExhaustionData
