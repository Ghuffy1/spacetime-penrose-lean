/-
The path estimates use the chain-rule argument in mathlib's
Geometry/Manifold/Riemannian/Basic.lean.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in that dependency's LICENSE.
-/
module

public import JSPPenrose.IntrinsicVolume
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
Local Lipschitz estimates for smooth functions measured using the actual
Riemannian distance. The estimates apply to forward coordinate charts and
complement the inverse-chart estimate used to construct intrinsic volume.
-/

@[expose] public section

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal Manifold ContDiff Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

omit [IsManifold I 1 N] [IsRiemannianManifold I N] in
set_option backward.isDefEq.respectTransparency false in
/-- A bound on the differential controls the change along every contained smooth path. -/
theorem map_edist_le_pathELength {f : N → F} {s : Set N} {constant : ℝ≥0}
    (hf : ∀ x ∈ s, ContMDiffAt I 𝓘(ℝ, F) 1 f x)
    (hbound : ∀ x ∈ s, ‖mfderiv I 𝓘(ℝ, F) f x‖ₑ ≤ constant)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hγs : MapsTo γ (Icc (0 : ℝ) 1) s) :
    edist (f (γ 0)) (f (γ 1)) ≤ constant * pathELength I γ 0 1 := by
  have hfOn : ContMDiffOn I 𝓘(ℝ, F) 1 f s :=
    fun x hx => (hf x hx).contMDiffWithinAt
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (f ∘ γ) (Icc (0 : ℝ) 1) :=
    hfOn.comp hγ.contMDiffOn hγs
  calc
    edist (f (γ 0)) (f (γ 1)) = ‖(f ∘ γ) 1 - (f ∘ γ) 0‖ₑ := by
      rw [edist_comm, eDist_eq_eNorm_sub]
      rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (f ∘ γ) (Icc (0 : ℝ) 1) t‖ₑ := by
      apply eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
      rwa [← contMDiffOn_iff_contDiffOn]
    _ = ∫⁻ t in Icc (0 : ℝ) 1,
        ‖(mfderiv[Icc (0 : ℝ) 1] (f ∘ γ) t) 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, constant * ‖(mfderiv[Icc (0 : ℝ) 1] γ t) 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
      have hchain : mfderiv[Icc (0 : ℝ) 1] (f ∘ γ) t =
          (mfderiv I 𝓘(ℝ, F) f (γ t)) ∘L (mfderiv[Icc (0 : ℝ) 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (hf _ (hγs ht)).mdifferentiableAt one_ne_zero
        · exact hγ.mdifferentiable one_ne_zero |>.mdifferentiableOn _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      have hvalue : (mfderiv[Icc (0 : ℝ) 1] (f ∘ γ) t) 1 =
          (mfderiv I 𝓘(ℝ, F) f (γ t)) ((mfderiv[Icc (0 : ℝ) 1] γ t) 1) :=
        congrArg (fun L => L 1) hchain
      rw [hvalue]
      apply (ContinuousLinearMap.le_opENorm _ _).trans
      gcongr
      exact hbound _ (hγs ht)
    _ = constant * pathELength I γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

omit [IsManifold I 1 N] in
set_option backward.isDefEq.respectTransparency false in
/-- A differential bound on a neighborhood gives the same local Lipschitz bound. -/
theorem exists_lipschitzOn_of_bound {f : N → F} {s : Set N} {x : N}
    {constant : ℝ≥0} (hs : s ∈ 𝓝 x)
    (hf : ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ, F) 1 f y)
    (hbound : ∀ y ∈ s, ‖mfderiv I 𝓘(ℝ, F) f y‖ₑ ≤ constant) :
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
  have hchange := map_edist_le_pathELength hf hbound hγ hγs
  rw [hγy, hγz] at hchange
  exact hchange.trans (by gcongr)

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate chart is Lipschitz near its center for the Riemannian distance. -/
theorem extChart_lipschitzOn_nhds
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)] (x : N) :
    ∃ constant > (0 : ℝ≥0), ∃ u ∈ 𝓝 x,
      u ⊆ (extChartAt I x).source ∧ LipschitzOnWith constant (extChartAt I x) u := by
  obtain ⟨constant, hconstant, hbound⟩ := eventually_eNorm_mfderiv_extChartAt_lt I x
  let s := (extChartAt I x).source ∩
    {y | ‖mfderiv I 𝓘(ℝ, E) (extChartAt I x) y‖ₑ < constant}
  have hs : s ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds (I := I) x) hbound
  have hf : ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I x) y := by
    intro y hy
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy.1)
  obtain ⟨u, hu, hlip⟩ := exists_lipschitzOn_of_bound hs hf (fun y hy => hy.2.le)
  refine ⟨constant, hconstant, u ∩ (extChartAt I x).source,
    inter_mem hu (extChartAt_source_mem_nhds (I := I) x), inter_subset_right, ?_⟩
  exact hlip.mono inter_subset_left

set_option backward.isDefEq.respectTransparency false in
/-- Both directions of a chart are Lipschitz on a common neighborhood. -/
theorem extChart_bilipschitz_nhds
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)] (x : N) :
    ∃ forward > (0 : ℝ≥0), ∃ inverse > (0 : ℝ≥0), ∃ u ∈ 𝓝 x,
      u ⊆ (extChartAt I x).source ∧
      LipschitzOnWith forward (extChartAt I x) u ∧
      LipschitzOnWith inverse (extChartAt I x).symm ((extChartAt I x) '' u) := by
  obtain ⟨forward, hforward, u, hu, hsource, hforwardLip⟩ := extChart_lipschitzOn_nhds (I := I) x
  obtain ⟨inverse, hinverse, hbound⟩ :=
    eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨radius, hradius, hchart⟩ : ∃ radius > 0,
      ball (extChartAt I x x) radius ∩ range I ⊆ (extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < inverse} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hbound)
  let chartSet := ball (extChartAt I x x) radius ∩ range I
  have htarget : chartSet ⊆ (extChartAt I x).target := fun _ hy => (hchart hy).1
  have hinverseLip : LipschitzOnWith inverse (extChartAt I x).symm chartSet :=
    inverseChart_lipschitzOn (I := I) x ((convex_ball _ _).inter I.convex_range) htarget
      (fun _ hy => (hchart hy).2.le)
  have hpreimage : (extChartAt I x) ⁻¹' chartSet ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    change ball (extChartAt I x x) radius ∩ range I ∈ _
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hradius)
  refine ⟨forward, hforward, inverse, hinverse, u ∩ (extChartAt I x) ⁻¹' chartSet,
    inter_mem hu hpreimage, inter_subset_left.trans hsource,
    hforwardLip.mono inter_subset_left, hinverseLip.mono ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact hy.2

end

end JSPPenrose.RiemannianVolume
