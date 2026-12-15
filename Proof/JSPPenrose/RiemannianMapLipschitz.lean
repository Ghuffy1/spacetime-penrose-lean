module

public import JSPPenrose.RiemannianLipschitz

/-!
A uniform differential bound for a smooth map controls path length and the
Riemannian distance. Positive constants also cover points in distinct path
components, whose source distance may be infinite.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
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
theorem pathELength_map_le {map : M → N} (hsmooth : ContMDiff I J 1 map)
    {constant : ℝ≥0} (hbound : ∀ point, ‖mfderiv I J map point‖ₑ ≤ constant)
    {path : ℝ → M} (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path) :
    pathELength J (map ∘ path) 0 1 ≤ constant * pathELength I path 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro parameter _
  rw [mfderiv_comp parameter (hsmooth.mdifferentiable (by simp) _)
    (hpath.mdifferentiable (by simp) _)]
  change ‖mfderiv I J map (path parameter) (mfderiv 𝓘(ℝ, ℝ) I path parameter 1)‖ₑ ≤
    constant * ‖mfderiv 𝓘(ℝ, ℝ) I path parameter 1‖ₑ
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  exact hbound (path parameter)

omit [IsManifold I 1 M] [IsManifold J 1 N] in
theorem lipschitzWith_of_differential_bound {map : M → N}
    (hsmooth : ContMDiff I J 1 map) {constant : ℝ≥0} (hconstant : 0 < constant)
    (hbound : ∀ point, ‖mfderiv I J map point‖ₑ ≤ constant) :
    LipschitzWith constant map := by
  intro first second
  by_cases htop : edist first second = ⊤
  · have hnonzero : (constant : ℝ≥0∞) ≠ 0 := by exact_mod_cast hconstant.ne'
    simp only [htop, ENNReal.mul_top hnonzero, le_top]
  · let : NeBot (𝓝[>] (edist first second)) :=
      nhdsWithin_Ioi_neBot' ⟨⊤, lt_top_iff_ne_top.mpr htop⟩ le_rfl
    have hlimit : Tendsto (fun upper : ℝ≥0∞ => (constant : ℝ≥0∞) * upper)
        (𝓝[>] (edist first second)) (𝓝 ((constant : ℝ≥0∞) * edist first second)) :=
      (ENNReal.continuous_const_mul (a := (constant : ℝ≥0∞)) ENNReal.coe_ne_top).tendsto
        (edist first second) |>.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with upper hupper
    have hdistance : riemannianEDist I first second < upper := by
      rw [← IsRiemannianManifold.out (I := I)]
      exact hupper
    obtain ⟨path, hfirst, hsecond, hpath, hlength, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hdistance zero_lt_one
    calc
      edist (map first) (map second) = riemannianEDist J (map first) (map second) :=
        IsRiemannianManifold.out _ _
      _ ≤ pathELength J (map ∘ path) 0 1 :=
        riemannianEDist_le_pathELength (hsmooth.comp hpath).contMDiffOn
          (by simp only [Function.comp_apply, hfirst])
          (by simp only [Function.comp_apply, hsecond]) zero_le_one
      _ ≤ constant * pathELength I path 0 1 := pathELength_map_le hsmooth hbound hpath
      _ ≤ constant * upper := by gcongr

end

end JSPPenrose.RiemannianVolume
