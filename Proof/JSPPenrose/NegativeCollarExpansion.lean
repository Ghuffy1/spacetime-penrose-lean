module

public import JSPPenrose.ActualCollarExpansion
public import JSPPenrose.SmoothUniformSign

/-!
A negative stability-operator value for a positive smooth normal speed
produces a common outward interval whose actual embedded slices have
strictly negative signed null expansion everywhere.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_negative_expansion_normal_family (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (hpositive : ∀ point, 0 < speed point) (sign : HorizonSign)
    (hmarginal : ∀ point, normal.nullExpansion sign point = 0)
    (hnegative : ∀ point, surface.surfaceDriftOperator data (normal.stabilityPotential sign)
      (normal.signedStabilityDrift sign) speed point < 0) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      ∃ radius > (0 : ℝ), ∃ collar : OpenPartialHomeomorph (ℝ × S) M,
      collar.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (∀ point, collar (0, point) = surface.map point) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target ∧
      collar.target ⊆ (𝓡∂ 3).interior M ∧
      (∀ point, data.unitGradient function (surface.map point) = normal.value point) ∧
      (∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => collar (parameter, point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) ∧
      (∀ ambient ∈ collar.target, mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0) ∧
      (∀ parameter, |parameter| < radius → ∀ point, function (collar (parameter, point)) = parameter) ∧
      (∀ parameter, |parameter| < radius →
        IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun point => collar (parameter, point))) ∧
      ∀ parameter, 0 < parameter → parameter < radius → ∀ point,
        data.levelMeanCurvature function (collar (parameter, point)) +
          sign.factor * data.levelTensorTrace function (collar (parameter, point)) < 0 := by
  obtain ⟨function, hfunction, _hcompact, outerRadius, houter, original, hsource,
      hzero, hforward, hinverse, hinteriorTarget, hregular, hlevel, hslices, hnormal, hvelocity, hvariation⟩ :=
    normal.exists_actual_collar_expansion_variation hinterior speed hspeed hpositive sign hmarginal
  let expansion : ℝ × S → ℝ := fun pair =>
    data.levelMeanCurvature function (original pair) +
      sign.factor * data.levelTensorTrace function (original pair)
  have hsmoothExpansion : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ expansion
      (Ioo (-outerRadius) outerRadius ×ˢ univ) := by
    intro pair hpair
    have hpairSource : pair ∈ original.source := by rwa [hsource]
    exact ((data.levelExpansion_smoothAt function hfunction sign
      (hregular _ (original.map_source hpairSource))).comp pair
        ((hforward pair hpairSource).contMDiffAt (original.open_source.mem_nhds hpairSource))).contMDiffWithinAt
  have hzeroExpansion (point : S) : expansion (0, point) = 0 := by
    change data.levelMeanCurvature function (original (0, point)) +
      sign.factor * data.levelTensorTrace function (original (0, point)) = 0
    rw [hzero]
    have hpointSource : ((0 : ℝ), point) ∈ original.source := by
      rw [hsource]
      exact ⟨⟨neg_lt_zero.mpr houter, houter⟩, mem_univ point⟩
    have hpointRegular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0 := by
      apply hregular
      rw [← hzero point]
      exact original.map_source hpointSource
    have hmean := normal.meanCurvature_eq_levelSet point (hfunction (surface.map point))
      hpointRegular (Eventually.of_forall hnormal)
    rw [← show normal.meanCurvature point = data.levelMeanCurvature function (surface.map point) from hmean]
    change normal.meanCurvature point + sign.factor *
      (data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
        data.secondFundamentalForm (surface.map point) (data.unitGradient function (surface.map point))
          (data.unitGradient function (surface.map point))) = 0
    rw [hnormal point]
    have hexpansion := normal.nullExpansion_eq_mean_add_tangentialTrace sign point
    rw [hmarginal point] at hexpansion
    change normal.meanCurvature point + sign.factor *
      (data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
        normal.normalTensorValue point) = 0
    rw [normal.initialTensor_trace_decomposition point]
    simpa only [add_sub_cancel_right] using hexpansion.symm
  obtain ⟨radius, hradius, hsmaller, hnegativeExpansion⟩ :=
    exists_uniform_negative_interval_of_smooth expansion outerRadius houter hsmoothExpansion
      hzeroExpansion (fun point => surface.surfaceDriftOperator data (normal.stabilityPotential sign)
        (normal.signedStabilityDrift sign) speed point) hvariation hnegative
  let domain : Set (ℝ × S) := Ioo (-radius) radius ×ˢ univ
  let collar := original.restrOpen domain (isOpen_Ioo.prod isOpen_univ)
  have hsubset : domain ⊆ original.source := by
    intro pair hpair
    rw [hsource]
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hsmaller) hpair.1.1,
      hpair.1.2.trans_le hsmaller⟩, hpair.2⟩
  have hnewSource : collar.source = domain := by
    change original.source ∩ domain = domain
    exact inter_eq_right.mpr hsubset
  refine ⟨function, hfunction, radius, hradius, collar, hnewSource, hzero,
    hforward.mono inter_subset_left, hinverse.mono (fun _ hmem => hmem.1),
    (fun ambient hmem => hinteriorTarget hmem.1), hnormal, hvelocity,
    (fun ambient hmem => hregular ambient hmem.1), ?_, ?_, hnegativeExpansion⟩
  · intro parameter hparameter
    exact hlevel parameter (hparameter.trans_le hsmaller)
  · intro parameter hparameter
    exact hslices parameter (hparameter.trans_le hsmaller)

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
