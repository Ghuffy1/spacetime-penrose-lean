module

public import JSPPenrose.ParameterDerivative
public import JSPPenrose.UniformSignedVariation

/-!
A jointly smooth scalar family on a compact surface with strictly
negative initial time derivative is uniformly negative at all small
positive times. The actual parameter derivative supplies every needed
one-variable derivative and its joint continuity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_uniform_negative_interval_of_smooth (function : ℝ × S → ℝ)
    (radius : ℝ) (hradius : 0 < radius)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      function (Ioo (-radius) radius ×ˢ univ))
    (hzero : ∀ point, function (0, point) = 0)
    (initialDerivative : S → ℝ)
    (hderivative : ∀ point, HasDerivAt (fun time => function (time, point)) (initialDerivative point) 0)
    (hnegative : ∀ point, initialDerivative point < 0) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      ∀ parameter, 0 < parameter → parameter < innerRadius → ∀ point, function (parameter, point) < 0 := by
  let domain : Set (ℝ × S) := Ioo (-radius) radius ×ˢ univ
  have hopen : IsOpen domain := isOpen_Ioo.prod isOpen_univ
  have hsource (parameter : ℝ) (hparameter : |parameter| < radius) (point : S) :
      (parameter, point) ∈ domain := ⟨abs_lt.mp hparameter, mem_univ point⟩
  have hparameterSmooth := parameterDerivative_smoothOn function domain hopen hsmooth
  have hactual (parameter : ℝ) (hparameter : |parameter| < radius) (point : S) :
      HasDerivAt (fun time => function (time, point)) (parameterDerivative function (parameter, point)) parameter :=
    parameterDerivative_hasDerivAt function (parameter, point)
      (((hsmooth (parameter, point) (hsource parameter hparameter point)).contMDiffAt
        (hopen.mem_nhds (hsource parameter hparameter point))).mdifferentiableAt (by simp))
  apply exists_uniform_negative_interval function (parameterDerivative function) radius hradius
  · intro point
    exact ((hparameterSmooth (0, point) (hsource 0 (by simpa using hradius) point)).contMDiffAt
      (hopen.mem_nhds (hsource 0 (by simpa using hradius) point))).continuousAt
  · exact hactual
  · exact hzero
  · intro point
    have hequal := (hactual 0 (by simpa using hradius) point).unique (hderivative point)
    rw [hequal]
    exact hnegative point

end

end JSPPenrose
