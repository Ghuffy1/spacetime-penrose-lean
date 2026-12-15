import JSPPenrose.ParametricCompactConstraints
import JSPPenrose.OutwardCollarConstraintTransfer
import JSPPenrose.SignedInitialDataDEC

/-!
The native constraint densities at the zero leaf do not depend on the
chosen surrounding compact interval. Both are evaluated by the same
actual coordinate fields, including at an endpoint of that interval.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

theorem native_zero_constraints_independent_of_interval
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    (left right : ℝ) (hinterval : left < right) (hleft : left ≤ 0) (hright : 0 ≤ right)
    (point : S) :
    letI : Fact (left < right) := ⟨hinterval⟩
    letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
    let native := compactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive
    let unit := compactInitialData (left := (0 : ℝ)) (right := 1) surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive
    native.intrinsicEnergyDensity (point, ⟨0, hleft, hright⟩) =
        unit.intrinsicEnergyDensity (point, ⟨0, by norm_num⟩) ∧
      native.intrinsicMomentumNormSq (point, ⟨0, hleft, hright⟩) =
        unit.intrinsicMomentumNormSq (point, ⟨0, by norm_num⟩) := by
  let : Fact (left < right) := ⟨hinterval⟩
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
  let family : ℝ → S × ℝ → ℝ := fun _ => factor
  have hfamily : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry family) :=
    hfactor.comp contMDiff_snd
  have hnative := factorFamily_constraint_coordinate_identity (left := left) (right := right)
    surface data lapse coefficient correction family field hlapse hcoefficient hcorrection hfamily hfield hpositive
    point 0 (point, ⟨0, hleft, hright⟩) (mem_chart_source SurfacePoint point)
  have hunit := factorFamily_constraint_coordinate_identity (left := (0 : ℝ)) (right := 1)
    surface data lapse coefficient correction family field hlapse hcoefficient hcorrection hfamily hfield hpositive
    point 0 (point, ⟨0, by norm_num⟩) (mem_chart_source SurfacePoint point)
  exact ⟨hnative.1.trans hunit.1.symm, hnative.2.trans hunit.2.symm⟩

theorem outward_zero_constraints_eq_unit_native [T2Space M] [T2Space S] [Nonempty S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    (left right : ℝ) (hinterval : left < right) (hleft : left < 0) (hright : 0 < right)
    (point : S) :
    letI : Fact (left < right) := ⟨hinterval⟩
    letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
    let actual := outwardCompactInitialData (left := left) (right := right) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    let native := compactInitialData (left := (0 : ℝ)) (right := 1) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    actual.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) =
        native.intrinsicEnergyDensity (point, ⟨0, by norm_num⟩) ∧
      actual.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩) =
        native.intrinsicMomentumNormSq (point, ⟨0, by norm_num⟩) := by
  let : Fact (left < right) := ⟨hinterval⟩
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
  obtain ⟨radius, hradius, htransfer⟩ := outward_zero_constraint_densities surface data
    lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive hleft hright
  let : Fact (-radius < radius) := ⟨by linarith⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-radius) radius) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (-radius) radius) := compactHalfSpace_isManifold
  have hnative := native_zero_constraints_independent_of_interval surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive (-radius) radius (by linarith)
    (by linarith) hradius.le point
  exact ⟨(htransfer point).1.trans hnative.1, (htransfer point).2.trans hnative.2⟩

theorem outward_signed_zero_strictDEC [T2Space M] [T2Space S] [Nonempty S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (sign : HorizonSign)
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    (left right : ℝ) (hinterval : left < right) (hleft : left < 0) (hright : 0 < right) (supply : ℝ) :
    letI : Fact (left < right) := ⟨hinterval⟩
    letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
    let native := compactInitialData (left := (0 : ℝ)) (right := 1) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    let actual := (outwardCompactInitialData (left := left) (right := right) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive).affineSecondFundamental (-sign.factor) 0
    (∀ point : S, supply ≤ native.intrinsicEnergyDensity (point, ⟨0, by norm_num⟩) -
        Real.sqrt (native.intrinsicMomentumNormSq (point, ⟨0, by norm_num⟩))) →
    ∀ point : S, supply ≤ actual.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (actual.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩)) := by
  let : Fact (left < right) := ⟨hinterval⟩
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
  dsimp only
  intro hnative point
  rw [SmoothInitialData.signed_momentum_norm_square, SmoothInitialData.signed_energy]
  have h := outward_zero_constraints_eq_unit_native surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive left right hinterval hleft hright point
  rw [h.1, h.2]
  exact hnative point

end

end JSPPenrose.ProductCollar
