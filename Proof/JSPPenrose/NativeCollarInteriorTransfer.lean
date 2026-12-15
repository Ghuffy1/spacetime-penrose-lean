import JSPPenrose.NativeCollarConstraintIndependence

/-!
The whole native unit collar transfers to common time. The condition on
native time selects its actual closed interval, including both endpoints.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [Nonempty S]

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient correction : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

omit [T2Space M] [T2Space S] [Nonempty S] in
theorem native_unit_constraints_at
    (left right : ℝ) (hinterval : left < right)
    (point : S) (time : ℝ) (htime : time ∈ Icc left right) (hunit : time ∈ Icc (0 : ℝ) 1) :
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
    native.intrinsicEnergyDensity (point, ⟨time, htime⟩) = unit.intrinsicEnergyDensity (point, ⟨time, hunit⟩) ∧
      native.intrinsicMomentumNormSq (point, ⟨time, htime⟩) = unit.intrinsicMomentumNormSq (point, ⟨time, hunit⟩) := by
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
    point 0 (point, ⟨time, htime⟩) (mem_chart_source SurfacePoint point)
  have hone := factorFamily_constraint_coordinate_identity (left := (0 : ℝ)) (right := 1)
    surface data lapse coefficient correction family field hlapse hcoefficient hcorrection hfamily hfield hpositive
    point 0 (point, ⟨time, hunit⟩) (mem_chart_source SurfacePoint point)
  exact ⟨hnative.1.trans hone.1.symm, hnative.2.trans hone.2.symm⟩

omit [T2Space M] [T2Space S] in
theorem outward_constraints_eq_unit_native
    (left right : ℝ) (hinterval : left < right)
    (point : S × Icc left right) (hleft : left < point.2.val) (hright : point.2.val < right)
    (hunit : point.2.val * (-(lapse (point.1, 0))⁻¹) ∈ Icc (0 : ℝ) 1) :
    letI : Fact (left < right) := ⟨hinterval⟩
    letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
    let actual := outwardCompactInitialData surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive
    let native := compactInitialData (left := (0 : ℝ)) (right := 1) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    let nativePoint : S × Icc (0 : ℝ) 1 := (point.1, ⟨point.2.val * (-(lapse (point.1, 0))⁻¹), hunit⟩)
    actual.intrinsicEnergyDensity point = native.intrinsicEnergyDensity nativePoint ∧
      actual.intrinsicMomentumNormSq point = native.intrinsicMomentumNormSq nativePoint := by
  let : Fact (left < right) := ⟨hinterval⟩
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
  let weight : S → ℝ := fun point => -(lapse (point, 0))⁻¹
  have hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight :=
    (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
      (fun point => hpositive (point, 0))).neg)
  have hnonzero : ∀ point, weight point ≠ 0 :=
    fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0)))
  obtain ⟨radius, hradius, hcontained⟩ := exists_scaledProductCollar_container
    weight hweight hnonzero left right hinterval
  let : Fact (-radius < radius) := ⟨by linarith⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-radius) radius) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (-radius) radius) := compactHalfSpace_isManifold
  have htime : point.2.val * weight point.1 ∈ Icc (-radius) radius := by
    have h := hcontained point
    rw [scaledProductCollar_source] at h
    exact ⟨h.1.le, h.2.le⟩
  have hpointValue : NormalCollarData.compactMap
      (scaledProductCollar (nativeLeft := -radius) (nativeRight := radius) weight hweight hnonzero) point =
      (point.1, ⟨point.2.val * weight point.1, htime⟩) := by
    change (point.1, projIcc (-radius) radius (by linarith) (point.2.val * weight point.1)) = _
    rw [projIcc_of_mem (by linarith) htime]
  have htransfer := outward_constraint_densities (nativeLeft := -radius) (nativeRight := radius)
    surface data lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    hcontained point hleft hright
  dsimp only at htransfer
  erw [hpointValue] at htransfer
  have hnative := native_unit_constraints_at surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive (-radius) radius (by linarith)
    point.1 (point.2.val * weight point.1) htime hunit
  exact ⟨htransfer.1.trans hnative.1, htransfer.2.trans hnative.2⟩

omit [T2Space M] [T2Space S] in
theorem outward_signed_unit_strictDEC
    (sign : HorizonSign) (hpositiveLapse : ∀ point, 0 < lapse point)
    (left right : ℝ) (hinterval : left < right)
    (point : S × Icc left right) (hleft : left < point.2.val) (hright : point.2.val < right)
    (hbelow : point.2.val ≤ 0) (habove : -lapse (point.1, 0) ≤ point.2.val) (supply : ℝ) :
    letI : Fact (left < right) := ⟨hinterval⟩
    letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
    let native := compactInitialData (left := (0 : ℝ)) (right := 1) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    let actual := (outwardCompactInitialData surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive).affineSecondFundamental (-sign.factor) 0
    (∀ value : S × Icc (0 : ℝ) 1,
      supply ≤ native.intrinsicEnergyDensity value -
        Real.sqrt (native.intrinsicMomentumNormSq value)) →
      supply ≤ actual.intrinsicEnergyDensity point -
        Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  let : Fact (left < right) := ⟨hinterval⟩
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := compactHalfSpace_isManifold
  dsimp only
  intro hstrict
  have hunit : point.2.val * (-(lapse (point.1, 0))⁻¹) ∈ Icc (0 : ℝ) 1 := by
    have hnonnegative : 0 ≤ -point.2.val := neg_nonneg.mpr hbelow
    have hratio : 0 ≤ -point.2.val / lapse (point.1, 0) :=
      div_nonneg hnonnegative (hpositiveLapse _).le
    have hratioBound : -point.2.val / lapse (point.1, 0) ≤ 1 :=
      (div_le_one (hpositiveLapse _)).mpr (by linarith only [habove])
    simpa only [Set.mem_Icc, div_eq_mul_inv, neg_mul, mul_neg] using And.intro hratio hratioBound
  have h := outward_constraints_eq_unit_native surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive left right hinterval point hleft hright hunit
  rw [SmoothInitialData.signed_energy, SmoothInitialData.signed_momentum_norm_square, h.1, h.2]
  exact hstrict _

end

end JSPPenrose.ProductCollar
