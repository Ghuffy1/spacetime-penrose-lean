import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.SeamSmallMargin
import JSPPenrose.ContractionRegularity

/-!
Strict constraints on the compact zero leaf give one positive margin for
both actual data sets on a smaller closed time strip. The margin follows
from continuity of their intrinsic constraint densities.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {left right : ℝ} [hinterval : Fact (left < right)]

theorem exists_common_constraint_margin
    (hleft : left < 0) (hright : 0 < right) (supply : ℝ) (hgap : 0 < supply) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ first second : SmoothInitialData (S × Icc left right),
      (∀ point : S,
        supply ≤ first.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (first.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩))) →
      (∀ point : S,
        supply ≤ second.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (second.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩))) →
      ∃ radius : ℝ, 0 < radius ∧
        left < -radius ∧ radius < right ∧
        ∀ point : S × Icc left right, |compactTime point| ≤ radius →
          supply / 2 ≤ first.intrinsicEnergyDensity point - Real.sqrt (first.intrinsicMomentumNormSq point) ∧
          supply / 2 ≤ second.intrinsicEnergyDensity point - Real.sqrt (second.intrinsicMomentumNormSq point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  intro first second hfirst hsecond
  let firstMargin := fun point => first.intrinsicEnergyDensity point - Real.sqrt (first.intrinsicMomentumNormSq point)
  let secondMargin := fun point => second.intrinsicEnergyDensity point - Real.sqrt (second.intrinsicMomentumNormSq point)
  have hfirstContinuous : Continuous firstMargin := first.intrinsicEnergyDensity_smooth.continuous.sub
    (Real.continuous_sqrt.comp first.intrinsicMomentumNormSq_smooth.continuous)
  have hsecondContinuous : Continuous secondMargin := second.intrinsicEnergyDensity_smooth.continuous.sub
    (Real.continuous_sqrt.comp second.intrinsicMomentumNormSq_smooth.continuous)
  let parameterPoint (pair : ℝ × S) : S × Icc left right :=
    (pair.2, projIcc left right hinterval.out.le pair.1)
  have hparameterContinuous : Continuous parameterPoint := continuous_snd.prodMk
    (continuous_projIcc.comp continuous_fst)
  obtain ⟨firstRadius, hfirstRadius, hfirstUniform⟩ :=
    compact_continuous_margin_near_zero (fun pair => firstMargin (parameterPoint pair))
      (hfirstContinuous.comp hparameterContinuous) supply hgap (fun point => by
        change supply ≤ firstMargin (point, projIcc left right hinterval.out.le 0)
        rw [projIcc_of_mem hinterval.out.le ⟨hleft.le, hright.le⟩]
        exact hfirst point)
  obtain ⟨secondRadius, hsecondRadius, hsecondUniform⟩ :=
    compact_continuous_margin_near_zero (fun pair => secondMargin (parameterPoint pair))
      (hsecondContinuous.comp hparameterContinuous) supply hgap (fun point => by
        change supply ≤ secondMargin (point, projIcc left right hinterval.out.le 0)
        rw [projIcc_of_mem hinterval.out.le ⟨hleft.le, hright.le⟩]
        exact hsecond point)
  let radius := min (min firstRadius secondRadius) (min (-left) right) / 2
  have hminimum : 0 < min (min firstRadius secondRadius) (min (-left) right) :=
    lt_min (lt_min hfirstRadius hsecondRadius) (lt_min (neg_pos.mpr hleft) hright)
  have hradius : 0 < radius := div_pos hminimum (by norm_num)
  have hstrict : radius < min (min firstRadius secondRadius) (min (-left) right) := by
    dsimp only [radius]
    linarith
  have hfirstLess : radius < firstRadius := hstrict.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsecondLess : radius < secondRadius := hstrict.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hleftLess : radius < -left := hstrict.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrightLess : radius < right := hstrict.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨radius, hradius, by linarith, hrightLess, ?_⟩
  intro point hpoint
  have hfirstAt := hfirstUniform point.2.val (hpoint.trans_lt hfirstLess) point.1
  have hsecondAt := hsecondUniform point.2.val (hpoint.trans_lt hsecondLess) point.1
  have hprojected : parameterPoint (point.2.val, point.1) = point := by
    apply Prod.ext
    · rfl
    · exact projIcc_val hinterval.out.le point.2
  change supply / 2 < firstMargin (parameterPoint (point.2.val, point.1)) at hfirstAt
  change supply / 2 < secondMargin (parameterPoint (point.2.val, point.1)) at hsecondAt
  rw [hprojected] at hfirstAt hsecondAt
  exact ⟨hfirstAt.le, hsecondAt.le⟩

end

end JSPPenrose.NormalCollarData
