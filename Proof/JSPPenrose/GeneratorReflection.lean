import JSPPenrose.SheetVolume
import JSPPenrose.SheetGradient

/-! Pulling back smooth generators preserves their energy norm. The induced isometry acts on the completed space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

variable [T2Space M]
local instance mirrorGenMeas : MeasurableSpace M := borel M
local instance mirrorGenBorel : BorelSpace M := ⟨rfl⟩
open OuterAtlas

open ManifoldMixedGraph IntrinsicH1
variable {U : Set M} (hc : IsCompact (closure U)) (hu : R.map ⁻¹' U = U)

def pullGen (a : EnergyGenerator data U hc) : EnergyGenerator data U hc := by
  let f := EnergyGenerator.toSmooth data hc a
  exact (show smoothGenerators U from
    ⟨f.val ∘ R.map,f.property.1.comp R.smooth,(tsupport_comp_subset_preimage f.val R.map.continuous).trans
      ((preimage_mono f.property.2).trans hu.subset)⟩)

omit [T2Space M] in
theorem pullGen_val (a : EnergyGenerator data U hc) :
    (EnergyGenerator.toSmooth data hc (R.pullGen hc hu a)).val =
      (EnergyGenerator.toSmooth data hc a).val ∘ R.map := rfl

omit [T2Space M] in
theorem pullGen_twice (a : EnergyGenerator data U hc) :
    R.pullGen hc hu (R.pullGen hc hu a) = a := by
  change (EnergyGenerator.toSmooth data hc (R.pullGen hc hu (R.pullGen hc hu a))) =
    EnergyGenerator.toSmooth data hc a
  apply Subtype.ext
  simp only [pullGen_val,Function.comp_def,R.twice]

omit [T2Space M] in
theorem pullGen_gradient (a : EnergyGenerator data U hc) (x : M) :
    R.push x (data.gradient (EnergyGenerator.toSmooth data hc (R.pullGen hc hu a)) x) =
    data.gradient (EnergyGenerator.toSmooth data hc a) (R.map x) :=
  R.gradient_pull _ x (((EnergyGenerator.toSmooth data hc a).property.1 _).mdifferentiableAt (by simp))

theorem integral_pull (hm : MeasurePreserving R.map data.volume data.volume) (f : M → ℝ) :
    (∫ x, f (R.map x) ∂data.volume) = ∫ x, f x ∂data.volume :=
  hm.integral_comp R.map.measurableEmbedding f

theorem pullGen_norm (hm : MeasurePreserving R.map data.volume data.volume)
    (a : EnergyGenerator data U hc) : ‖R.pullGen hc hu a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EnergyGenerator.norm_sq,EnergyGenerator.norm_sq,← scalarEnergyPairing_self,
    ← scalarEnergyPairing_self,scalarEnergyPairing,scalarEnergyPairing]
  let f := EnergyGenerator.toSmooth data hc a
  rw [← R.integral_pull hm (scalarEnergyPairingDensity data f.val f.val)]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  simp only [scalarEnergyPairingDensity,scalarGradientPairingDensity,f,
    ← R.pullGen_gradient hc hu a x]
  rw [R.metric]
  rfl

theorem pullGen_isometry (hm : MeasurePreserving R.map data.volume data.volume) :
    Isometry (R.pullGen hc hu) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  exact R.pullGen_norm hc hu hm (a-b)

def pullEnergy : IntrinsicH1 data U hc → IntrinsicH1 data U hc :=
  UniformSpace.Completion.map (R.pullGen hc hu)

theorem pullEnergy_continuous : Continuous (R.pullEnergy hc hu) :=
  UniformSpace.Completion.continuous_map

theorem pullEnergy_coe (hm : MeasurePreserving R.map data.volume data.volume)
    (a : EnergyGenerator data U hc) :
    R.pullEnergy hc hu a = (R.pullGen hc hu a : IntrinsicH1 data U hc) :=
  UniformSpace.Completion.map_coe (R.pullGen_isometry hc hu hm).uniformContinuous a

end JSPPenrose.FixedProfileJet.SheetReflection
