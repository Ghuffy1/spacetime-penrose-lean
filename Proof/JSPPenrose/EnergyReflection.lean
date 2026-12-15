import JSPPenrose.GeneratorReflection

/-! The energy pullback is an involution and its values are compositions with the physical reflection. -/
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
local instance refEnergyMeas : MeasurableSpace M := borel M
local instance refEnergyBorel : BorelSpace M := ⟨rfl⟩
open OuterAtlas

open ManifoldMixedGraph IntrinsicH1
variable {U : Set M} (hc : IsCompact (closure U)) (hu : R.map ⁻¹' U = U)

theorem energy_involution (hm : MeasurePreserving R.map data.volume data.volume)
    (u : IntrinsicH1 data U hc) : R.pullEnergy hc hu (R.pullEnergy hc hu u) = u := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · have c := R.pullEnergy_continuous hc hu
    exact isClosed_eq (c.comp c) continuous_id
  intro a
  rw [R.pullEnergy_coe hc hu hm,R.pullEnergy_coe hc hu hm,R.pullGen_twice]

theorem pullEnergy_value (hm : MeasurePreserving R.map data.volume data.volume)
    (u : IntrinsicH1 data U hc) :
    valueMap data hc (R.pullEnergy hc hu u) =
      Lp.compMeasurePreserving R.map hm (valueMap data hc u) := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · have cp := R.pullEnergy_continuous hc hu
    have cv := (valueMap data hc).continuous
    exact isClosed_eq (cv.comp cp) ((Lp.isometry_compMeasurePreserving hm).continuous.comp cv)
  intro a
  rw [R.pullEnergy_coe hc hu hm,valueMap_coe,valueMap_coe]
  apply Lp.ext
  exact (EnergyGenerator.valueLp_ae data hc _).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp (EnergyGenerator.valueLp_ae data hc a).symm).trans
      (Lp.coeFn_compMeasurePreserving _ hm).symm)

theorem pullEnergy_rep (hm : MeasurePreserving R.map data.volume data.volume) (ho : IsOpen U)
    (u : IntrinsicH1 data U hc) (f : M → ℝ)
    (rep : (valueMap data hc u : M → ℝ) =ᵐ[data.volume.restrict U] f) :
    (valueMap data hc (R.pullEnergy hc hu u) : M → ℝ) =ᵐ[data.volume.restrict U] f ∘ R.map := by
  have restricted := hm.restrict_preimage ho.measurableSet
  rw [hu] at restricted
  rw [R.pullEnergy_value hc hu hm]
  exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving (valueMap data hc u) hm))
    (restricted.quasiMeasurePreserving.ae_eq_comp rep)

end JSPPenrose.FixedProfileJet.SheetReflection
