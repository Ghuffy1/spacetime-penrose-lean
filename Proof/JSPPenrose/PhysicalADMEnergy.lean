import JSPPenrose.PhysicalADMError
import JSPPenrose.ExteriorSphereMass
import JSPPenrose.PhysicalFiniteFlux

/-! The exact ADM energy change on a prepared end, with the physical outward flux and the sphere-area normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


attribute [local irreducible] admEnergyFlux coordinateSphereIntegral LocalLimit.outFlux
  LocalLimit.radialCurrent physical

theorem LocalLimit.energy_change (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    Tendsto (fun R => admEnergyFlux (P.physical e G.F G.Z) R -
      admEnergyFlux (e.metricInCoordinates data) R + G.outFlux e R / (8 * Real.pi))
      atTop (𝓝 0) := by
  unfold LocalLimit.outFlux
  refine sphere_mass P.baseRadius_pos ?_ (G.adm_error hp he hrate)
  intro y hy
  have ht := P.end_point e he hy.le
  exact ⟨G.physical_C2 hp e ht,(e.metricInCoordinates_contDiffAt data ht).of_le
    (by simp),G.radial_continuous e he y hy⟩

theorem LocalLimit.physical_energy (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {E L : ℝ} (hE : Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E))
    (hL : Tendsto (G.outFlux e) atTop (𝓝 L)) :
    Tendsto (admEnergyFlux (P.physical e G.F G.Z)) atTop (𝓝 (E-L/(8*Real.pi))) := by
  have h := (G.energy_change hp he hrate).add (hE.sub (hL.div_const (8 * Real.pi)))
  rw [zero_add] at h
  exact h.congr fun _ => by ring

theorem LocalLimit.common_mass_change (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (hrate : 1/2 < P.rate) :
    ∃ L : ℝ, ∀ e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)),
      Tendsto (G.outFlux e) atTop (𝓝 L) ∧
      ∀ E : ℝ, Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E) →
        Tendsto (admEnergyFlux (P.physical e G.F G.Z)) atTop (𝓝 (E-L/(8*Real.pi))) := by
  obtain ⟨L,hc,hb⟩ := G.finite_flux hs hp hrate
  refine ⟨L,fun a ha => ?_⟩
  have hl : Tendsto (G.outFlux a) atTop (𝓝 L) := by
    rcases Set.mem_insert_iff.mp ha with h|h
    · exact h.symm ▸ hc
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hb
  exact ⟨hl,fun _ hE => G.physical_energy hp ha hrate hE hl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
