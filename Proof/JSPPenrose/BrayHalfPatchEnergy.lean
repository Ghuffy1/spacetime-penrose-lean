import JSPPenrose.BrayHalfPatchVolume
import JSPPenrose.CoordinateScalarGeometry
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.LocalCoordinateScalarCurvature

/-! Transport of conformal energy on a common metric patch. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Transport
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open FixedProfileJet FixedProfileJet.ExhaustionData OuterAtlas
open Diffuse Diffuse.Capacity

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N]
  {D : SmoothInitialData M} {G : SmoothInitialData N}
  {P : CommonPatch D G} {W : Set M} {T : Set N}
  {f : M → ℝ} {g : N → ℝ} {p : M} {q : N}

variable [T2Space M] [T2Space N]
local instance BrayHalfPatchEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfPatchEnergyBorel : BorelSpace M := ⟨rfl⟩
local instance BrayHalfPatchEnergyMeasN : MeasurableSpace N := borel N
local instance BrayHalfPatchEnergyBorelN : BorelSpace N := ⟨rfl⟩


omit [T2Space M] [T2Space N] in
theorem density_patch (P : CommonPatch D G)
    (hq : q ∈ P.map.target) (hi : (𝓡∂ 3).IsInteriorPoint q)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (he : g =ᶠ[𝓝 q] f ∘ P.map.symm) :
    density D f (P.map.symm q) = density G g q := by
  let e := interiorSmoothCoordinateChart q
  have hx : q ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source hi
  let z := e.chart q
  have hz : z ∈ e.chart.target := e.chart.map_source hx
  have hr : z ∈ (P.chart e).chart.target :=
    P.pull_target hz (by rwa [e.chart.left_inv hx])
  have hm : (P.chart e).metricInCoordinates D =ᶠ[𝓝 z] e.metricInCoordinates G :=
    ((P.chart e).chart.open_target.eventually_mem hr).mono fun _ hy => P.chart_metric hy
  have hs : (f ∘ (P.chart e).chart.symm) =ᶠ[𝓝 z] g ∘ e.chart.symm := by
    have hh : (f ∘ P.map.symm) =ᶠ[𝓝 (e.chart.symm z)] g := by
      rw [e.chart.left_inv hx]
      exact he.symm
    exact (e.chart.continuousAt_symm hz).eventually hh
  have hl := ((P.chart e).scalarGeometry_eq_of_coordinate_germs e D G f g
    hf hg hr hz hm hs).2.1
  have hc := ((P.chart e).scalarCurvature_eq_coordinates D hr).trans
    ((coordinateScalarCurvature_congr hm).trans (e.scalarCurvature_eq_coordinates G hz).symm)
  rw [P.inverse,e.chart.left_inv hx] at hl hc
  rw [Capacity.density,Capacity.density,speed,speed,hl,hc,he.eq_of_nhds,comp_apply]

theorem Match.energy [SigmaCompactSpace N] (h : Match P W T)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hj : ∀ y : N, (𝓡∂ 3).IsInteriorPoint y)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (he : ∀ q ∈ T, g =ᶠ[𝓝 q] f ∘ P.map.symm) :
    (IntegrableOn (density D f) W D.volume ↔ IntegrableOn (density G g) T G.volume) ∧
    (∫ x in W, density D f x ∂D.volume) = ∫ y in T, density G g y ∂G.volume := by
  have ha : (density G g ∘ P.map) =ᵐ[D.volume.restrict W] density D f := by
    filter_upwards [ae_restrict_mem h.left] with x hx
    have hh := density_patch P (h.target (h.forward hx)) (hj _) hf hg (he _ (h.forward hx))
    rw [P.map.left_inv (h.source hx)] at hh
    exact hh.symm
  have hb := (density_continuous G hg).aestronglyMeasurable
    (μ:=(D.volume.restrict W).map P.map)
  unfold IntegrableOn
  rw [← h.volume hi hj,integrable_map_measure hb h.aemeasurable,integral_map h.aemeasurable hb]
  exact ⟨integrable_congr ha.symm,integral_congr_ae ha.symm⟩

theorem extend_near [SigmaCompactSpace M] {K : Set M} (hc : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u ∧ ∀ x ∈ K, u =ᶠ[𝓝 x] f := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨ρ,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    ho.isClosed_compl hc (Set.disjoint_left.mpr fun _ hx hy => hx (hs hy)) (n := (⊤ : ℕ∞))
  refine ⟨fun x => ρ x * f x,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ W
    · exact (ρ.contMDiff x).mul (hf.contMDiffAt (ho.mem_nhds hx))
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
      contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Wᶜ from hx))] with y hy
    rw [hy,zero_mul]
  filter_upwards [h₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
  rw [hy,one_mul]

end JSPPenrose.BrayHalf.Transport
