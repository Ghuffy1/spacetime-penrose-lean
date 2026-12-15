import JSPPenrose.ReflectiveMinimal
import JSPPenrose.TraceIntrinsicSupport
import JSPPenrose.LocalEnclosureExpansion

/-! Minimality of the smooth fixed surface in classical intrinsic mean curvature. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {J : SheetReflection data}

theorem ReflectiveSide.regular (hΩ : ReflectiveSide J Ω) : interior (closure Ω) = Ω := by
  apply Subset.antisymm _ (hΩ.isOpen.subset_interior_iff.mpr subset_closure)
  intro p hp
  by_contra hn
  obtain ⟨c,y,hy,he,φ,_,hv,hz,hs⟩ := hΩ.separates p
    ⟨interior_subset hp,fun h => hn (interior_subset h)⟩
  have hd : closure Ω ∈ 𝓝 (c.chart.symm y) := by rw [he]; exact mem_interior_iff_mem_nhds.mp hp
  have hh : IsLocalMax φ y := by
    filter_upwards [(c.chart.continuousAt_symm hy).preimage_mem_nhds hd,hs] with z h h'
    exact (h'.1 h).trans_eq hz.symm
  apply hv
  funext i
  unfold grad partialD
  rw [hh.fderiv_eq_zero]
  rfl

theorem ReflectiveSide.frontier_eq (hΩ : ReflectiveSide J Ω) :
    frontier (closure Ω) = frontier Ω := by
  rw [frontier,frontier,closure_closure,hΩ.regular,hΩ.isOpen.interior_eq]

theorem ReflectiveSide.level_minimal (hΩ : ReflectiveSide J Ω)
    (hcover : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω) (hp : p ∈ frontier Ω)
    (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p) (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ closure Ω ↔ f z ≤ f p) (s : ℝ) :
    data.levelMeanCurvature f p + s * data.levelTensorTrace f p = 0 := by
  apply le_antisymm
  · exact (hΩ.expansion hcover s).maximum hi hp.1 hf hv
      (eventually_nhdsWithin_iff.mpr (he.mono fun _ h => h.mp))
  · exact (hΩ.minimal hcover hp s _).mp
      (boundAt_of_sublevel hf hv (he.mono fun _ h => h.mpr) le_rfl)

theorem ReflectiveSide.surface_minimal (hΩ : ReflectiveSide J Ω)
    (hcover : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω)
    (S : ClosedSurface M) (hb : frontier Ω = S.carrier)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ ν : S.embedded.UnitNormalField data, ∀ q, ν.meanCurvature q = 0 := by
  have hr : closure (interior (closure Ω)) = closure Ω := by rw [hΩ.regular]
  have he : frontier (closure Ω) = Set.range S.embedded.map := by
    rw [hΩ.frontier_eq,hb,S.range_embedded]
  let ν := S.embedded.outwardUnitNormal data (closure Ω) hr he (fun _ => hi _)
  refine ⟨ν,?_⟩
  intro q
  let u := S.embedded.outwardDefiningFunction (closure Ω) hr he (fun _ => hi _) q
  have hu := S.embedded.outwardDefiningFunction_spec (closure Ω) hr he (fun _ => hi _) q
  have hu' := hu.self_of_nhds
  have hz : u (S.embedded.map q) = 0 := hu'.2.2.2.mp (mem_range_self q)
  have hn : ∀ᶠ x in 𝓝 q, data.unitGradient u (S.embedded.map x) = ν.value x := by
    filter_upwards [S.embedded.smoothEmbedding.contMDiff.continuous.continuousAt.eventually
      hu.eventually_nhds] with x hx
    exact (S.embedded.outwardUnitNormal_value_eq data (closure Ω) hr he (fun _ => hi _) x hx).symm
  have hb' : S.embedded.map q ∈ frontier Ω := by rw [hb]; exact q.property
  have ht := hΩ.level_minimal hcover hb' (hi _) (f:=u) (hu'.1.of_le (by norm_num)) hu'.2.1
    (hu.mono fun x hx => by rw [hz]; exact hx.2.2.1) 0
  rw [zero_mul,add_zero] at ht
  rw [ν.meanCurvature_eq_levelSet q hu'.1 hu'.2.1 hn]
  exact ht

end JSPPenrose.FixedProfileJet.ExhaustionData
