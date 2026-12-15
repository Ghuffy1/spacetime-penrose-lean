module
public import JSPPenrose.OneSidedPhysical
import all JSPPenrose.OneSidedPhysical
public import ProfileEstimates.HomotopyInteriorHeight
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

private theorem second_positive_restrict (cD : Set M) (data : SmoothInitialData M)
    (F Z F' Z' : M → ℝ) (scale s δ τ ε size:ℝ) (hs : 0<scale) (ρ P₀ P₁:M → ℝ) (penalty:ℝ → ℝ)
    (D' : Set M) (hD' : IsOpen D') (sub : D'⊆interior cD) (ef: EqOn F' F D') (ez: EqOn Z' Z D')
    (hw : InteriorScalarBalance cD data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty) :
    InteriorScalarBalance D' data F' Z' scale s δ τ ε size hs ρ P₀ P₁ penalty := by
  intro c hci U hU ht hdom
  have hbase := hw c hci U hU ht (fun y hy => ⟨sub (interior_subset (hdom y hy).1),(hdom y hy).2⟩)
  have eF (y) (hy : y∈U) : (F' ∘ c.chart.symm) =ᶠ[𝓝 y] F ∘ c.chart.symm :=
    (Filter.eventuallyEq_of_mem (hD'.mem_nhds (interior_subset (hdom y hy).1)) (fun _ h => ef h)).comp_tendsto (c.chart.continuousAt_symm (ht hy))
  have eZ (y) (hy : y∈U) : (Z' ∘ c.chart.symm) =ᶠ[𝓝 y] Z ∘ c.chart.symm :=
    (Filter.eventuallyEq_of_mem (hD'.mem_nhds (interior_subset (hdom y hy).1)) (fun _ h => ez h)).comp_tendsto (c.chart.continuousAt_symm (ht hy))
  have jet (y) (hy : y∈U) : joinChartJet (c.metricInCoordinates data) (F' ∘ c.chart.symm) (Z' ∘ c.chart.symm) y =
      joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y := by
    simp only [joinChartJet,partialDerivative,(eZ y hy).self_of_nhds,(eZ y hy).fderiv_eq,
      (eF y hy).fderiv_eq,((eF y hy).fderiv (𝕜:=ℝ)).fderiv_eq]
  intro test htest hK hsub
  convert (hbase test htest hK hsub) using 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
    intro y hy
    simp only [canonicalCoordinateFlux,jet y hy,partialDerivative,(eZ y hy).fderiv_eq]
  · apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
    intro y hy
    simp only [canonicalCoordinateBulk,jet y hy]

/-- Both genuine equations survive replacement by smooth representatives beyond
a truncation face. The physical-side values and first jets are preserved. -/
theorem one_sided_coupled_representatives
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D:Set M) (F Z: M → ℝ)
    (scale a s δ τ ε size : ℝ) (hs:0<scale) (ρ P₀ P₁:M→ℝ) (penalty:ℝ→ℝ)
    (center:SpatialPoint) (r R:ℝ) (hr:0≤r) (hrR:r<R) :
    let W := ball center r
    let O := W ∩ spatialPositiveSide 0
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    W⊆c.chart.target →
    (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
    (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
    ContDiffOn ℝ 2 f (FlatSeeley.upper ∩ ball center R) →
    ContDiffOn ℝ 2 z (FlatSeeley.upper ∩ ball center R) →
    SolvesFirstTrace D data F Z a scale τ hs →
    InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
    ∃ (D' : Set M) (F' Z' : M → ℝ),
      let g := F' ∘ c.chart.symm
      let w := Z' ∘ c.chart.symm
      (∀ y∈O, c.chart.symm y∈interior D' ∩ (𝓡∂ 3).interior M) ∧
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F' (c.chart.symm y)) ∧
      SolvesFirstTrace D' data F' Z' a scale τ hs ∧
      InteriorScalarBalance D' data F' Z' scale s δ τ ε size hs ρ P₀ P₁ penalty ∧
      ContDiffOn ℝ 2 g W ∧ ContDiffOn ℝ 2 w W ∧
      EqOn g f (W ∩ FlatSeeley.upper) ∧ EqOn w z (W ∩ FlatSeeley.upper) ∧
      ∀ y∈W ∩ FlatSeeley.upper, fderiv ℝ g y=fderivWithin ℝ f FlatSeeley.upper y ∧
        fderiv ℝ w y=fderivWithin ℝ z FlatSeeley.upper y := by
  intro W O f z ht dom hF hf hz hfirst hsecond
  have hW : IsOpen W := isOpen_ball
  have hO : IsOpen O := hW.inter (isOpen_lt continuous_const FlatSeeley.coord.continuous)
  let D' := c.chart.symm '' O
  have op : IsOpen D' := c.chart.isOpen_image_symm_of_subset_target hO (inter_subset_left.trans ht)
  obtain ⟨g,hg,eg⟩ := FlatSeeley.exists_local_c2_extension hr hrR hf
  obtain ⟨w,hw,ew⟩ := FlatSeeley.exists_local_c2_extension hr hrR hz
  let F' := g ∘ c.chart
  let Z' := w ∘ c.chart
  have cg : EqOn (F' ∘ c.chart.symm) g W := fun y hy => by simp [F',c.chart.right_inv (ht hy)]
  have cw : EqOn (Z' ∘ c.chart.symm) w W := fun y hy => by simp [Z',c.chart.right_inv (ht hy)]
  have hf' := hg.contDiffOn.congr cg
  have hz' := hw.contDiffOn.congr cw
  have sameg : EqOn (F' ∘ c.chart.symm) f (W ∩ FlatSeeley.upper) := fun y hy =>
    (cg hy.1).trans (eg ⟨hy.2,ball_subset_closedBall hy.1⟩)
  have samew : EqOn (Z' ∘ c.chart.symm) z (W ∩ FlatSeeley.upper) := fun y hy =>
    (cw hy.1).trans (ew ⟨hy.2,ball_subset_closedBall hy.1⟩)
  have ef : EqOn F' F D' := by
    rintro _ ⟨y,hy,rfl⟩
    exact sameg ⟨hy.1,(show 0<y 0 from hy.2).le⟩
  have ez : EqOn Z' Z D' := by
    rintro _ ⟨y,hy,rfl⟩
    exact samew ⟨hy.1,(show 0<y 0 from hy.2).le⟩
  have sub : D' ⊆ interior D := by
    rintro _ ⟨y,hy,rfl⟩
    exact (dom y hy).1
  refine ⟨D',F',Z',fun y hy => ⟨op.interior_eq.symm ▸ mem_image_of_mem _ hy,(dom y hy).2⟩,
    fun y hy => (hF y hy).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (op.mem_nhds (mem_image_of_mem _ hy)) (fun _ h => ef h)),?_,
    second_positive_restrict D data F Z F' Z' scale s δ τ ε size hs ρ P₀ P₁ penalty D' op sub ef ez hsecond,
    hf',hz',sameg,samew,fun y hy =>
      ⟨first_within_of_agreement hW sameg hy ((hf'.contDiffAt (hW.mem_nhds hy.1)).differentiableAt (by norm_num)),
       first_within_of_agreement hW samew hy ((hz'.contDiffAt (hW.mem_nhds hy.1)).differentiableAt (by norm_num))⟩⟩
  intro c' y hy hp
  have hmem := interior_subset hp.1
  have hbase := hfirst c' y hy ⟨sub hmem,hp.2⟩
  have eF : F' =ᶠ[𝓝 (c'.chart.symm y)] F := Filter.eventuallyEq_of_mem (op.mem_nhds hmem) (fun _ h => ef h)
  have eZ : Z' =ᶠ[𝓝 (c'.chart.symm y)] Z := Filter.eventuallyEq_of_mem (op.mem_nhds hmem) (fun _ h => ez h)
  exact ⟨hbase.1.congr_of_eventuallyEq (eF.comp_tendsto (c'.chart.continuousAt_symm hy)),
    (jet_germ c' data y hy eF eZ) ▸ eF.self_of_nhds.symm ▸ hbase.2⟩
end JSPPenrose.FixedAxisFreezing
