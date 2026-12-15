module
public import LocalOuterSpherePatch
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OuterAtlas
open Filter Manifold Metric Set SmoothCoordinateChart
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def chartOuterTail (c : SmoothCoordinateChart M) (R : ℝ) : Set M :=
  c.chart.source ∩ {x | R<‖c.chart x‖}

def twoEndTruncation (c₁ c₂ : SmoothCoordinateChart M) (R₁ R₂ : ℝ) : Set M :=
  (chartOuterTail c₁ R₁ ∪ chartOuterTail c₂ R₂)ᶜ

theorem twoEndTruncation_comm (c₁ c₂ : SmoothCoordinateChart M) (R₁ R₂ : ℝ) :
    twoEndTruncation c₁ c₂ R₁ R₂ = twoEndTruncation c₂ c₁ R₂ R₁ := by
  simp only [twoEndTruncation,union_comm]

/-- Either outer sphere of a double truncated in two disjoint smooth end charts has an actual metric-normalized patch. No global one-endedness of the ambient manifold is used. -/
theorem exists_two_ended_outer_sphere_patch (data : SmoothInitialData M)
    (thisEnd otherEnd : SmoothCoordinateChart M) (disjointEnds : Disjoint thisEnd.chart.source otherEnd.chart.source)
    (R Rother : ℝ) (hR : 0<R) (center : SpatialPoint) (hc : ‖center‖=R)
    (ht : center∈thisEnd.chart.target) :
    let D := twoEndTruncation thisEnd otherEnd R Rother
    ∃ c : SmoothCoordinateChart M,
      thisEnd.chart.symm center∈c.chart.source ∧ c.chart (thisEnd.chart.symm center)=0 ∧
      c.chart.symm 0=thisEnd.chart.symm center ∧ c.metricInCoordinates data 0=1 ∧
      c.chart.source⊆thisEnd.chart.source ∧
      (∀ y∈c.chart.target, (c.chart.symm y∈interior D ↔ 0<y 0) ∧
        (c.chart.symm y∈D ↔ 0≤y 0) ∧ (‖thisEnd.chart (c.chart.symm y)‖=R ↔ y 0=0)) ∧
      ∀ e Rmax : ℝ, 0<e → 0<Rmax → ∃ r> (0:ℝ), r≤Rmax ∧
        closedBall (0:SpatialPoint) (2*r)⊆c.chart.target ∧
        ∀ y∈closedBall (0:SpatialPoint) (2*r), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤e := by
  intro D
  have localDomain (x : M) (hx : x∈thisEnd.chart.source) : x∈D ↔ ‖thisEnd.chart x‖≤R := by
    have hother := Set.disjoint_left.mp disjointEnds hx
    change ¬((x∈thisEnd.chart.source ∧ R<‖thisEnd.chart x‖) ∨
      (x∈otherEnd.chart.source ∧ Rother<‖otherEnd.chart x‖)) ↔ ‖thisEnd.chart x‖≤R
    simp [hx,hother]
  have hImage : thisEnd.chart.IsImage D (closedBall (0:SpatialPoint) R) := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (localDomain x hx).symm
  have hi := hImage.interior
  rw [interior_closedBall (0:SpatialPoint) hR.ne'] at hi
  obtain ⟨c,hm,hm0,h0,hg,hsrc,hface,patch⟩ :=
    exists_normalized_local_sphere_patch data thisEnd R hR center hc ht
  refine ⟨c,hm,hm0,h0,hg,hsrc,?_,patch⟩
  intro y hy
  have hx := hsrc (c.chart.map_target hy)
  obtain ⟨hpos,hclosed,hplane⟩ := hface y hy
  refine ⟨?_, (localDomain _ hx).trans hclosed,hplane⟩
  have h : c.chart.symm y∈interior D ↔ ‖thisEnd.chart (c.chart.symm y)‖<R := by
    simpa only [mem_ball,dist_zero_right] using (hi hx).symm
  exact h.trans hpos

end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.exists_two_ended_outer_sphere_patch
