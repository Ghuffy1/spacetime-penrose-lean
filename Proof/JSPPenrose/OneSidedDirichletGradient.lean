module
public import JSPPenrose.UniformPhysicalDirichletGradient
public import JSPPenrose.CoupledRepresentatives
import all JSPPenrose.OneSidedPhysical

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev FlatDirichlet NeumannReflection
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- From the physical coupled equations and qualitative C² regularity solely
on the physical side, bound the one-sided derivative of Z also on its Dirichlet
face. One distortion tolerates every smaller chart radius in the family. -/
theorem one_sided_outer_second_gradient
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0<R → R≤r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      closedBall (0:SpatialPoint) (4*R)⊆c.chart.target →
    ∃ r > (0:ℝ), r≤R/1024 ∧ ∃ C ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a s : ℝ) (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let U := ball (0:SpatialPoint) (4*R)
      let O := U ∩ spatialPositiveSide 0
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 2 f (FlatSeeley.upper ∩ U) → ContDiffOn ℝ 2 z (FlatSeeley.upper ∩ U) →
      (∀ y∈U, y 0=0 → f y=0 ∧ z y=0) → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈U, 0≤y 0 → oneSidedTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ y∈upperClosedBall (r/2), ‖fderivWithin ℝ z FlatSeeley.upper y‖≤C := by
  obtain ⟨e,he,r₀,hr₀,hfam⟩ := uniform_outer_second_gradient_of_physical_equations (M:=M)
    scale floor ceiling M₀ G ν Vmax h W δ τ ε size hs hM hG hν hV hh hW penalty hp
  refine ⟨e,he,r₀,hr₀,?_⟩
  intro R hR hRR c data ht
  let V := closedBall (0:SpatialPoint) (2*R)
  obtain ⟨r,hr,hrR,C,hC,hest⟩ := hfam R hR hRR c data V (isCompact_closedBall _ _)
    ((closedBall_subset_closedBall (by linarith)).trans ht)
  refine ⟨r,hr,hrR,C,hC,?_⟩
  intro D F Z a s ρ P₀ P₁ f z U O hD hF hf hz hface ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom
  let N := ball (0:SpatialPoint) (3*R)
  have hNW : N⊆U := ball_subset_ball (by linarith)
  have hNt : N⊆c.chart.target := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans ht
  have hDU : N∩spatialPositiveSide 0 ⊆ O := inter_subset_inter_left _ hNW
  obtain ⟨D',F',Z',dom',Freg',first',second',hg,hw,ef,ez,hjets⟩ :=
    one_sided_coupled_representatives c data D F Z scale a s δ τ ε size hs ρ P₀ P₁ penalty 0 (3*R) (4*R)
      (by positivity) (by linarith) hNt (fun y hy => hD y (hDU hy)) (fun y hy => hF y (hDU hy))
      hf hz hfirst hsecond
  let g := F' ∘ c.chart.symm
  let w := Z' ∘ c.chart.symm
  have hgeo' (y) (hy : y∈N) (hp : 0≤y 0) : interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs w g y :=
    bounds_of_one_sided c data scale floor ceiling M₀ G ν Vmax h e τ hs z f w g y (ez ⟨hy,hp⟩)
      (ef ⟨hy,hp⟩) (hjets y ⟨hy,hp⟩).1 (hgeom y (hNW hy) hp)
  have hface' (y) (hy : y∈N) (hp : y 0=0) : g y=0 ∧ w y=0 :=
    ⟨(ef ⟨hy,hp.ge⟩).trans (hface y (hNW hy) hp).1,(ez ⟨hy,hp.ge⟩).trans (hface y (hNW hy) hp).2⟩
  have hbound := hest D' F' Z' a s N ρ P₀ P₁ isOpen_ball hNt (closedBall_subset_ball (by linarith)) subset_rfl
    dom' Freg' hg hw hface' ha first' second' hsRange (hρ.mono hNW) (h₀.mono hNW) (h₁.mono hNW)
    (fun y hy => hweights y (hDU hy)) hgeo'
  intro y hy
  have hUy : y∈N∩FlatSeeley.upper := ⟨closedBall_subset_ball (by linarith only [hrR,hR]) hy.1,hy.2⟩
  rw [←(hjets y hUy).2]
  simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using hbound y hy

end JSPPenrose.FixedAxisFreezing
