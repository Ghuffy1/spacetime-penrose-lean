import JSPPenrose.TwinGeometry
import JSPPenrose.SelectedDouble

/-! All end conditions for the reflected data from one strict rest exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

variable (P : SelectedPair data B K b μ C)

open OuterAtlas
namespace SelectedPair
variable [ConnectedSpace M] {m r : ℝ} (P : SelectedPair data B (e.outerTail r)ᶜ b μ C)
    (D : MirrorCollar P.result W)

theorem prepared_twins (hr : e.radius ≤ r) (ht : e.outerTail r ⊆ W) (h : RestExterior data e m) :
    let c := D.twin hr false
    let c' := D.twin hr true
    D.reflection.Exchanges c c' ∧
    (∃ R > r, ∃ a > (1/2:ℝ), PreparedHeightGeometry D.doubled c c' R R a) ∧
    (∃ s > (1/2:ℝ), TensorDecay 3 s (fun x => c.metricInCoordinates D.doubled x - 1)) ∧
    (∀ k ∈ ({c,c'}:Set (SmoothCoordinateChart D.Double)), ∃ L > (0:ℝ), ∃ u : ℝ,
      ∀ y : SpatialPoint, u < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin D.doubled (k.chart.symm y)) ∧
    Tendsto (admEnergyFlux (c.metricInCoordinates D.doubled)) atTop (𝓝 m) := by
  have hm : ∀ p ∈ e.outerTail r, SameNear P.result data p :=
    fun _ hp => P.off fun hn => hn hp
  obtain ⟨s,hs,hd⟩ := h.third
  exact ⟨D.twin_exchange hr,D.twin_geometry hr ht hm h,⟨s,hs,D.twin_decay hr ht hm false hd⟩,
    D.twin_far hr ht hm h,D.twin_energy hr ht hm false h.energy⟩

end SelectedPair

end JSPPenrose.FixedProfileJet.ExhaustionData
