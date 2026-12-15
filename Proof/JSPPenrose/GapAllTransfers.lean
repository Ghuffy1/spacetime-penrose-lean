import JSPPenrose.GapTransferUniform
import JSPPenrose.GapContactGeometry

/-! Transfer of contact tests across a strict gap of signed expansion bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}


theorem comparison_exists (g K : TensorField) (S : Set SpatialPoint) (s l k : ℝ)
    (a₀ : SpatialPoint) (R : ℝ) (hl : l < k) (hR : 0 < R)
    (hS : IsCompact S) (hmS : closedBall a₀ (2*R) ⊆ S)
    (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x) (hp : ∀ x ∈ S, (g x).PosDef)
    (hk : ∀ x ∈ S, ContinuousAt K x)
    (htrans : ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ∀ n : SpatialPoint, ‖n‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) d, dist y x ≤ t*R^2 →
        ∃ (Q : CovariantTensor) (a : ℝ), ‖Q‖ ≤ C ∧ |a| ≤ C ∧
        Qᵀ *ᵥ n.ofLp = rowData a₀ x ∧ stepMatrix Q t * (g x)⁻¹ * (stepMatrix Q t)ᵀ =
          (1+t*a)^2 • (g y)⁻¹) :
  ∃ d > (0:ℝ), ∀ t ∈ Ioc 0 d, ∀ x ∈ ball a₀ R, ∀ y : SpatialPoint,
    dist y x = t * weight a₀ R x → ∀ φ : SpatialPoint → ℝ,
      ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → k ≤ levelTest g K s φ y →
        ∃ F : SpatialPoint → SpatialPoint, F x = y ∧ ContinuousAt F x ∧
          (∀ᶠ z in 𝓝 x, F z ∈ closedBall z (t * weight a₀ R z)) ∧
          ContDiffAt ℝ 2 (φ ∘ F) x ∧ grad (φ ∘ F) x ≠ 0 ∧ l < levelTest g K s (φ ∘ F) x := by
  obtain ⟨C,hC,d,hd,ht⟩ := htrans
  obtain ⟨L,_,hL⟩ := act_bound hC.le
  let D := (L+1)^2+2*R^2+1
  obtain ⟨ε,hε,he⟩ := transfer_uniform hS hg hp hk hl s D C R
  refine ⟨min ε (min (d/R^2) (R/R^4)),lt_min hε (lt_min (by positivity) (by positivity)),?_⟩
  intro δ hδ x hx y hy φ hφ hv hφk
  have hm := le_min_iff.mp hδ.2
  obtain ⟨hδd,hδR⟩ := le_min_iff.mp hm.2
  obtain ⟨hx',hy',h,hh,hu,hstep,n,hn,hn'⟩ := contact_step hR hx hδ.1
    ((le_div_iff₀ (by positivity : 0 < R^4)).mp hδR) hy
  have hs : δ*h ∈ Ioc 0 d := ⟨mul_pos hδ.1 hh.1,
    (mul_le_mul_of_nonneg_left hh.2 hδ.1.le).trans ((le_div_iff₀ (by positivity : 0 < R^2)).mp hδd)⟩
  obtain ⟨Q,b,hQ,hb,hrow,hcong⟩ := ht x (hmS hx') y (hmS hy') n hn _ hs hstep
  obtain ⟨hpos,htransfer⟩ := he δ ⟨hδ.1,hm.1⟩ x (hmS hx') n hn Q hQ b hb h ⟨hh.1.le,hh.2⟩ _ hv
  rw [← hn'] at htransfer
  refine ⟨comparisonMap x y n (stepMatrix Q (δ*h)) (δ*D),comparisonMap_center _ _ _ _ _,
    (comparisonMap_smooth _ _ _ _ _).continuous.continuousAt,
    comparisonMap_near hx hu hδ.1 hn' hn le_rfl (hL _ hQ) hrow,?_⟩
  exact pull_test (hp y (hmS hy')) hφ hv hφk hpos hcong htransfer

theorem all_transfers (data : SmoothInitialData M) : HasTransfers data := by
  intro c s l k a₀ R hl hR hc
  let g := c.metricInCoordinates data
  let K := c.tensorInCoordinates data
  let S := closedBall a₀ (2*R)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x := fun x hx => c.metricInCoordinates_contDiffAt data (hc hx)
  have hp : ∀ x ∈ S, (g x).PosDef := fun x hx => c.metricInCoordinates_posDef data (hc hx)
  have hk : ∀ x ∈ S, ContinuousAt K x := fun x hx =>
    (c.tensorInCoordinates_contDiffAt data (hc hx)).continuousAt
  exact comparison_exists g K S s l k a₀ R hl hR hS Subset.rfl hg hp hk
    (chart_transport data c a₀ hS (convex_closedBall _ _) hc R)

theorem support_clearance [T2Space M] (data : SmoothInitialData M) : SupportClearance data :=
  clearance (all_transfers data)

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
