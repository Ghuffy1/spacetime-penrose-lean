import JSPPenrose.SupportComparison
import JSPPenrose.SupportRightContinuity

/-! A pointwise support calculus for gluing a region out of smooth and nonsmooth pieces. -/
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

def BoundAt (data : SmoothInitialData M) (s k : ℝ) (D : Set M) (p : M) : Prop :=
  ∀ c : SmoothCoordinateChart M, ∀ y ∈ c.chart.target, c.chart.symm y = p →
    ∀ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → φ y = 0 →
      (∀ᶠ z in 𝓝 y, c.chart.symm z ∈ D → φ z ≤ 0) → chartExpansion data c s φ y ≤ k

theorem ExpansionBound.point (h : ExpansionBound data s k D) (hp : p ∈ D) :
    BoundAt data s k D p :=
  fun c y hy he => h c y hy (he.symm ▸ hp)

theorem BoundAt.interior (data : SmoothInitialData M) (s k : ℝ) (h : D ∈ 𝓝 p) :
    BoundAt data s k D p := by
  intro c y hy he φ _ hv hz ht
  have hh : IsLocalMax φ y := by
    have hd : D ∈ 𝓝 (c.chart.symm y) := by rwa [he]
    filter_upwards [(c.chart.continuousAt_symm hy).preimage_mem_nhds hd,ht] with z he hφ
    exact (hφ he).trans_eq hz.symm
  exfalso
  apply hv
  funext i
  unfold grad partialD
  rw [hh.fderiv_eq_zero]
  rfl

theorem expansion_of_frontier
    (h : ∀ p ∈ D, p ∈ frontier D → BoundAt data s k D p) : ExpansionBound data s k D := by
  intro c y hy hd
  by_cases he : D ∈ 𝓝 (c.chart.symm y)
  · exact BoundAt.interior data s k he c y hy rfl
  · exact h _ hd ⟨subset_closure hd,fun hi => he (mem_interior_iff_mem_nhds.mp hi)⟩ c y hy rfl

theorem BoundAt.enlarge (h : BoundAt data s k D p) (he : ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ E) :
    BoundAt data s k E p := by
  intro c y hy heq φ hφ hv hz hs
  apply h c y hy heq φ hφ hv hz
  rw [← heq] at he
  filter_upwards [(c.chart.continuousAt_symm hy).eventually he,hs] with z h' hh hd
  exact hh (h' hd)

theorem BoundAt.mono_level (h : BoundAt data s k D p) {b : ℝ} (hb : k ≤ b) :
    BoundAt data s b D p :=
  fun c y hy he φ hφ hv hz ht => (h c y hy he φ hφ hv hz ht).trans hb

theorem boundAt_of_sublevel
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (hreg : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hi : ∀ᶠ q in 𝓝 p, f q ≤ f p → q ∈ D)
    (he : data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ k) :
    BoundAt data s k D p := by
  intro c y hy heq φ hφ hv hz ht
  subst p
  have h : SupportsBelow φ (f ∘ c.chart.symm) y := by
    filter_upwards [(c.chart.continuousAt_symm hy).eventually hi,ht] with z h' h'' hz'
    exact (h'' (h' hz')).trans_eq hz.symm
  rw [← chartExpansion_intrinsic data s hy hf] at he
  exact (h.expansion (c.scalar_contDiffAt_of_contMDiffAt_two _ hy hf) hφ
    (level_covector hy (hf.mdifferentiableAt (by norm_num)) hreg) hv
    (c.metricInCoordinates_posDef data hy) (c.tensorInCoordinates data) s).trans he

end JSPPenrose.FixedProfileJet.ExhaustionData
