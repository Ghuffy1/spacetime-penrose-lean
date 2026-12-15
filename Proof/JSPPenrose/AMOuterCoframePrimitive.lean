import JSPPenrose.AMOuterCoframeClosed

/-! A global time primitive of the closed covector in the spatial diffeomorphism chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Coframe

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable (F : Coframe e d)

theorem primitive (p : X ≃ₘ⟮𝓡∂ 3,𝓘(ℝ,E)⟯ E) :
    ∃ f : X → ℝ, C∞ f ∧ ∀ x, ∂₃ f x = F.beta x := by
  let c : SmoothCoordinateChart X :=
    ⟨p.toHomeomorph.toOpenPartialHomeomorph,p.contMDiff.contMDiffOn,p.symm.contMDiff.contMDiffOn⟩
  have hy (y : E) : y ∈ c.chart.target := mem_univ _
  have hβ : ContDiff ℝ ∞ (F.betaChart c) :=
    contDiff_iff_contDiffAt.mpr fun y => F.beta_regular c y (hy y)
  obtain ⟨g,hg⟩ := (convex_univ : Convex ℝ (univ : Set E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    («ω» := F.betaChart c) isOpen_univ (hβ.differentiable (by simp)).differentiableOn
    (fun y _ => F.beta_symmetric c y (hy y))
  have hd (y : E) := hg y (mem_univ y)
  have hs : ContDiff ℝ ∞ g := by
    refine contDiff_infty_iff_fderiv.mpr ⟨fun y => (hd y).differentiableAt,?_⟩
    rwa [show D g = F.betaChart c from funext fun y => (hd y).fderiv]
  refine ⟨g ∘ p,hs.contMDiff.comp p.contMDiff,?_⟩
  intro x
  have hx : x ∈ c.chart.source := mem_univ _
  ext v
  change ∂₃ (g ∘ c.chart) x v = F.beta x v
  rw [mvfderiv_comp_apply x ((hd (c.chart x)).differentiableAt.mdifferentiableAt)
    (c.chart_differentiable.mdifferentiableAt hx),mvfderiv_eq_fderiv,(hd (c.chart x)).fderiv]
  change F.beta (c.chart.symm (c.chart x))
    (c.inverseDifferential (c.chart x) (push c x v)) = F.beta x v
  rw [Null.undo c hx,c.chart.left_inv hx]

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
