import JSPPenrose.ConeLocal

/-! Short integral curves of a smooth vector field in an interior chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.Orthogonal
open Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {V : SpatialVectorField M} {y : SpatialPoint} {p : M} {δ t r : ℝ}
    {f : M → ℝ} {D : SmoothInitialData M}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "ι₃" => 𝓡∂ 3
local notation "ι₂" => 𝓡 2
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)
variable (c : SmoothCoordinateChart M)

lemma chart_box (hV : Regular V) (hy : y ∈ c.chart.target) :
    ∃ (Φ : SpatialPoint × ℝ → SpatialPoint) (δ : ℝ), Box (c.vectorInCoordinates V) Φ y δ ∧
      ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target := by
  obtain ⟨Φ,hΦ,hv⟩ := germ_flow (f := c.vectorInCoordinates V) (x := y)
    ((c.chart.open_target.eventually_mem hy).mono fun _ h => coord_smooth c hV h)
  have ht := hv.self_of_nhds.1.continuousAt.tendsto
  rw [hΦ] at ht
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp (hv.and
    (ht.eventually (c.chart.open_target.eventually_mem hy)))
  refine ⟨Φ,d,⟨hd,fun _ hz => (hu hz).1.1,fun z hz => ?_,
    fun _ hz => (coord_smooth c hV (hu hz).2).differentiableAt (by simp),
    fun _ hz => (hu hz).1.2.2⟩, fun _ hz => (hu hz).2⟩
  exact (hu (pair_mem hz (show (0:ℝ) ∈ Ioo (-d) d from
    ⟨neg_neg_of_pos hd,hd⟩))).1.2.1

def shoot (c : SmoothCoordinateChart M) (Φ : SpatialPoint × ℝ → SpatialPoint) (t : ℝ) :=
  step c (fun x => Φ (x,t))

variable {Φ : SpatialPoint × ℝ → SpatialPoint}

lemma shoot_walk (B : Box (c.vectorInCoordinates V) Φ y δ)
    (hf : ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target)
    (hp : p ∈ c.chart.source) (hx : c.chart p ∈ ball y δ) :
    Walk V p δ (fun t => shoot c Φ t p) := by
  refine ⟨?_,fun s hs => ?_⟩
  · change c.chart.symm (Φ (c.chart p,0)) = _
    rw [B.initial _ hx,c.chart.left_inv hp]
  · have he := pair_mem hx hs
    exact (coordinate_curve c (f := fun t => Φ (c.chart p,t))
      (hf _ he) (B.deriv _ he)).hasMFDerivWithinAt

lemma shoot_smooth (B : Box (c.vectorInCoordinates V) Φ y δ)
    (hf : ∀ z ∈ ball (y,(0:ℝ)) δ, Φ z ∈ c.chart.target)
    (hp : p ∈ c.chart.source) (hx : c.chart p ∈ ball y δ) (ht : |t| < δ) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod ι₃) ι₃ ∞ (fun u : ℝ × M => shoot c Φ u.1 u.2) (t,p) := by
  have he := pair_mem hx (abs_lt.mp ht)
  have h₁ := (c.chart_smooth _ hp).contMDiffAt (c.chart.open_source.mem_nhds hp)
  have h₂ := (c.inverse_smooth _ (hf _ he)).contMDiffAt
    (c.chart.open_target.mem_nhds (hf _ he))
  have hb : ContMDiffAt (𝓘(ℝ,ℝ).prod ι₃) 𝓘(ℝ,SpatialPoint × ℝ) ∞
      (fun u : ℝ × M => (c.chart u.2,u.1)) (t,p) :=
    (h₁.comp (t,p) contMDiffAt_snd).prodMk_space contMDiffAt_fst
  exact h₂.comp (t,p) ((B.smooth _ he).contMDiffAt.comp (t,p) hb)

end AMOuter.Orthogonal
end JSPPenrose.FixedProfileJet.ExhaustionData
