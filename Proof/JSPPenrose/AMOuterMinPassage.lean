import JSPPenrose.AMOuterMinPhase
import JSPPenrose.AMOuterPinPanel

/-! Vertical and horizontal passages outside a thin graph tube preserve the phase. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Pinning Curvature.Sheets
variable {x y z : SpatialPoint} {R r t σ : ℝ} {e : SpatialIndex} {A : Field}

def Same (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (y z : SpatialPoint) :=
  c.chart.symm y ∈ phase D E ↔ c.chart.symm z ∈ phase D E

theorem passage (hE : MeasurableSet E) {W : Set SpatialPoint}
    (hc : IsPreconnected W) (ht : W ⊆ c.chart.target)
    (hs : ∀ q ∈ W, c.chart.symm q ∉ surface D E)
    (hy : y ∈ W) (hz : z ∈ W) : Same D c E y z := by
  have hh := hc.image c.chart.symm (c.chart.continuousOn_symm.mono ht)
  have h : ∀ u ∈ W, ∀ v ∈ W, c.chart.symm u ∈ phase D E → c.chart.symm v ∈ phase D E := by
    intro u hu v hv he
    by_contra hn
    obtain ⟨_,⟨q,hq,rfl⟩,hsq⟩ := isPreconnected_closed_iff.mp hh _ _
      (phase_closed D E) (phase_closed D Eᶜ) (by rw [phase_union D hE]; exact subset_univ _)
      ⟨_,mem_image_of_mem _ hu,he⟩ ⟨_,mem_image_of_mem _ hv,(phase_or D hE _).resolve_left hn⟩
    exact hs q hq hsq
  exact ⟨h _ hy _ hz,h _ hz _ hy⟩

structure Passage (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (x : SpatialPoint) (e : SpatialIndex) (r t : ℝ) (A : Field) : Prop where
  measurable : MeasurableSet E
  pos : 0 < r
  thin : t < r
  center : |A x| ≤ r
  chart : ball x (12*r) ⊆ c.chart.target
  enclosure : ∀ y ∈ ball x (12*r), c.chart.symm y ∈ surface D E → |A y| ≤ t
  affine : AffineAlong e A
  slope : ControlledSlope x r A

namespace Passage
variable (P : Passage D c E x e r t A)
include P

theorem uniform {W : Set SpatialPoint}
    (hc : IsPreconnected W) (hd : ∀ q ∈ W, q ∈ ball x (12*r) ∧ t < |A q|)
    (hy : y ∈ W) (hz : z ∈ W) : Same D c E y z :=
  passage P.measurable hc (fun _ h => P.chart (hd _ h).1)
    (fun _ h hs => (hd _ h).2.not_ge (P.enclosure _ (hd _ h).1 hs)) hy hz

theorem translate (hσ : |σ| = 1) (hy : y ∈ ball x r) {u : ℝ} (hu : u ∈ Icc 0 (10*r)) :
    y + (σ*u) • spatialDirection e ∈ ball x (12*r) := by
  have he : dist (y + (σ*u) • spatialDirection e) y = u := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,show ‖spatialDirection e‖ = 1 by simp [spatialDirection],mul_one,Real.norm_eq_abs,
      abs_mul,hσ,one_mul,abs_of_nonneg hu.1]
  rw [mem_ball]
  exact (dist_triangle _ y _).trans_lt (by rw [he]; linarith only [hu.2,P.pos,mem_ball.mp hy])

theorem raise (hσ : |σ| = 1) (hy : y ∈ ball x r) (ha : t < σ * A y) :
    Same D c E y (y + (σ*(10*r)) • spatialDirection e) := by
  let L := fun u : ℝ => y + (σ*u) • spatialDirection e
  have hp : 0 ≤ 10*r := by linarith only [P.pos]
  refine P.uniform (isPreconnected_Icc.image L (by unfold L; fun_prop)) ?_
    ⟨0,left_mem_Icc.mpr hp,by simp [L]⟩ ⟨_,right_mem_Icc.mpr hp,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨P.translate hσ hy hu,?_⟩
  have he : σ * A (L u) = σ * A y + u := by
    unfold L
    rw [P.affine,mul_add,← mul_assoc,← sq,← sq_abs,hσ,one_pow,one_mul]
  have hl := le_abs_self (σ * A (L u))
  rw [abs_mul,hσ,one_mul] at hl
  exact lt_of_lt_of_le (by rw [he]; exact ha.trans_le (le_add_of_nonneg_right hu.1)) hl

theorem cross (hσ : |σ| = 1) (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    Same D c E (y + (σ*(10*r)) • spatialDirection e)
      (z + (σ*(10*r)) • spatialDirection e) := by
  let L := fun w : SpatialPoint => w + (σ*(10*r)) • spatialDirection e
  refine P.uniform ((convex_ball x r).isPreconnected.image L (by unfold L; fun_prop)) ?_
    ⟨_,hy,rfl⟩ ⟨_,hz,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨P.translate hσ hw ⟨by linarith only [P.pos],le_rfl⟩,?_⟩
  have hl := P.slope w (ball_subset_closedBall hw) x (mem_closedBall_self P.pos.le)
  rw [Real.dist_eq] at hl
  have h₀ := abs_sub_abs_le_abs_sub (A w) (A x)
  have h₁ := abs_sub_abs_le_abs_sub ((σ*(10*r))) (-(A w))
  rw [abs_neg,sub_neg_eq_add,add_comm (σ*_)] at h₁
  have h₂ : |σ*(10*r)| = 10*r := by
    rw [abs_mul,hσ,one_mul,abs_of_pos (by linarith only [P.pos])]
  unfold L
  rw [P.affine]
  linarith only [P.thin,P.pos,P.center,hl,h₀,h₁,h₂,mem_ball.mp hw]

theorem same (hσ : |σ| = 1) (hy : y ∈ ball x r) (hz : z ∈ ball x r)
    (ha : t < σ * A y) (hb : t < σ * A z) : Same D c E y z :=
  Iff.trans (P.raise hσ hy ha) (Iff.trans (P.cross hσ hy hz) (P.raise hσ hz hb).symm)

end Passage

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
