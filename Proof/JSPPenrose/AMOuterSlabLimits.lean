import JSPPenrose.AMOuterSlabDisk
import JSPPenrose.AMOuterBackground

/-! Sequential limits of the normalized saddle coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

variable {g hM : ℕ → V₂} {x v : ℕ → V₁} {a₀ : ℕ → SpatialPoint}
    {f₀ : ℕ → ℝ}

theorem dot_limit (hx : Tendsto x atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 Y)) :
    Tendsto (fun n => d₁ (x n) (v n)) atTop (𝓝 (d₁ X Y)) :=
  tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_pi_nhds.mp hx i).mul (tendsto_pi_nhds.mp hv i))

theorem matrix_limit (hg : Tendsto g atTop (𝓝 G)) (hh : Tendsto hM atTop (𝓝 H)) :
    Tendsto (fun n => d₂ (g n) (hM n)) atTop (𝓝 (d₂ G H)) :=
  tendsto_finsetSum Finset.univ (fun i _ =>
    dot_limit (tendsto_pi_nhds.mp hg i) (tendsto_pi_nhds.mp hh i))

theorem mv_limit (hg : Tendsto g atTop (𝓝 G)) (hx : Tendsto x atTop (𝓝 X)) :
    Tendsto (fun n => mv (g n) (x n)) atTop (𝓝 (mv G X)) :=
  tendsto_pi_nhds.mpr (fun i => dot_limit (tendsto_pi_nhds.mp hg i) hx)

theorem bil_limit (hg : Tendsto g atTop (𝓝 G)) (hx : Tendsto x atTop (𝓝 X))
    (hv : Tendsto v atTop (𝓝 Y)) :
    Tendsto (fun n => bil (g n) (x n) (v n)) atTop (𝓝 (bil G X Y)) :=
  dot_limit hx (mv_limit hg hv)

theorem head_limit (d : SpatialPoint →L[ℝ] ℝ) (ha : Tendsto a₀ atTop (𝓝 y)) :
    Tendsto (fun n => head d (a₀ n)) atTop (𝓝 (head d y)) :=
  tendsto_const_nhds.sub ((saddle_smooth 0 d).continuous.continuousAt.tendsto.comp ha)

theorem gradient_limit (hp : Tendsto a₀ atTop (𝓝 y)) (d : SpatialPoint →L[ℝ] ℝ)
    (p : SpatialPoint) :
    Tendsto (fun n => grad (saddle p d) (a₀ n)) atTop (𝓝 (grad (saddle p d) y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [grad,pd_saddle]
  have hi : Tendsto (fun n => a₀ n i) atTop (𝓝 (y i)) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousAt.tendsto.comp hp
  exact ((hi.sub_const _).const_mul _).sub
    (((d.continuous.continuousAt.tendsto.comp (hp.sub_const p)).const_mul _).mul_const _)

theorem length_limit (d : SpatialPoint →L[ℝ] ℝ) (hg : Tendsto g atTop (𝓝 G))
    (ha : Tendsto a₀ atTop (𝓝 y)) :
    Tendsto (fun n => length (g n) d (a₀ n)) atTop (𝓝 (length G d y)) :=
  ((head_limit d ha).pow 4 |>.add (bil_limit hg (gradient_limit ha d 0)
    (gradient_limit ha d 0))).sqrt

theorem slope_limit (d : SpatialPoint →L[ℝ] ℝ) (hg : Tendsto g atTop (𝓝 eye))
    (ha : Tendsto a₀ atTop (𝓝 y)) (hy : d y = 0) :
    Tendsto (fun n => projectedSlope (g n) d (a₀ n)) atTop (𝓝 (projectedSlope eye d y)) :=
  ((length_limit d hg ha).inv₀ (length_flat hy).ne').smul
    (mv_limit hg (gradient_limit ha d 0))

theorem inverse_limit (hD : Normalized D p) (hp : Tendsto a₀ atTop (𝓝 p)) :
    Tendsto (fun n => invAt D (a₀ n)) atTop (𝓝 eye) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [← hD.orth]
  exact (hD.metric i j).smooth.continuousAt.tendsto.comp hp

theorem bent_limit (hD : Normalized D p) (hp : Tendsto a₀ atTop (𝓝 p))
    (d : SpatialPoint →L[ℝ] ℝ) :
    Tendsto (fun n => bent D p d (a₀ n)) atTop (𝓝 (bent D p d p)) := by
  simp only [bent,hess_saddle]
  refine tendsto_const_nhds.sub (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_finsetSum Finset.univ fun k _ => ?_)
  exact ((hD.christ k i j).smooth.continuousAt.tendsto.comp hp).mul
    (tendsto_pi_nhds.mp (gradient_limit hp d p) k)

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
