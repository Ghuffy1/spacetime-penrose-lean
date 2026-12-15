import JSPPenrose.AMOuterHessianCoercive

/-! Continuation of a smooth branch of a scalar implicit equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

abbrev Relation := SpatialPoint → ℝ → Prop

namespace Continuation

def Branch (R : Relation) (U : Set SpatialPoint) (g : Field) :=
  ∀ x ∈ U, Germ g x ∧ R x (g x)

structure Local (R : Relation) : Prop where
  lift : ∀ x b, R x b → ∃ r : ℝ, 0 < r ∧ ∃ g : Field, g x = b ∧ Branch R (ball x r) g
  unique : ∀ x b, R x b → ∀ᶠ q : SpatialPoint × ℝ × ℝ in 𝓝 (x,b,b),
    R q.1 q.2.1 → R q.1 q.2.2 → q.2.1 = q.2.2

variable {R : Relation} {g h : Field} {p x y : SpatialPoint} {r s t a b : ℝ}
    {U V : Set SpatialPoint}

theorem Branch.mono (h : Branch R U g) (hs : V ⊆ U) : Branch R V g :=
  fun x hx => h x (hs hx)

theorem Local.equal_near (A : Local R) (hg : Branch R U g) (hh : Branch R U h)
    (hu : U ∈ 𝓝 x) (he : g x = h x) : g =ᶠ[𝓝 x] h := by
  have hx := mem_of_mem_nhds hu
  have hc : ContinuousAt (fun y => (y,g y,h y)) x :=
    continuousAt_id.prodMk ((hg x hx).1.smooth.continuousAt.prodMk (hh x hx).1.smooth.continuousAt)
  have ht : Tendsto (fun y => (y,g y,h y)) (𝓝 x) (𝓝 (x,g x,g x)) := by
    simpa only [he] using hc.tendsto
  filter_upwards [hu,ht.eventually (A.unique x (g x) (hg x hx).2)] with y hy hz
  exact hz (hg y hy).2 (hh y hy).2

theorem Local.equal (A : Local R) (hg : Branch R U g) (hh : Branch R U h)
    (hu : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U) (he : g x = h x) : EqOn g h U := by
  let P := {y ∈ U | g y = h y}
  let N := {y ∈ U | g y ≠ h y}
  have hp : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    exact inter_mem (hu.mem_nhds hy.1) (A.equal_near hg hh (hu.mem_nhds hy.1) hy.2)
  have hn : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    have hcy : ContinuousAt (fun z => g z - h z) y :=
      (hg y hy.1).1.smooth.continuousAt.sub (hh y hy.1).1.smooth.continuousAt
    filter_upwards [hu.mem_nhds hy.1,hcy.eventually_ne (sub_ne_zero.mpr hy.2)] with z hz hv
    exact ⟨hz,sub_ne_zero.mp hv⟩
  have h := hs.subset_left_of_subset_union hp hn
    (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2)) (fun _ hy =>
      (eq_or_ne _ _).imp (fun eq => ⟨hy,eq⟩) (fun ne => ⟨hy,ne⟩))
        ⟨x,hx,hx,he⟩
  exact fun _ hy => (h hy).2

theorem Local.overlap (A : Local R) (hg : Branch R (ball x r) g)
    (hh : Branch R (ball y s) h)
    (hp : p ∈ ball x r ∩ ball y s) (he : g p = h p) :
    EqOn g h (ball x r ∩ ball y s) :=
  A.equal (hg.mono inter_subset_left) (hh.mono inter_subset_right)
    (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hp he

end Continuation

end JSPPenrose.AMOuter.Curvature
