import JSPPenrose.AMOuterRotatedJet

/-! Smooth ambient coefficients and ellipticity on a fixed coordinate ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ}
    {F G : Seq} {D : Background} {L : Plane} {P : Perturbation}
    {u t ν : ℕ → ℝ} {T U : Set SpatialPoint}

variable {f g : Field} {p z : SpatialPoint} {r R a b : ℝ}

structure RegularZone (D : Background) (L : Plane) (U : Set SpatialPoint) : Prop where
  background : RegularBackground D U
  sym : ∀ y ∈ U, Sym (invAt D y)
  norm : ∀ y ∈ U, ∀ v, 0 < Wsq (invAt D y) v
  tangent : ∀ y ∈ U, ∀ X, d₁ X X ≤ 16 →
    1/2 ≤ ambientLength L X (invAt D y) ∧ coercive (tangentInv L X (invAt D y)) (1/32)

theorem regular_zone (h : Normalized D p)
    (hs : ∀ᶠ y in 𝓝 p, Sym (invAt D y)) (L : Plane) :
    ∃ R > 0, RegularZone D L (closedBall p R) := by
  have he : invAt D p = eye := funext fun i => funext fun j => h.orth i j
  have hm : Tendsto (invAt D) (𝓝 p) (𝓝 eye) := by
    rw [← he,tendsto_pi_nhds]
    exact fun i => tendsto_pi_nhds.mpr fun j => (h.metric i j).smooth.continuousAt
  have hp : coercive eye 1 := fun v => by rw [bil_eye,one_mul]
  have hx := hm.eventually (coercive_near hp (show (1:ℝ)/2 < 1 by norm_num))
  have ht := hm.eventually (tangent_near L)
  have hi := eventually_all.mpr fun i => eventually_all.mpr fun j => (h.metric i j).near
  have hc := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => (h.christ i j k).near
  have hk := eventually_all.mpr fun i => eventually_all.mpr fun j => (h.smoothK i j).near
  obtain ⟨R,hR,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hs.and (hx.and (ht.and (hi.and (hc.and hk)))))
  refine ⟨R,hR,⟨fun i j y hy => (hU hy).2.2.2.1 i j,
    fun i j k y hy => (hU hy).2.2.2.2.1 i j k,
    fun i j y hy => (hU hy).2.2.2.2.2 i j⟩,
    fun y hy => (hU hy).1,?_,fun y hy => (hU hy).2.2.1⟩
  intro y hy v
  exact add_pos_of_pos_of_nonneg one_pos
    ((mul_nonneg (by norm_num) (d₁_nonneg v)).trans ((hU hy).2.1 v))

theorem RegularZone.rotated (h : RegularZone D L U) (ha : 0 ≤ a)
    (hg : OnGraph f (fun _ => p) (fun _ => 1) (fun _ => L) (fun _ => g) 0 z)
    (hn : 0 < num L (grad g z)) (hs : d₁ (grad g z) (grad g z) ≤ 16)
    (hu : site p L g z ∈ U) (he : chartPDE D f a b (site p L g z)) :
    RotatedJet D L p f g a b z := by
  have ht := h.tangent _ hu _ hs
  exact ⟨hg,hn,ht.1,frameOp_lower (by norm_num) ht.2 ha hn
    ((show (0:ℝ)<1/2 by norm_num).trans_le ht.1),h.sym _ hu,h.norm _ hu _,he⟩

end Higher

end JSPPenrose.AMOuter.Curvature
