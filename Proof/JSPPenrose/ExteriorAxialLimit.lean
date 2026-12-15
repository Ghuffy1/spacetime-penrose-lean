import JSPPenrose.ExteriorRadialAxial

/-! The two strict signs persist along an escaping subsequence independently of the lapse and capillarity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem some_axial_sign {g : TensorField} {x : ℕ → SpatialPoint} {d : ℝ}
    (hd : 0 < d) (hd' : d < 1) (hp : ∀ i, 0 < ‖x i‖)
    (hg : Tendsto (fun i => g (x i)) atTop (𝓝 1))
    (hΓ : Tendsto (fun i => scaledΓ g (x i)) atTop (𝓝 0)) :
    ∃ i, radialForm d (g (x i))⁻¹ (direction (x i)) (scaledΓ g (x i)) < 0 ∧
      0 < radialForm d (axis (g (x i))⁻¹ (direction (x i))) (direction (x i)) (scaledΓ g (x i)) := by
  have hmem (i) : direction (x i) ∈ sphere (0:SpatialPoint) 1 := by
    simpa only [mem_sphere,dist_zero_right] using direction_norm (hp i)
  obtain ⟨v,hv,φ,hφ,hv'⟩ := (isCompact_sphere _ _).tendsto_subseq hmem
  have hv1 : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
  have hi : ContinuousAt (fun G : CovariantTensor => G⁻¹) 1 :=
    (inv_smooth (g:=id) (p:=1) contDiffAt_id (by simp)).continuousAt
  have h : Tendsto (fun i => (g (x (φ i)))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using hi.tendsto.comp (hg.comp hφ.tendsto_atTop)
  have a := (axis_continuous.tendsto _).comp (h.prodMk_nhds hv')
  have z := hv'.prodMk_nhds (hΓ.comp hφ.tendsto_atTop)
  have t := ((radialForm_continuous d).tendsto _).comp (h.prodMk_nhds z)
  have u := ((radialForm_continuous d).tendsto _).comp (a.prodMk_nhds z)
  obtain ⟨h₁,h₂⟩ := radialForm_flat d hv1
  have hn : radialForm d 1 v 0 < 0 := by rw [h₁]; linarith only [hd']
  have hx : 0 < radialForm d (axis 1 v) v 0 := by rw [h₂]; linarith only [hd]
  obtain ⟨i,ha,hb⟩ := ((t.eventually_lt_const hn).and (u.eventually_const_lt hx)).exists
  exact ⟨φ i,ha,hb⟩

end JSPPenrose.FixedProfileJet.Exterior
