import JSPPenrose.ExteriorSecondCorrection

/-! The height differs from the second field by a term whose first and second derivatives decay faster than the leading terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

def heightCorrection (n : ℝ) (hn : 0 < n) (s : State) := ht n hn s - zValue s

theorem heightCorrection_flat (n : ℝ) (hn : 0 < n) :
    ContDiffAt ℝ 3 (heightCorrection n hn) (flat 0) ∧
      fderiv ℝ (heightCorrection n hn) (flat 0) = 0 := by
  have a := (ht_smooth n hn 0).of_le (m:=3) (by simp)
  have b := z_smooth.contDiffAt (x:=flat 0) |>.of_le (m:=3) (by simp)
  refine ⟨a.sub b,?_⟩
  unfold heightCorrection
  rw [fderiv_fun_sub (a.differentiableAt (by norm_num))
    (b.differentiableAt (by norm_num)),ht_flat_derivative,sub_self]

theorem RegularEnd.height_correction (h : RegularEnd U D (1/2))
    (hs : ∀ i, SlowRate (fun y => ‖y‖) (1/2+1)
      (fun y => fderiv ℝ U.state y (spatialDirection i)))
    {t : SpatialPoint → ℝ} (he : t =ᶠ[cocompact SpatialPoint] (ht D.n D.hn ∘ U.state)) :
    (∀ i, EndSmall 2 (partialD i (fun x => t x - U.z x))) ∧
    ∀ i j, EndSmall 3 (partialD i (partialD j (fun x => t x - U.z x))) := by
  obtain ⟨hc,hz⟩ := heightCorrection_flat D.n D.hn
  have h₀ : (heightCorrection D.n D.hn ∘ U.state) =ᶠ[cocompact SpatialPoint]
      (fun x => t x - U.z x) := he.mono fun _ hx => congrArg (·-_) hx.symm
  have h₁ (i) : SlowRate (fun y => ‖y‖) 2 (partialD i (fun x => t x - U.z x)) := by
    apply (h.correction hs hc hz i).congr
    filter_upwards [far_nhds h₀] with x hx
    change (heightCorrection D.n D.hn ∘ U.state) =ᶠ[𝓝 x] (fun y => t y - U.z y) at hx
    unfold partialD
    rw [hx.fderiv_eq]
  refine ⟨fun i => (h₁ i).value,fun i j => ?_⟩
  rw [show (3:ℝ) = 2+1 by norm_num]
  exact (h₁ j).radius_derivative i

end JSPPenrose.FixedProfileJet.Exterior
