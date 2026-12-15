import JSPPenrose.BrayHalfLine

/-! Two-point rearrangement across an affine hyperplane not passing through the origin. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

structure Mirror where
  turn : SpatialPoint → SpatialPoint
  rigid : Isometry turn
  twice : Function.Involutive turn
  fixed : ∀ z, ‖z‖ = ‖turn z‖ → turn z = z
  preserve : MeasurePreserving turn volume volume

namespace Mirror
open scoped InnerProductSpace

theorem exists_turn {x y : SpatialPoint} (h : ‖x‖ < ‖y‖) :
    ∃ J : Mirror, J.turn x = y := by
  let n := y - x
  have hn : 0 < ‖n‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h.ne (congrArg norm he.symm))))
  let c := (‖y‖^2 - ‖x‖^2) / ‖n‖^2
  have hc : 0 < c := div_pos (by nlinarith [norm_nonneg x]) hn
  let L := (ℝ ∙ n)ᗮ.reflection
  let F := fun z => c • n + L z
  have hLn : L n = -n := Submodule.reflection_orthogonalComplement_singleton_eq_neg n
  have hF (z : SpatialPoint) :
      F z = z + (c - (2*⟪n,z⟫_ℝ)/‖n‖^2) • n := by
    dsimp only [F,L]
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    change c • n + -((2:ℕ) • ((⟪n,z⟫_ℝ/‖n‖^2) • n) - z) = _
    rw [two_smul,← add_smul,← two_mul,← mul_div_assoc,sub_smul]
    abel
  have ht : Function.Involutive F := by
    intro z
    change c • n + L (c • n + L z) = z
    rw [map_add,map_smul,hLn,smul_neg,show L (L z) = z from
      Submodule.reflection_involutive _ z]
    abel
  have hi : Isometry F := by
    apply Isometry.of_dist_eq
    intro z w
    exact (dist_add_left _ _ _).trans (L.isometry.dist_eq _ _)
  have hf : ∀ z, ‖z‖ = ‖F z‖ → F z = z := by
    intro z hz
    rw [hF]
    have hk : ⟪n,L z⟫_ℝ = -⟪n,z⟫_ℝ := by
      have hm : ⟪L n,L z⟫_ℝ = ⟪n,z⟫_ℝ := L.inner_map_map _ _
      rw [hLn,inner_neg_left] at hm
      linarith
    have he := congrArg (fun a : ℝ => a^2) hz
    change ‖z‖^2 = ‖c • n + L z‖^2 at he
    rw [norm_add_sq_real, real_inner_smul_left,hk,L.norm_map,norm_smul,mul_pow,
      Real.norm_of_nonneg hc.le] at he
    have he' : c*‖n‖^2 = 2*⟪n,z⟫_ℝ :=
      mul_left_cancel₀ hc.ne' (by linarith only [he] :
        c*(c*‖n‖^2) = c*(2*⟪n,z⟫_ℝ))
    rw [← he',mul_div_cancel_right₀ _ hn.ne',sub_self,zero_smul,add_zero]
  refine ⟨⟨F,hi,ht,hf,(measurePreserving_add_left volume (c • n)).comp L.measurePreserving⟩,?_⟩
  change F x = y
  rw [hF]
  have hxy : n + x = y := sub_add_cancel y x
  have he := norm_add_sq_real n x
  rw [hxy] at he
  have hk : c - (2*⟪n,x⟫_ℝ)/‖n‖^2 = 1 := by
    unfold c
    rw [← sub_div,div_eq_iff hn.ne']
    linarith only [he]
  rw [hk,one_smul,add_comm,hxy]

variable (J : Mirror)

def sort (f : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  if ‖x‖ ≤ ‖J.turn x‖ then max (f x) (f (J.turn x)) else min (f x) (f (J.turn x))

theorem near (f : SpatialPoint → ℝ) {x : SpatialPoint} (hx : ‖x‖ ≤ ‖J.turn x‖) :
    J.sort f x = max (f x) (f (J.turn x)) := ite_eq_left hx

theorem far (f : SpatialPoint → ℝ) {x : SpatialPoint} (hx : ‖J.turn x‖ ≤ ‖x‖) :
    J.sort f x = min (f x) (f (J.turn x)) := by
  rcases hx.eq_or_lt with he|hlt
  · simp [sort,J.fixed x he.symm]
  · exact ite_eq_right (not_le.mpr hlt)

theorem pair (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    J.sort f x + J.sort f (J.turn x) = f x + f (J.turn x) := by
  rcases le_total ‖x‖ ‖J.turn x‖ with hx|hx
  · rw [J.near _ hx,J.far _ (by rwa [J.twice x]),J.twice x,min_comm,max_add_min]
  · rw [J.far _ hx,J.near _ (by rwa [J.twice x]),J.twice x,max_comm,min_add_max]

theorem select (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    J.sort f x = f x ∨ J.sort f x = f (J.turn x) := by
  unfold sort
  split
  · exact max_choice _ _
  · exact min_choice _ _

theorem unchanged (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    J.sort f x = f x ↔ J.sort f (J.turn x) = f (J.turn x) := by
  constructor <;> intro h <;> linarith only [h,J.pair f x]

theorem lipschitz {f : SpatialPoint → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (J.sort f) := by
  have hg : LipschitzWith L (f ∘ J.turn) := by simpa using hf.comp J.rigid.lipschitzWith
  have hn (x y : SpatialPoint) (hx : ‖x‖ ≤ ‖J.turn x‖) (hy : ‖y‖ ≤ ‖J.turn y‖) :
      dist (J.sort f x) (J.sort f y) ≤ L * dist x y := by
    rw [J.near _ hx,J.near _ hy]
    simpa only [max_self,Function.comp_apply] using (hf.max hg).dist_le_mul x y
  have hs (x y : SpatialPoint) (hx : ‖J.turn x‖ ≤ ‖x‖) (hy : ‖J.turn y‖ ≤ ‖y‖) :
      dist (J.sort f x) (J.sort f y) ≤ L * dist x y := by
    rw [J.far _ hx,J.far _ hy]
    simpa only [max_self,Function.comp_apply] using (hf.min hg).dist_le_mul x y
  have hd (x y : SpatialPoint) (hx : ‖x‖ ≤ ‖J.turn x‖) (hy : ‖J.turn y‖ ≤ ‖y‖) :
      dist (J.sort f x) (J.sort f y) ≤ L * dist x y := by
    let w : ℝ → SpatialPoint := AffineMap.lineMap x y
    have hw : Continuous w := by
      show Continuous (fun t : ℝ => AffineMap.lineMap x y t)
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    have hc : Continuous (fun t : ℝ => ‖w t‖ - ‖J.turn (w t)‖) :=
      hw.norm.sub (J.rigid.continuous.comp hw).norm
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show (0:ℝ) ∈ Icc (‖w 0‖ - ‖J.turn (w 0)‖) (‖w 1‖ - ‖J.turn (w 1)‖) by
        simpa [w,sub_nonpos,sub_nonneg] using And.intro hx hy)
    have he' := sub_eq_zero.mp he
    have hxy : dist x (w t) + dist (w t) y = dist x y := by
      rw [show w t = AffineMap.lineMap x y t by rfl,dist_left_lineMap,dist_lineMap_right]
      rw [Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    exact (dist_triangle _ (J.sort f (w t)) _).trans
      ((add_le_add (hn _ _ hx he'.le) (hs _ _ he'.ge hy)).trans_eq
        (by rw [← mul_add,hxy]))
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rcases le_total ‖x‖ ‖J.turn x‖ with hx|hx <;>
    rcases le_total ‖y‖ ‖J.turn y‖ with hy|hy
  · exact hn _ _ hx hy
  · exact hd _ _ hx hy
  · rw [dist_comm,dist_comm x y]
    exact hd _ _ hy hx
  · exact hs _ _ hx hy

end Mirror

end JSPPenrose.BrayHalf

