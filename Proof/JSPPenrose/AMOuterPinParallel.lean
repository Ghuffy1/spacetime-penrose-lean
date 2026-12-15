import JSPPenrose.AMOuterPinGap
import JSPPenrose.AMOuterPinCover

/-! Disjoint pairs of central level graphs cannot remain farther apart than the height sampling scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets Slab

def levels (F : Seq) (h : ℕ → ℝ) (t : ℝ) (n : ℕ) := {z | F n z = h n + t}

structure Net (D : Background) (p : SpatialPoint) (F : Seq) (ν h η : ℕ → ℝ) (M : ℝ) : Prop where
  norm : Normalized D p
  positive : ∀ n, 0 < η n
  lim : Lim η 0
  near : ∃ r > 0, ∀ᶠ n in atTop,
    (∀ z ∈ closedBall p r, DoubleLower D (F n) (ν n) M z) ∧
    ∀ z ∈ ball p r, MiddleFree (F n) (h n) (η n) z

variable {p : SpatialPoint} {x y : ℕ → SpatialPoint}
    {e l : I} {r R s M : ℝ} {a b : Field} {A C F : Seq}
    {ν h η : ℕ → ℝ} {D : Background} {i : ℕ → ℕ}

theorem levels_disjoint (F : Seq) (h : ℕ → ℝ) (n : ℕ) :
    Disjoint (levels F h 0 n) (levels F h 1 n) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change F n z = h n + 0 at hz
  change F n z = h n + 1 at hz'
  linarith

theorem Net.no_gap (H : Net D p F ν h η M)
    (P : Panel p (levels F h 0) i e r A a) (Q : Panel p (levels F h 1) i l R C b)
    (hi : Tendsto i atTop atTop) (hy : Tendsto y atTop (𝓝 p))
    (h₀ : ∀ᶠ n in atTop, C n (y n) = 0) (hs : |s| = 1)
    (hg : ∀ᶠ n in atTop, 100 * η (i n) < s * A n (y n)) : False := by
  let d := s • fderiv ℝ a p
  have hd : HasFDerivAt (fun z => s * a z) d p := P.smooth.diff.hasFDerivAt.const_mul s
  have he : |d (spatialDirection e)| = 1 := by
    change |s * pd e a p| = 1
    rw [P.direction,mul_one,hs]
  have hs0 : s ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  have hm := P.paired_sign Q (Eventually.of_forall fun _ => levels_disjoint F h _) hy h₀
    (hg.mono fun n hn => (mul_pos (by norm_num) (H.positive _)).trans hn)
  have hc := Q.toPlate.tangent hd hm
  have hα : d (spatialDirection l) ≠ 0 := by
    intro hne
    rw [hne] at hc
    simp only [zero_mul] at hc
    have hzero := hc.fderiv
    rw [fderiv_const_apply] at hzero
    rw [← hzero] at he
    norm_num at he
  obtain ⟨δ,hδ,hfill⟩ := slab_radius H.norm he M
  obtain ⟨r₁,hr₁,h₁⟩ := P.scaled_caps hd hs0 hδ
  obtain ⟨r₂,hr₂,h₂⟩ := Q.scaled_caps hc hα hδ
  obtain ⟨r₀,hr₀,hnear⟩ := H.near
  let t := min δ (min r₁ (min r₂ (min (r₀/2) (min r R))))
  have ht : 0 < t := lt_min hδ (lt_min hr₁ (lt_min hr₂
    (lt_min (half_pos hr₀) (lt_min P.pos Q.pos))))
  have ht' : t ≤ δ ∧ t ≤ r₁ ∧ t ≤ r₂ ∧ t ≤ r₀/2 ∧ t ≤ r ∧ t ≤ R := by
    simp only [← le_min_iff]; exact le_rfl
  obtain ⟨hδ',hr₁',hr₂',hr₀',hr,hR⟩ := ht'
  have he' : Lim (fun n => 20 * η (i n)) 0 := by
    simpa only [Lim,Function.comp_apply,mul_zero] using (H.lim.comp hi).const_mul (20:ℝ)
  have hall := (h₁ t ht hr₁').and ((h₂ t ht hr₂').and ((hi.eventually hnear).and
    ((hy.eventually (ball_mem_nhds p (show 0 < t/4 by positivity))).and
      ((he'.eventually (ge_mem_nhds (show 0 < t/4 by positivity))).and
        (P.lip.and (Q.lip.and (h₀.and hg)))))))
  obtain ⟨n,⟨hP,hP'⟩,⟨hQ,hQ'⟩,⟨hl,hm'⟩,hyn,hen,hla,hlb,hz,hgn⟩ := hall.exists
  obtain ⟨v,hv,hv₁,hv₂,hv₃⟩ := gap_ball (H.positive (i n)) (by positivity : 0 < t/4) hyn hen
    (fun z hz => hm' z (ball_subset_ball (by linarith) hz)) (by linarith : 2*(t/4) ≤ r)
    (by linarith : 2*(t/4) ≤ R) hla hlb hs hα hz (Q.affine n) hgn
  refine (not_le_of_gt hv₃) (hfill t ht hδ' _ _ _ (ν (i n)) _ hQ hP
    (fun z hz => hl z (closedBall_subset_closedBall (by linarith) hz)) ?_ v
    (ball_subset_ball (by linarith) hv) hv₁ hv₂)
  intro z hz h0
  rcases h0 with h0|h0
  · have h1 : F (i n) z = h (i n)+1 := hQ' z hz h0
    simp [h1]
  · have h1 : F (i n) z = h (i n)+0 := hP' z hz h0
    simp [h1]

end Pinning

end JSPPenrose.AMOuter.Curvature
