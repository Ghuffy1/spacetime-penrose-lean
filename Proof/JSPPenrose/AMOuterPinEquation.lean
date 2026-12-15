import JSPPenrose.AMOuterPinShrink
import JSPPenrose.AMOuterBlowup

/-! Exclusion of normalized blowup jets for vanishing second fundamental forms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

variable {L : ℕ → Plane} {h f : Seq} {e r R ν m : ℕ → ℝ} {x : ℕ → SpatialPoint}
    {A C U : V₂} {T : V₃} {y N w : V₁} {l b : ℝ} {D : Background} {p : SpatialPoint}

variable {Ω : Set SpatialPoint} {Ξ : Family}

theorem graph_equation (S : Patch L h (angle h (vseq L) (aseq L)) A T y
    (C - sqMat A) w l U N) (HD : Normalized D p) (hk : Null Ω Ξ) (hΩ : Ω ∈ 𝓝 p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt (vary D Ξ n) (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0) :
    ∃ M, Gauge M h (angle h (vseq L) (aseq L)) (vseq L) (aseq L)
      A T y (C - sqMat A) w l := by
  let d := angle h (vseq L) (aseq L)
  let t := fun n => r n ^ 2 * m n
  let u := fun n => r n * m n * f n (x n)
  have he (n : ℕ) : d n 0 = cosine (grad (f n) (x n)) := (H n).num
  have hd' : Lim (fun n => t n / d n 0) 0 := by simp only [he,t]; exact hd
  have hv' : Fades ν d := by unfold Fades; simp only [he]; exact hv
  have hP := small S HD hk hΩ hr hx hu ht hd'
  refine ⟨_,hP.gauge S.toSlopes hv' <| Eventually.of_forall fun n => ?_⟩
  have G := (H n).onGraph
  have hp : 0 < num (L n) (grad (h n) 0) := (H n).num_pos
  have hc := (atPoint_smooth (X:=position x r L h) (germ_position (H n).reg)).continuousAt
  have ht' : ∀ᶠ z in 𝓝 (localMap x r L h n 0), SolutionAt (vary D Ξ n) (f n) (ν n) (m n) z := by
    rw [centre_value (H n).height]; exact hs n
  filter_upwards [G.near,G.pos_near hp,hc.eventually ht'] with z hz hk hq
  exact hz.transformed (D:=vary D Ξ n) (u:=u) (t:=t) (ν:=ν) hk hq.1 hq.2.1 hq.2.2 rfl rfl

theorem excluded (Z : Arrives L h
    (baseBlend e (angle h (vseq L) (aseq L))) A T y C U N w l b)
    (HD : Normalized D p) (hk : Null Ω Ξ) (hΩ : Ω ∈ 𝓝 p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt (vary D Ξ n) (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0)
    (hn : ∀ n, intensity (L n) (h n) = 1) (he : Lim e 0) (hp : ∀ n, 0 < e n)
    (hm : ∀ n, 0 < margin p (R n) (x n)) (hw : Lim (fun n => r n / margin p (R n) (x n)) 0)
    (hmax : ∀ n, IsLocalMax (localized p (R n) (e n) (f n)) (x n)) : False := by
  have S := Z.patch H
  obtain ⟨_,G⟩ := graph_equation S HD hk hΩ H hs hx hr hu ht hd hv
  exact G.exclude (Z.positive hn) (Eventually.of_forall fun n => (H n).flat)
    (S.ratio hx hr hm hw) he (Eventually.of_forall hp)
    Z.snd_nhds.snd_nhds.snd_nhds.snd_nhds
    (Eventually.of_forall fun n => weighted_localMax n (H n) (hmax n))

end Pinning

end JSPPenrose.AMOuter.Curvature
