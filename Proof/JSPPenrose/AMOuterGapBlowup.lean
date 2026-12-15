import JSPPenrose.AMOuterGapJet

/-! Extrinsic cutoff version of the blow-up exclusion theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

variable {h d f : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r R a e m ν : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}

variable {D : Background} {C : V₂} {b : ℝ}

theorem Arrives.gap_excluded (Z : Arrives L h
    (baseBlend e (angle h (vseq L) (aseq L))) A T y C U N w l b)
    (HD : Normalized D p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt D (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0)
    (hn : ∀ n, intensity (L n) (h n) = 1) (he : Lim e 0) (hp : ∀ n, 0 < e n)
    (hgap : Lim (fun n => f n (x n) - a n) 0)
    (hm : ∀ n, 0 < gap p (R n) (a n) (f n) (x n)) (hw : Lim (fun n => r n / gap p (R n) (a n) (f n) (x n)) 0)
    (hmax : ∀ n, IsLocalMax (restricted p (R n) (a n) (e n) (f n)) (x n)) : False := by
  have S := Z.patch H
  obtain ⟨_,G⟩ := S.equation HD H hs hx hr hu ht hd hv
  exact G.exclude (Z.positive hn) (Eventually.of_forall fun n => (H n).flat)
    (S.gapRatio H hx hr hgap hm hw) he (Eventually.of_forall hp)
    Z.snd_nhds.snd_nhds.snd_nhds.snd_nhds
    (Eventually.of_forall fun n => restricted_localMax n (H n) (hmax n))

theorem exclude_gap_sequence (HD : Normalized D p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt D (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0)
    (hn : ∀ n, intensity (L n) (h n) = 1) (he : Lim e 0) (hp : ∀ n, 0 < e n)
    (hgap : Lim (fun n => f n (x n) - a n) 0)
    (hm : ∀ n, 0 < gap p (R n) (a n) (f n) (x n)) (hw : Lim (fun n => r n / gap p (R n) (a n) (f n) (x n)) 0)
    (hmax : ∀ n, IsLocalMax (restricted p (R n) (a n) (e n) (f n)) (x n)) : False := by
  let b := baseBlend e (angle h (vseq L) (aseq L))
  have h0 (n : ℕ) : 0 ≤ b n := blend_nonneg (hp n) _
  have h1 (n : ℕ) : b n ≤ 1 := blend_le_one (hp n) _
  obtain ⟨⟨⟨A,T⟩,⟨y,C⟩,⟨U,N⟩,⟨w,l⟩,B⟩,σ,hσ,hz⟩ := sample_exists hn h0 h1
  have ha := hσ.tendsto_atTop
  have Z : Arrives (L ∘ σ) (h ∘ σ) (baseBlend (e ∘ σ) (angle (h ∘ σ) (vseq (L ∘ σ)) (aseq (L ∘ σ))))
      A T y C U N w l B := hz
  exact Z.gap_excluded (a:=a ∘ σ) (x:=x ∘ σ) (r:=r ∘ σ) (R:=R ∘ σ) (f:=f ∘ σ)
    (m:=m ∘ σ) (ν:=ν ∘ σ) HD (fun n => H (σ n)) (fun n => hs (σ n))
    (fun i => (hx i).comp ha) (hr.comp ha) (hu.comp ha) (ht.comp ha)
    (hd.comp ha) (hv.comp ha) (fun n => hn (σ n)) (he.comp ha)
    (fun n => hp (σ n)) (hgap.comp ha) (fun n => hm (σ n)) (hw.comp ha) (fun n => hmax (σ n))

end JSPPenrose.AMOuter.Curvature
