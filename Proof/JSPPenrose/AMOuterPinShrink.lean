import JSPPenrose.AMOuterPinFields

/-! Pulling back smoothly vanishing tensor coefficients on rescaled graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

variable {U : Set SpatialPoint} {v : ℕ → V₁} {d F : Seq} {X : I → Seq} {p : SpatialPoint}

def pulled (X : I → Seq) (F : Seq) : Seq := fun n z => F n (atPoint X n z)

theorem NullField.first (h : NullField U F) (S : Shrink v d X p) (hU : U ∈ 𝓝 p) :
    J₁ (pulled X F) 0 0 := by
  have ht := S.centre.eventually hU
  have hr := S.reg.and ht
  refine ⟨hr.mono fun n hn => atPoint_germ hn.1 (h.reg n _ hn.2),
    h.value ht,fun i => ?_⟩
  have he := tendsto_finsetSum Finset.univ fun j _ =>
    ((h.pdiff j).value ht).mul ((S.jet j).pdlim i)
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at he
  refine he.congr' ?_
  filter_upwards [hr] with n hn
  exact (pd_atPoint hn.1 (h.reg n _ hn.2) i).symm

theorem NullField.second (h : NullField U F) (S : Shrink v d X p) (hU : U ∈ 𝓝 p) :
    J₂ (pulled X F) 0 0 0 := by
  refine ⟨h.first S hU,fun i => ?_⟩
  have he := J₁.sum fun j => ((h.pdiff j).first S hU).mul_zero ((S.jet j).derivative i)
  simp only [Finset.sum_const_zero] at he
  refine he.congr ?_
  filter_upwards [S.reg,S.centre.eventually hU] with n hn kn
  have hr := (atPoint_smooth hn).continuousAt.eventually (h.reg n _ kn).near
  filter_upwards [eventually_all.mpr fun i => (hn i).near,hr] with z hz kz
  exact (pd_atPoint hz kz i).symm

theorem NullField.control (h : NullField U F) (S : Shrink v d X p) (hU : U ∈ 𝓝 p) :
    Controlled v d (pulled X F) := by
  refine controlled (h.second S hU) (c:=0) (u:=0) ?_
  have he := J₁.sum fun j => ((h.pdiff j).first S hU).mul_zero (S.move j)
  simp only [Finset.sum_const_zero] at he
  refine he.congr ?_
  filter_upwards [S.reg,S.centre.eventually hU] with n hn kn
  have hr := (atPoint_smooth hn).continuousAt.eventually (h.reg n _ kn).near
  filter_upwards [eventually_all.mpr fun i => (hn i).near,hr] with z hz kz
  exact (trans_atPoint hz kz).symm

variable {h : Seq} {L : ℕ → Plane} {x : ℕ → SpatialPoint} {r u t : ℕ → ℝ}
    {A B V : V₂} {T : V₃} {w y N : V₁} {l : ℝ} {D : Background} {Ξ : Family}

theorem small (S : Patch L h d A T y B w l V N) (H : Normalized D p)
    (hΞ : Null U Ξ) (hU : U ∈ 𝓝 p) (hr : Lim r 0)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hu : Lim u 0)
    (ht : Lim t 0) (hd : Lim (fun n => t n / d n 0) 0) :
    Small (vseq L) d (moving D Ξ L h x r u t) := by
  have hP := S.perturb H hr hx hu ht hd
  have hX := S.shrink hr hx
  have hc := Vanish.const (v:=vseq L) (d:=d) hr
  refine ⟨hP.tang,hP.mixed,hP.normal,hP.connect,fun i j => ?_,hP.press⟩
  exact Vanish.sum fun k => Vanish.sum fun l =>
    ((hc.mul ((hΞ k l).control hX hU)).mul (S.axis i k)).mul (S.axis j l)

end Pinning

end JSPPenrose.AMOuter.Curvature
