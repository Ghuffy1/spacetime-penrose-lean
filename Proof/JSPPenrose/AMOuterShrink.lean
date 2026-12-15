import JSPPenrose.AMOuterPullback

/-! Smooth fixed background fields pulled back to shrinking graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Shrink (v : ℕ → V₁) (d : Seq) (X : I → Seq) (p : SpatialPoint) : Prop where
  jet : ∀ i, J₂ (X i) (p i) 0 0
  move : ∀ i, J₁ (trans v d (X i)) 0 0

variable {v : ℕ → V₁} {d : Seq} {X : I → Seq} {p : SpatialPoint} {f : Field}

def pull (X : I → Seq) (f : Field) : Seq := fun n z => f (atPoint X n z)

theorem Shrink.centre (S : Shrink v d X p) :
    Tendsto (fun n => atPoint X n 0) atTop (𝓝 p) := by
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    ((S.jet i).val).smul (tendsto_const_nhds (x:=spatialDirection i))
  rw [spatial_sum] at hl
  exact hl.congr' (Eventually.of_forall fun _ => spatial_sum _)

theorem Shrink.reg (S : Shrink v d X p) : ∀ᶠ n in atTop, ∀ i, Germ (X i n) 0 :=
  eventually_all.mpr fun i => (S.jet i).reg

theorem Shrink.first (S : Shrink v d X p) (hf : Germ f p) :
    J₁ (pull X f) (f p) 0 := by
  have hr := S.reg.and (S.centre.eventually hf.near)
  refine ⟨hr.mono fun _ hn => atPoint_germ hn.1 hn.2,
    hf.smooth.continuousAt.tendsto.comp S.centre,fun i => ?_⟩
  have he := tendsto_finsetSum Finset.univ fun j _ =>
    ((hf.pdiff j).smooth.continuousAt.tendsto.comp S.centre).mul ((S.jet j).pdlim i)
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at he
  refine he.congr' ?_
  filter_upwards [hr] with n hn
  exact (pd_atPoint hn.1 hn.2 i).symm

theorem Shrink.second (S : Shrink v d X p) (hf : Germ f p) :
    J₂ (pull X f) (f p) 0 0 := by
  refine ⟨S.first hf,fun i => ?_⟩
  have he := J₁.sum fun j => (S.first (hf.pdiff j)).mul_zero ((S.jet j).derivative i)
  simp only [Finset.sum_const_zero] at he
  refine he.congr ?_
  filter_upwards [S.reg,S.centre.eventually hf.near] with n hn kn
  have hr := (atPoint_smooth hn).continuousAt.eventually kn.near
  filter_upwards [eventually_all.mpr fun i => (hn i).near,hr] with z hz kz
  exact (pd_atPoint hz kz i).symm

theorem Shrink.translated (S : Shrink v d X p) (hf : Germ f p) :
    J₁ (trans v d (pull X f)) 0 0 := by
  have he := J₁.sum fun j => (S.first (hf.pdiff j)).mul_zero (S.move j)
  simp only [Finset.sum_const_zero] at he
  refine he.congr ?_
  filter_upwards [S.reg,S.centre.eventually hf.near] with n hn kn
  have hr := (atPoint_smooth hn).continuousAt.eventually kn.near
  filter_upwards [eventually_all.mpr fun i => (hn i).near,hr] with z hz kz
  exact (trans_atPoint hz kz).symm

theorem Shrink.control (S : Shrink v d X p) (hf : Germ f p) : Controlled v d (pull X f) :=
  controlled (S.second hf) (S.translated hf)

theorem Shrink.vanish (S : Shrink v d X p) (hf : Germ f p) (hz : f p = 0) :
    Vanish v d (pull X f) := ⟨(S.second hf).rewrite hz rfl rfl,S.translated hf⟩

end JSPPenrose.AMOuter.Curvature
