import JSPPenrose.AMOuterFrame

/-! Normalised translation differentiation of graph coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def trans (v : ℕ → V₁) (d f : Seq) : Seq :=
  fun n p => (0 - ∑ i, v n i * der f i n p) / d n p

structure JW (v : ℕ → V₁) (d f : Seq) (a : ℝ) (x : V₁) (e : ℝ) (u : V₁) : Prop
    extends J₁ f a x where
  move : J₁ (trans v d f) e u

variable {v : ℕ → V₁} {d f g : Seq} {a b e c : ℝ} {x y u w : V₁}

theorem JW.rewrite (h : JW v d f a x e u) (ha : a = b) (hx : x = y) (he : e = c) (hu : u = w) :
    JW v d f b y c w := ha ▸ hx ▸ he ▸ hu ▸ h

theorem JW.congr (h : JW v d f a x e u) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 0] g n) :
    JW v d g a x e u := by
  refine ⟨h.toJ₁.congr he,h.move.congr ?_⟩
  filter_upwards [he] with n hn
  filter_upwards [eventually_all.mpr fun i => pd_congr hn i] with p hp
  simp only [trans,der,hp]

theorem JW.const {s : ℕ → ℝ} (hs : Lim s a) : JW v d (fun n _ => s n) a 0 0 0 := by
  refine ⟨J₁.const hs,(J₁.fixed 0).congr <| Eventually.of_forall fun n => ?_⟩
  exact Eventually.of_forall fun z => by simp [trans,der,pd_const]

theorem JW.fixed (a : ℝ) : JW v d (fun _ _ => a) a 0 0 0 := .const tendsto_const_nhds

theorem JW.add (h : JW v d f a x e u) (k : JW v d g b y c w) :
    JW v d (fun n z => f n z + g n z) (a + b) (x + y) (e + c) (u + w) := by
  refine ⟨h.toJ₁.add k.toJ₁,(h.move.add k.move).congr ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  filter_upwards [hn.near,kn.near] with z hz kz
  simp only [trans,der,pd_add hz kz,mul_add,Finset.sum_add_distrib]
  ring

theorem JW.sub (h : JW v d f a x e u) (k : JW v d g b y c w) :
    JW v d (fun n z => f n z - g n z) (a - b) (x - y) (e - c) (u - w) := by
  refine ⟨h.toJ₁.sub k.toJ₁,(h.move.sub k.move).congr ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  filter_upwards [hn.near,kn.near] with z hz kz
  simp only [trans,der,pd_sub hz kz,mul_sub,Finset.sum_sub_distrib]
  ring

theorem trans_mul {n : ℕ} {p : SpatialPoint} (hf : Germ (f n) p) (hg : Germ (g n) p) :
    trans v d (fun k z => f k z * g k z) n p =
      trans v d f n p * g n p + f n p * trans v d g n p := by
  have he (i : I) : v n i * pd i (fun z => f n z * g n z) p =
      v n i * pd i (f n) p * g n p + f n p * (v n i * pd i (g n) p) := by
    rw [pd_mul hf hg]; ring
  simp only [trans,der,he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem JW.mul (h : JW v d f a x e u) (k : JW v d g b y c w) :
    JW v d (fun n z => f n z * g n z) (a * b) (b • x + a • y)
      (e * b + a * c) (b • u + e • y + (c • x + a • w)) := by
  refine ⟨h.toJ₁.mul k.toJ₁,((h.move.mul k.toJ₁).add (h.toJ₁.mul k.move)).congr ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  filter_upwards [hn.near,kn.near] with z hz kz
  exact (trans_mul hz kz).symm

theorem JW.zero_mul (h : JW v d f 0 0 0 0) (k : JW v d g b y c w) :
    JW v d (fun n z => f n z * g n z) 0 0 0 0 := by simpa using h.mul k

theorem JW.mul_zero (h : JW v d f a x e u) (k : JW v d g 0 0 0 0) :
    JW v d (fun n z => f n z * g n z) 0 0 0 0 := by simpa using h.mul k

end JSPPenrose.AMOuter.Curvature
