import JSPPenrose.AMOuterTransportOps
import JSPPenrose.AMOuterSlope

/-! Translation differentiation and the logarithm of the Euclidean angle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def angle (h : Seq) (v : ℕ → V₁) (a : ℕ → ℝ) : Seq :=
  fun n p => a n - ∑ i, v n i * der h i n p

def logCtr (d : Seq) : Seq := fun n p => Real.log (d n p) - Real.log (d n 0)

def logAngle (h d : Seq) : Seq := fun n p => logCtr d n p + correctionLog h n p

variable {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ} {n : ℕ} {p : SpatialPoint}

theorem angle_germ (hs : Germ (h n) p) : Germ (angle h v a n) p :=
  (germ_const _ _).sub (germ_sum fun i => (germ_const _ _).mul (hs.pdiff i))

theorem angle_deriv (hs : Germ (h n) p) (i : I) :
    der (angle h v a) i n p = 0 - ∑ j, v n j * sf h i j n p := by
  have hf (j : I) := (germ_const p (v n j)).mul (hs.pdiff j)
  unfold der angle
  rw [pd_sub (germ_const _ _) (germ_sum hf),pd_const]
  congr 1
  have he := partialDerivative_sum Finset.univ (fun j _ => (hf j).diff) i
  refine he.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialDerivative_mul (differentiableAt_const _) (hs.pdiff j).diff]
  change pd i (fun _ => v n j) p * _ + _ * pd i (pd j (h n)) p = _
  rw [pd_const,pd_comm hs i j,zero_mul,zero_add]

theorem angle_hess (hs : Germ (h n) p) (i j : I) :
    sf (angle h v a) i j n p = 0 - ∑ k, v n k * der (sf h i j) k n p := by
  have he : der (angle h v a) i n =ᶠ[𝓝 p] fun z => 0 - ∑ k, v n k * sf h i k n z :=
    hs.near.mono fun _ hz => angle_deriv hz i
  have hf (k : I) := (germ_const p (v n k)).mul ((hs.pdiff i).pdiff k)
  refine (pd_congr he j).self_of_nhds.trans ?_
  rw [pd_sub (germ_const _ _) (germ_sum hf),pd_const]
  congr 1
  refine (partialDerivative_sum _ (fun k _ => (hf k).diff) j).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialDerivative_mul (differentiableAt_const _) ((hs.pdiff i).pdiff k).diff]
  change pd j (fun _ => v n k) p * _ + _ * pd j (pd k (pd i (h n))) p = _
  rw [pd_const,pd_comm (hs.pdiff i) j k,zero_mul,zero_add]

theorem logCtr_germ (hd : Germ (d n) p) (hz : d n p ≠ 0) : Germ (logCtr d n) p :=
  (hd.log hz).sub (germ_const _ _)

theorem logCtr_der (hd : Germ (d n) p) (hz : d n p ≠ 0) (i : I) :
    der (logCtr d) i n p = der d i n p / d n p := by
  unfold der logCtr
  rw [pd_sub (hd.log hz) (germ_const _ _),pd_const,pd_unary hd (Real.hasDerivAt_log hz)]
  ring

theorem logCtr_hess (hd : Germ (d n) p) (hz : d n p ≠ 0) (i j : I) :
    sf d i j n p / d n p =
      sf (logCtr d) i j n p + der (logCtr d) i n p * der (logCtr d) j n p := by
  have he : der d i n =ᶠ[𝓝 p] fun z => d n z * der (logCtr d) i n z := by
    filter_upwards [hd.near,hd.nonzero hz] with z h k
    rw [logCtr_der h k,mul_div_cancel₀ _ k]
  change pd j (der d i n) p / _ = _
  rw [(pd_congr he j).self_of_nhds,pd_mul hd ((logCtr_germ hd hz).pdiff i)]
  change (der d j n p * der (logCtr d) i n p + d n p * sf (logCtr d) i j n p) / d n p = _
  rw [logCtr_der hd hz i,logCtr_der hd hz j]
  field_simp
  ring

theorem trans_der (hs : Germ (h n) p) (hz : angle h v a n p ≠ 0) (i : I) :
    trans v (angle h v a) (der h i) n p = der (logCtr (angle h v a)) i n p := by
  rw [logCtr_der (angle_germ hs) hz,angle_deriv hs]
  rfl

theorem trans_sf (hs : Germ (h n) p) (hz : angle h v a n p ≠ 0) (i j : I) :
    trans v (angle h v a) (sf h i j) n p =
      sf (logCtr (angle h v a)) i j n p +
        der (logCtr (angle h v a)) i n p * der (logCtr (angle h v a)) j n p := by
  rw [← logCtr_hess (angle_germ hs) hz,angle_hess hs]
  rfl

end JSPPenrose.AMOuter.Curvature
