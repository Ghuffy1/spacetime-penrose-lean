import JSPPenrose.AMOuterPullback

/-! Cartesian data for an orthogonal three-frame tangent to a graph in four dimensions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Plane where
  U : V₂
  n : V₁
  v : V₁
  a : ℝ
  basis : ∀ i j, d₁ (U i) (U j) + v i * v j = eye i j
  perp : ∀ i, d₁ (U i) n + v i * a = 0
  unit : d₁ n n + a^2 = 1
  dual : ∀ k l, ∑ i, U i k * U i l = eye k l - n k * n l
  mix : ∀ k, ∑ i, v i * U i k = 0 - a * n k
  vert : d₁ v v + a^2 = 1

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}

def line (u : V₁) (p : SpatialPoint) : ℝ := ∑ i, u i * p i

def time (L : ℕ → Plane) (h : Seq) : Seq :=
  fun n z => line (L n).v z + (L n).a * h n z

def offset (L : ℕ → Plane) (h : Seq) (k : I) : Seq :=
  fun n z => line (fun i => (L n).U i k) z + (L n).n k * h n z

def position (x : ℕ → SpatialPoint) (r : ℕ → ℝ) (L : ℕ → Plane) (h : Seq) (k : I) : Seq :=
  fun n z => x n k + r n * offset L h k n z

def axis (L : ℕ → Plane) (h : Seq) (i k : I) : Seq :=
  fun n z => (L n).U i k + der h i n z * (L n).n k

def normal (L : ℕ → Plane) (h : Seq) (k : I) : Seq :=
  fun n z => (L n).n k - ∑ i, der h i n z * (L n).U i k

abbrev vseq (L : ℕ → Plane) := fun n => (L n).v
abbrev aseq (L : ℕ → Plane) := fun n => (L n).a

theorem coord_germ (i : I) (p : SpatialPoint) : Germ (fun z => z i) p :=
  Eventually.of_forall fun _ => contDiffAt_piLp_apply 2

theorem pd_coord (i j : I) (p : SpatialPoint) :
    pd i (fun z => z j) p = eye j i := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) j) p (spatialDirection i) = _
  rw [(EuclideanSpace.proj (𝕜:=ℝ) j).fderiv]
  simp [eye,spatialDirection,EuclideanSpace.single,PiLp.single_apply,eq_comm]

theorem line_germ (u : V₁) (p : SpatialPoint) : Germ (line u) p :=
  germ_sum fun i => (germ_const p (u i)).mul (coord_germ i p)

theorem pd_line (u : V₁) (p : SpatialPoint) (i : I) : pd i (line u) p = u i := by
  refine (partialDerivative_sum Finset.univ
    (fun j _ => ((germ_const p (u j)).mul (coord_germ j p)).diff) i).trans ?_
  have he (j : I) : pd i (fun z => u j * z j) p = u j * eye j i := by
    rw [pd_mul (germ_const _ _) (coord_germ _ _),pd_const,pd_coord,zero_mul,zero_add]
  change (∑ j, pd i (fun z => u j * z j) p) = _
  simp [he,eye]

theorem pd_offset (hs : Germ (h n) p) (k i : I) :
    der (offset L h k) i n p = axis L h i k n p := by
  unfold der offset axis
  rw [pd_add (line_germ _ _) ((germ_const _ _).mul hs),pd_line,
    pd_mul (germ_const _ _) hs,pd_const]
  unfold der
  ring

theorem pd_time (hs : Germ (h n) p) (i : I) :
    der (time L h) i n p = (L n).v i + (L n).a * der h i n p := by
  unfold der time
  rw [pd_add (line_germ _ _) ((germ_const _ _).mul hs),pd_line,
    pd_mul (germ_const _ _) hs,pd_const,zero_mul,zero_add]

theorem pd_position (x : ℕ → SpatialPoint) (r : ℕ → ℝ) (hs : Germ (h n) p) (k i : I) :
    der (position x r L h k) i n p = r n * axis L h i k n p := by
  have he : Germ (offset L h k n) p := (line_germ _ _).add ((germ_const _ _).mul hs)
  unfold der position
  rw [pd_add (germ_const _ _) ((germ_const _ _).mul he),
    pd_mul (germ_const _ _) he,pd_const,pd_const,zero_mul,zero_add,zero_add]
  exact congrArg (r n * ·) (pd_offset hs k i)

end JSPPenrose.AMOuter.Curvature
