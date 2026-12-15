import JSPPenrose.AMOuterWords

/-! A local graph selection principle and a two-cap filling criterion in coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

def project (e : I) (f : Field) (z : SpatialPoint) := z - f z • spatialDirection e

structure Plate (p : SpatialPoint) (B : ℕ → Set SpatialPoint)
    (i : ℕ → ℕ) (e : I) (r : ℝ) (A : Seq) (a : Field) : Prop where
  pos : 0 < r
  zero : a p = 0
  smooth : Germ a p
  direction : pd e a p = 1
  regular : ∀ᶠ n in atTop, ContinuousOn (A n) (closedBall p r)
  image : ∀ᶠ n in atTop, ∀ z ∈ closedBall p r, project e (A n) z ∈ B (i n)
  limit : TendstoUniformlyOn A a atTop (closedBall p r)

def Captures (B : ℕ → Set SpatialPoint) (p : SpatialPoint) : Prop :=
  ∀ {i : ℕ → ℕ} {x : ℕ → SpatialPoint}, Tendsto i atTop atTop →
    Tendsto x atTop (𝓝 p) → (∀ n, x n ∈ B (i n)) →
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ e r A a, Plate p B (i ∘ u) e r A a ∧
      ∀ᶠ n in atTop, A n (x (u n)) = 0

def Accumulates (B : ℕ → Set SpatialPoint) (E : Set SpatialPoint) (p : SpatialPoint) : Prop :=
  ∀ Z : Set SpatialPoint, IsOpen Z → p ∈ closure (Z ∩ frontier E) →
    ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ ∃ x : ℕ → SpatialPoint,
      Tendsto x atTop (𝓝 p) ∧ ∀ n, x n ∈ B (t (i n)) ∩ Z

structure Cap (p : SpatialPoint) (E : Set SpatialPoint)
    (d : SpatialPoint →L[ℝ] ℝ) (δ ρ : ℝ) (a : Field) : Prop where
  cont : ContinuousOn a (closedBall p (2*ρ))
  close : ∀ z ∈ closedBall p (2*ρ), |a z - d (z-p)| ≤ δ * ρ
  inside : ∀ z ∈ closedBall p (2*ρ), a z = 0 → z ∈ interior E

def Fills (E : Set SpatialPoint) (p : SpatialPoint) : Prop :=
  ∀ d : SpatialPoint →L[ℝ] ℝ, ∀ e : I, |d (spatialDirection e)| = 1 →
    ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ f g, Cap p E d δ ρ f → Cap p E d δ ρ g →
        ∀ z ∈ ball p ρ, f z < 0 → 0 < g z → z ∈ interior E

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

theorem project_of_zero (e : I) (h : a z = 0) : project e a z = z := by
  simp [project,h]

theorem project_cont (e : I) (h : ContinuousOn a E) : ContinuousOn (project e a) E :=
  continuousOn_id.sub (h.smul continuousOn_const)

theorem project_tendsto {F : Filter ℕ} (e : I) (h : Tendsto (fun n => A n z) F (𝓝 (a z))) :
    Tendsto (fun n => project e (A n) z) F (𝓝 (project e a z)) :=
  tendsto_const_nhds.sub (h.smul tendsto_const_nhds)

theorem Plate.inside (h : Plate p B i e r A a)
    (hi : ∀ n, B n ⊆ interior E) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall p r, A n z = 0 → z ∈ interior E := by
  filter_upwards [h.image] with n hn z hz he
  exact hi _ (by simpa only [project_of_zero e he] using hn z hz)

theorem Plate.at_centre (h : Plate p B i e r A a) :
    Tendsto (fun n => A n p) atTop (𝓝 0) :=
  h.zero ▸ h.limit.tendsto_at (mem_closedBall_self h.pos.le)

theorem Plate.off (h : Plate p B i e r A a) (hi : ∀ n, B n ⊆ interior E)
    (hp : p ∈ frontier E) : ∀ᶠ n in atTop, A n p ≠ 0 :=
  (h.inside hi).mono fun _ hn he => hp.2 (hn _ (mem_closedBall_self h.pos.le) he)

theorem Plate.sign (h : Plate p B i e r A a) (hi : ∀ n, B n ⊆ interior E)
    (hp : p ∈ frontier E) :
    ∃ s : ℝ, |s| = 1 ∧ ∃ᶠ n in atTop, 0 < s * A n p := by
  by_cases hf : ∃ᶠ n in atTop, 0 < A n p
  · exact ⟨1,abs_one,hf.mono fun _ hn => by simpa using hn⟩
  rw [not_frequently] at hf
  exact ⟨-1,by norm_num,((hf.and (h.off hi hp)).mono fun n hn => by
    exact show 0 < -1 * A n p by linarith [lt_of_le_of_ne (le_of_not_gt hn.1) hn.2]).frequently⟩

end Sheets

end JSPPenrose.AMOuter.Curvature
