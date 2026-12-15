import JSPPenrose.ConformalCorrectionDerivative

/-! Coordinate Ricci difference as a contracted covariant derivative and quadratic connection term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

def Regular (g : TensorField) (u : SpatialPoint → ℝ) (x : SpatialPoint) : Prop :=
  (g x).PosDef ∧ ContDiffAt ℝ 2 g x ∧ ContDiffAt ℝ 2 u x

variable {g : TensorField} {u : SpatialPoint → ℝ} {x : SpatialPoint}

theorem connection_derivative (reg : ∀ᶠ y in 𝓝 x, Regular g u y) (k a i j : SpatialIndex) :
    partialDerivative k (fun y => coordinateChristoffel (rescale g u) y a i j) x =
      partialDerivative k (fun y => coordinateChristoffel g y a i j) x +
        partialDerivative k (fun y => correction g u y a i j) x := by
  obtain ⟨hg,hd,hu⟩ := reg.self_of_nhds
  have eq : (fun y => coordinateChristoffel (rescale g u) y a i j) =ᶠ[𝓝 x]
      (fun y => coordinateChristoffel g y a i j + correction g u y a i j) := by
    filter_upwards [reg] with y hy
    exact connection_formula hy.1 (hy.2.1.of_le (by norm_num)) (hy.2.2.of_le (by norm_num)) a i j
  have hc := (contDiffAt_coordinateChristoffel_order 1 hd hg.det_pos.ne' a i j).differentiableAt
    (by norm_num)
  have ht := correction_differentiable hg (hd.of_le (by norm_num)) hu a i j
  unfold partialDerivative
  rw [eq.fderiv_eq,fderiv_fun_add hc ht]
  rfl

def quadraticPart (Γ : Connection) (i j : SpatialIndex) : ℝ :=
  ∑ a, ∑ b, (Γ a a b * Γ b i j - Γ a j b * Γ b i a)

theorem mixed_split (Γ T : Connection) (hΓ : ∀ a i j, Γ a i j = Γ a j i)
    (hT : ∀ a i j, T a i j = T a j i) (i j : SpatialIndex) :
    quadraticPart (fun a b c => Γ a b c + T a b c) i j =
      quadraticPart Γ i j + (∑ a, (connectionAction Γ T a a i j - connectionAction Γ T j a i a)) +
        quadraticPart T i j := by
  rw [ricci_action Γ T hΓ hT]
  unfold quadraticPart
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem ricci_split (reg : ∀ᶠ y in 𝓝 x, Regular g u y)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i)) (i j : SpatialIndex) :
    coordinateRicci (rescale g u) x i j =
      coordinateRicci g x i j +
        (∑ a, (covariantCorrection g u x a a i j - covariantCorrection g u x j a i a)) +
          quadraticPart (correction g u x) i j := by
  obtain ⟨hg,hd,hu⟩ := reg.self_of_nhds
  have eq : coordinateChristoffel (rescale g u) x =
      (fun a b c => coordinateChristoffel g x a b c + correction g u x a b c) :=
    funext fun a => funext fun b => funext fun c =>
      connection_formula hg (hd.of_le (by norm_num)) (hu.of_le (by norm_num)) a b c
  have quad := mixed_split (coordinateChristoffel g x) (correction g u x) (christoffel_symm hs x)
    (change_symm hg.isHermitian.isSymm _ _) i j
  rw [← eq] at quad
  unfold quadraticPart at quad
  unfold coordinateRicci
  rw [quad]
  simp only [connection_derivative reg,covariantCorrection,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,quadraticPart]
  ring

end JSPPenrose.CoordinateConformal
