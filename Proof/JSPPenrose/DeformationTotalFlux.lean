import JSPPenrose.DeformationTraceCurrent
import JSPPenrose.DeformationScalarCurrent

/-! The full weighted flux and its divergence on a regular patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def totalFlux (g K : TensorField) (l f t F : SpatialPoint → ℝ) : SpatialPoint → CartesianPoint :=
  current g (traceReverse g K) l f t -
    current g (traceReverse g (auxiliaryTensor g l f)) l f t +
      scalarCurrent g l f t F + (fun y => (4:ℝ) • heightFlux (metric g l f) l t y)

variable {g T K : TensorField} {l f t F : SpatialPoint → ℝ} {x : SpatialPoint}

theorem Patch.height_diff (a : Patch g l f t x) :
    D1 (heightFlux (metric g l f) l t) x :=
  height_flux_diff (a.graph.of_le (by norm_num)) (metric_posDef _ _ _ a.positive) a.height a.l₁

theorem Patch.height_div (a : Patch g l f t x) (p : ℝ)
    (hp : ∀ i, partialDerivative i l x = l x * p * partialDerivative i t x) :
    div (heightFlux (metric g l f) l t) x = charge g l f t x *
      (coordinateLaplacian (metric g l f) t x + (p+2) * gradientPairing (metric g l f) t t x) := by
  rw [div_height_flux (a.graph.of_le (by norm_num)) (metric_posDef _ _ _ a.positive)
    a.graph_symm a.height a.l₁ p hp]
  congr 1
  unfold charge density lapseWeight
  rw [graph_density l f a.positive]
  ring

theorem Patch.total_diff (a : Patch g l f t x) (dk : ContDiffAt ℝ 1 K x)
    (dF : DifferentiableAt ℝ F x) : D1 (totalFlux g K l f t F) x :=
  (((a.reverse_diff dk).sub (a.reverse_diff a.aux)).add (a.scalar_diff dF)).add
    (a.height_diff.smul (differentiableAt_const (4:ℝ)))

theorem Patch.div_total (a : Patch g l f t x) (dk : ContDiffAt ℝ 1 K x) (sk : (K x).IsSymm)
    (dF : DifferentiableAt ℝ F x) (p : ℝ)
    (hp : ∀ i, partialDerivative i l x = l x * p * partialDerivative i t x) :
    let s := slope g l f
    let A := auxiliaryTensor g l f
    let G := metric g l f
    div (totalFlux g K l f t F) x = charge g l f t x *
      (momentum g K s x - pairing (g x) (traceReverse g K x) (A x) +
        2 * mixed g (traceReverse g K) s t x -
       (momentum g A s x - defect (g x) (A x) + 2 * mixed g (traceReverse g A) s t x) +
       (along s F x + F x * (-tensorTrace g A x + 2 * along s t x)) +
       4 * (coordinateLaplacian G t x + (p+2) * gradientPairing G t t x)) := by
  intro s A G
  have h := (a.reverse_diff dk).sub (a.reverse_diff a.aux)
  have hF := a.scalar_diff dF
  unfold totalFlux
  rw [div_add (h.add hF) (a.height_diff.smul (differentiableAt_const (4:ℝ))),
    div_add h hF,div_sub (a.reverse_diff dk) (a.reverse_diff a.aux),
    div_const 4 a.height_diff,a.reverse_div dk sk,a.aux_div,a.scalar_div dF,
    a.height_div p hp]
  dsimp only [s,A,G]
  ring

end JSPPenrose.Deformation
