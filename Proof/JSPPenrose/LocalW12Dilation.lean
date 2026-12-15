module

public import JSPPenrose.WeakGradientDilation
public import JSPPenrose.LocalW12Restriction

/-!
Positive affine dilation of the existing W12 graph, retaining the
actual weak derivative and all component representatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem exists_dilated_weak_graph
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (graph : H1amb (positiveAffineEquiv center hscale '' region))
    (hgraph : graph ∈ W12 (positiveAffineEquiv center hscale '' region)) :
    ∃ dilated : H1amb region, dilated ∈ W12 region ∧
      (dilated 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        (fun point => graph 0 (positiveAffineEquiv center hscale point)) ∧
      ∀ index : Fin dimension, (dilated index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region]
          (fun point => scale * graph index.succ (positiveAffineEquiv center hscale point)) := by
  let value := fun point => graph 0 (positiveAffineEquiv center hscale point)
  let derivative := fun (index : Fin dimension) point => scale * graph index.succ (positiveAffineEquiv center hscale point)
  have hvalue : MemLp value 2 (volume.restrict region) :=
    memLp_comp_positiveAffineEquiv volume center hscale region (Lp.memLp (graph 0))
  have hderivative (index : Fin dimension) : MemLp (derivative index) 2 (volume.restrict region) :=
    (memLp_comp_positiveAffineEquiv volume center hscale region (Lp.memLp (graph index.succ))).const_mul scale
  have hweak := hasWeakGradOn_comp_positiveAffine center hscale region
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph)
  let dilated : H1amb region := WithLp.toLp 2
    (Fin.cons (hvalue.toLp value) (fun index => (hderivative index).toLp (derivative index)))
  refine ⟨dilated, EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hvalue hderivative hweak, ?_, ?_⟩
  · exact hvalue.coeFn_toLp
  · intro index
    exact (hderivative index).coeFn_toLp

theorem exists_dilated_ball_graph
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (radius : ℝ)
    (graph : H1amb (ball center (scale * radius))) (hgraph : graph ∈ W12 (ball center (scale * radius))) :
    ∃ dilated : H1amb (ball (0 : EuclideanSpace ℝ (Fin dimension)) radius),
      dilated ∈ W12 (ball (0 : EuclideanSpace ℝ (Fin dimension)) radius) ∧
      (dilated 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin dimension)) radius)]
          (fun point => graph 0 (center + scale • point)) ∧
      ∀ index : Fin dimension, (dilated index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin dimension)) radius)]
          (fun point => scale * graph index.succ (center + scale • point)) := by
  have himage := positiveAffineEquiv_image_ball center hscale radius
  have hresult := exists_dilated_weak_graph center hscale
    (ball (0 : EuclideanSpace ℝ (Fin dimension)) radius)
  rw [himage] at hresult
  exact hresult graph hgraph

end

end JSPPenrose.NonlinearEvans
