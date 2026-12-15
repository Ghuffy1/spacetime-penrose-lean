import JSPPenrose.ClassicalHessianFatou

/-! Uniform Hessian growth on the classical portion of a chart, without a uniform second derivative bound at the outset. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

def ChartHessianGrowth (u : SpatialPoint → ℝ) (c : SpatialPoint) (a L : ℝ) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) a, ∀ D ⊆ ball c r, IsOpen D → ContDiffOn ℝ 2 u D →
    IntegrableOn (weakHessianSquare (classicalSecond u)) D volume ∧
    (∫ x in D, weakHessianSquare (classicalSecond u) x) ≤ L * r^(5/2:ℝ)

theorem ChartFluxEquation.hessian_energy_morrey (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb)
    (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P) :
    ∃ δ > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ R/8 → a ≤ 1 →
      ∃ L > (0:ℝ), ∀ u J, ChartFluxEquation p R ell mb sp S P u J →
      ∀ c ∈ ball p (R/8), SlopeTangentAt u J c (2*a) ell mb δ →
      ChartHessianGrowth u c a L := by
  obtain ⟨δ,hd,ctrl⟩ := ChartFluxEquation.shift_energy_morrey (p := p) hr hl hm hs hf hg
    ell mb hl (hl.le.trans hm)
  refine ⟨δ,hd,?_⟩
  intro a ha hra ha1
  obtain ⟨L,hL,b⟩ := ctrl a ha hra ha1
  refine ⟨9*L,by positivity,?_⟩
  intro u J E c hc tangent r zr D hsub hopen smooth
  rw [mul_assoc]
  have hpos := zr.1
  apply classical_hessian_of_shift_energy hopen hsub smooth (by positivity) ha
  intro i t ht hta
  refine ⟨?_,b u J E c hc tangent i t ht hta r zr⟩
  let : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have sub : ball c r ⊆ ball p R := fun x hx =>
    (ball_subset_ball (by linarith only [hr,hra,zr.2] : R/8 + r ≤ R)) (chart_near_center hc hx)
  have inside (x : SpatialPoint) (hx : x ∈ ball c r) : x + hshift i t ∈ ball p R :=
    shift_mem_ball (chart_near_center hc hx) i (by linarith only [hr,hra,zr.2,hta])
  obtain ⟨X⟩ := E.shift hl hm hs hf hg (ball c r) isOpen_ball sub i t ht inside
  exact (Lp.memLp (vectorOfClasses (fun j => X.graph j.succ))).ae_eq X.gradient_eq

end JSPPenrose.CompactFlatHessian
