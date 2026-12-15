module
public import PositiveChartRestriction
public import FaceInteriorValues
public import PhysicalDirichletFaceTaylor

/-! Uniform affine values and the full first gradient on the physical closed half-patch. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem first_trace_gradient_holder_on_closed_half_patch
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) :
    ∃ distortion > (0:ℝ), ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∃ γ > (0:ℝ), γ≤1 ∧ ∃ C ≥ (0:ℝ), ∃ Q ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D : Set M)
      (F Z : M → ℝ) (a τ datum : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let O := U ∩ {y | 0<y 0}
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → ContDiffOn ℝ 2 f U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h
        distortion τ hs z f y) →
      (∀ x∈upperClosedBall (R/8), hasUpperAffineValueBounds f x (R/8) C γ) ∧
      (∀ x∈upperClosedBall (R/32), ∀ y∈upperClosedBall (R/32),
        ‖gradient f x-gradient f y‖≤Q*dist x y^γ) := by
  obtain ⟨β,hβ,_,e,he,r₀,hr₀,A,hA,interiorEst⟩ := relative_interior_affine_values_on_positive_patch
    (M:=M) scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  obtain ⟨e',he',α,hα,B,hB,_,_,faceEst⟩ := physical_dirichlet_face_normal_taylor
    (M:=M) scale floor ceiling M₀ h hs hM hh.le
  refine ⟨min e e',lt_min he he',min r₀ 1,lt_min hr₀ zero_lt_one,?_⟩
  intro R hR hRmax
  have hR1 := hRmax.trans (min_le_right _ _)
  have hR₀ := hRmax.trans (min_le_left _ _)
  let L := B/R^α
  have hL : 0≤L := div_nonneg hB.le (Real.rpow_nonneg hR.le _)
  obtain ⟨γ,hγ,hγ1,C,hC,join⟩ := join_face_and_relative_interior_affine_values hα hβ hL hA
  let Q := 2*(6*C/(1-(1/2:ℝ)^γ))+4*C*(2:ℝ)^(1+γ)
  have hden : 0<1-(1/2:ℝ)^γ := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hγ)
  have hQ : 0≤Q := by dsimp only [Q]; positivity
  refine ⟨γ,hγ,hγ1,C,hC,Q,hQ,?_⟩
  intro c data D F Z a τ datum U f z O hU ht hball hdom hF hz hf ha hfirst hzero hgeo
  let n := spatialDirection (0:SpatialIndex)
  let normCoord : SpatialPoint →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  have hO : IsOpen O := hU.inter (isOpen_lt continuous_const normCoord.continuous)
  have hOt : O ⊆ c.chart.target := inter_subset_left.trans ht
  have hnn : ‖n‖=1 := by simp [n,spatialDirection]
  have hn0 : n 0=1 := by simp [n,spatialDirection]
  have hEq (y : SpatialPoint) (hy : y∈O) := chart_trace_equation_of_classical_solution
    D data F Z a scale τ hs hfirst c y (hOt hy) (hdom y hy)
  have hall (x : SpatialPoint) (hx : x∈upperClosedBall (R/8)) :
      hasUpperAffineValueBounds f x (R/8) C γ := by
    have hxN : ‖x‖≤R/8 := by simpa using hx.1
    have hx0 : 0≤x 0 := hx.2
    have hxL : x 0≤R/8 := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hxN)
    let foot := x-x 0 • n
    have hfoot0 : foot 0=0 := by change x 0-x 0*n 0=0; rw [hn0]; ring
    have hdist : dist x foot=x 0 := by
      rw [dist_eq_norm,show x-foot=x 0 • n by dsimp only [foot]; abel,norm_smul,hnn,mul_one,
        Real.norm_of_nonneg hx0]
    have hfootN : ‖foot‖≤R/4 := by
      have htri := dist_triangle foot x 0
      rw [dist_zero_right,dist_zero_right,dist_comm foot x,hdist] at htri
      linarith
    have hinU (w : SpatialPoint) (hw : w∈upperClosedBall R) : foot+w∈U := by
      apply hball
      rw [mem_closedBall,dist_zero_right]
      have h := norm_add_le foot w
      have hwN : ‖w‖≤R := by simpa using hw.1
      linarith
    obtain ⟨s,_,hfit⟩ := faceEst c data z f (c.tensorInCoordinates data) a τ U foot R datum
      hU ht hfoot0 hinU hR hR1 ha hz hf (fun w hw => hzero _ (hinU w hw))
      (fun w hw => by
        obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hgeo (foot+w) (hinU w hw)
          (by change 0≤foot 0+w 0; rw [hfoot0,zero_add]; exact hw.2)
        exact ⟨hm.trans (min_le_right _ _),hd,hfl,hce,hK,hcap,hΓ⟩)
      (fun w hw => hEq (foot+w) ⟨hinU w (upperBall_subset_closed R hw),
        by change 0<foot 0+w 0; rw [hfoot0,zero_add]; exact hw.2⟩)
    apply join f x foot (R/8) (by positivity) (by linarith) hdist
    · refine ⟨s • normCoord,datum,?_⟩
      intro y hy hy0
      let w := y-foot
      have hw0 : w 0=y 0 := by change y 0-foot 0=y 0; rw [hfoot0,sub_zero]
      have hwN : ‖w‖≤R := by
        have h := dist_triangle y x foot
        rw [hdist] at h
        rw [show ‖w‖=dist y foot from (dist_eq_norm _ _).symm]
        linarith [mem_closedBall.mp hy]
      have hw : w∈upperClosedBall R := ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact hwN),
        show 0≤w 0 by rwa [hw0]⟩
      have h := hfit w hw
      rw [show foot+w=y by dsimp only [w]; abel,hw0,add_comm] at h
      have hcoord : y 0≤‖w‖ := by rw [←hw0]; exact (le_abs_self _).trans (PiLp.norm_apply_le w 0)
      change |f y-(s*y 0+datum)|≤L*‖w‖^(1+α)
      calc _ ≤ B*(‖w‖/R)^α*y 0 := h
           _ ≤ B*(‖w‖/R)^α*‖w‖ := mul_le_mul_of_nonneg_left hcoord (by positivity)
           _ = L*‖w‖^(1+α) := by
             rw [Real.div_rpow (norm_nonneg _) hR.le,Real.rpow_add' (norm_nonneg _) (by positivity : (1:ℝ)+α≠0),Real.rpow_one]
             dsimp only [L]
             ring
    · intro hxh
      have hD : closedBall x (x 0/2)⊆O := by
        intro y hy
        have hi := dist_triangle y x 0
        rw [dist_zero_right,dist_zero_right] at hi
        have hcoord : |y 0-x 0| ≤ dist y x := by
          simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) 0
        have hlow := (abs_le.mp (hcoord.trans (mem_closedBall.mp hy))).1
        exact ⟨hball (mem_closedBall.mpr (by rw [dist_zero_right]; linarith [mem_closedBall.mp hy])),
          show 0<y 0 by linarith⟩
      apply interiorEst (x 0/2) (by positivity) (by linarith) c data D F Z a τ O x hO hOt hD hdom hF
        (hz.mono inter_subset_left) ha hfirst
      intro y hy
      obtain ⟨hm,rest⟩ := hgeo y (hD hy).1 (show 0<y 0 from (hD hy).2).le
      exact ⟨hm.trans (min_le_left _ _),rest⟩
  refine ⟨hall,?_⟩
  intro x hx y hy
  have hsub : upperClosedBall (R/32)⊆upperClosedBall (R/8) := upperClosedBall_mono (by linarith)
  have hnn' (q : SpatialPoint) (hq : q∈upperClosedBall (R/32)) : ‖q‖≤R/32 := by simpa using hq.1
  have hxy : 2*dist x y≤R/8 := by
    have h := dist_triangle x 0 y
    rw [dist_zero_right,dist_zero_left] at h
    linarith [hnn' x hx,hnn' y hy]
  have hdiff (q : SpatialPoint) (hq : q∈upperClosedBall (R/32)) : DifferentiableAt ℝ f q :=
    (hf.contDiffAt (hU.mem_nhds (hball (closedBall_subset_closedBall (by linarith : R/32≤2*R) hq.1)))).differentiableAt (by norm_num)
  have hg := derivative_holder_of_upper_affine_values f x y hC hγ hxy (hdiff x hx) (hdiff y hy)
    hx.2 hy.2 (hall x (hsub hx)) (hall y (hsub hy))
  simpa only [_root_.gradient,← map_sub,LinearIsometryEquiv.norm_map,Q] using hg

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.first_trace_gradient_holder_on_closed_half_patch
