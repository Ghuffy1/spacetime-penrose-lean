module
public import PhysicalHalfGradient
public import PhysicalDirichletFaceSource
public import IntrinsicMorrey

/-! Morrey mass and Newtonian potential of the physical Hessian source at every half-patch center. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open FlatDirichlet CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem first_trace_source_on_closed_half_patch
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G)
    (hν : 0<ν) (hV : 0≤V) (hh : 0<h) :
    ∃ Rmax > (0:ℝ), ∀ R, 0<R → R≤Rmax →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Vchart : Set SpatialPoint),
    IsCompact Vchart → Vchart⊆c.chart.target →
    ∃ e > (0:ℝ), ∃ α > (0:ℝ), ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ datum : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let half := {y : SpatialPoint | 0<y 0}
      let O := U ∩ half
      IsOpen U → U⊆c.chart.target → closedBall (0:SpatialPoint) (2*R)⊆U →
      closedBall (0:SpatialPoint) (2*R)⊆Vchart →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → ContDiffOn ℝ 2 f U → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y∈U, y 0=0 → f y=datum) →
      (∀ y∈U, 0≤y 0 → interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h
        e τ hs z f y) →
      let μ := (volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))).restrict half
      ∀ x∈upperClosedBall (R/32), ∀ r : ℝ, 0<r → r≤R/32 →
        μ (closedBall x r)≤ENNReal.ofReal (E*r^(1+2*α)) ∧
        (∫⁻ y in ball x r, ENNReal.ofReal ((dist x y)⁻¹) ∂μ)≤ENNReal.ofReal (P*r^(2*α)) := by
  obtain ⟨e₁,he₁,Rmax,hRmax,halfEst⟩ := first_trace_gradient_holder_on_closed_half_patch (M:=M)
    scale floor ceiling M₀ G ν V h hs hM hG hν hV hh
  refine ⟨min 1 Rmax,lt_min zero_lt_one hRmax,?_⟩
  intro R hR hRs c data Vchart hcomp htar
  have hR1 := hRs.trans (min_le_left _ _)
  obtain ⟨γ,hγ,hγ1,L,hL,_,_,values⟩ := halfEst R hR (hRs.trans (min_le_right _ _))
  obtain ⟨e₂,he₂,J,hJ,interiorEst⟩ := chart_intrinsic_hessian_morrey scale floor ceiling M₀ γ L h
    hs hM hγ1 hL hh.le c data Vchart hcomp htar
  obtain ⟨e₃,he₃,β,hβ,_,B,hB,_,_,faceEst⟩ := physical_dirichlet_intrinsic_hessian_source
    scale floor ceiling M₀ h R hs hM hh.le hR hR1 c data Vchart hcomp htar
  let α := min γ β
  have hα : 0<α := lt_min hγ hβ
  let E := max J (B*3^(1+2*β))
  have hE : 0≤E := hJ.trans (le_max_left _ _)
  have hden : 0<1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  let e := min e₁ (min e₂ e₃)
  have he₁' : e≤e₁ := min_le_left _ _
  have he₂' : e≤e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have he₃' : e≤e₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,lt_min he₁ (lt_min he₂ he₃),α,hα,E,hE,2*E/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
  intro D F Z a τ datum U f z half O hU ht hOU hOV hdom hF hz hf ha hfirst hzero hg μ
  have hbounds := (values c data D F Z a τ datum U hU ht hOU hdom hF hz hf ha hfirst hzero
    (fun y hy hp => by obtain ⟨hm,rest⟩ := hg y hy hp; exact ⟨hm.trans he₁',rest⟩)).1
  have htrace (y : SpatialPoint) (hy : y∈O) := chart_trace_equation_of_classical_solution
    D data F Z a scale τ hs hfirst c y (ht hy.1) (hdom y hy)
  intro x hx
  have hxN : ‖x‖≤R/32 := by simpa using hx.1
  have hx0 : 0≤x 0 := hx.2
  have hxL : x 0≤R/32 := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hxN)
  have hx8 : x∈upperClosedBall (R/8) := upperClosedBall_mono (by linarith) hx
  have mass (r : ℝ) (hr : 0<r) (hrr : r≤R/32) :
      μ (closedBall x r)≤ENNReal.ofReal (E*r^(1+2*α)) := by
    have hr1 : r≤1 := by linarith
    have hsub : closedBall x (2*r)⊆closedBall (0:SpatialPoint) (2*R) := by
      intro y hy
      exact mem_closedBall.mpr ((dist_triangle y x 0).trans (by rw [dist_zero_right]; linarith [mem_closedBall.mp hy]))
    by_cases hnear : x 0≤2*r
    · let n := spatialDirection (0:SpatialIndex)
      let foot := x-x 0 • n
      have hdist : dist x foot=x 0 := by
        rw [dist_eq_norm,show x-foot=x 0 • n by dsimp only [foot]; abel,norm_smul,Real.norm_of_nonneg hx0]
        simp [n,spatialDirection]
      have hf0 : foot 0=0 := by change x 0-x 0*(spatialDirection 0) 0=0; simp [spatialDirection]
      have hN : ‖foot‖≤R/16 := by
        have h := dist_triangle foot x 0
        rw [dist_zero_right,dist_zero_right,dist_comm foot x,hdist] at h
        linarith
      have hfoot : closedBall foot R⊆closedBall (0:SpatialPoint) (2*R) := by
        intro y hy
        exact mem_closedBall.mpr ((dist_triangle y foot 0).trans (by rw [dist_zero_right]; linarith [mem_closedBall.mp hy]))
      have hfMass := (faceEst z F (c.tensorInCoordinates data) a τ U foot datum hU ht hf0
        (hfoot.trans hOU) (hfoot.trans hOV) ha hz hf (fun y hy => hzero y (hOU (hfoot hy)))
        (fun y hy => by
          obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y (hOU (hfoot hy.2)) hy.1
          exact ⟨hm.trans he₃',hd,hfl,hce,hK,hcap,hΓ⟩)
        (fun y hy => ⟨htrace y ⟨hOU (hfoot hy.2),hy.1⟩,hF y ⟨hOU (hfoot hy.2),hy.1⟩⟩)).1
      have hs3 : closedBall x r⊆closedBall foot (3*r) := by
        intro y hy
        exact mem_closedBall.mpr ((dist_triangle y x foot).trans (by rw [hdist]; linarith [mem_closedBall.mp hy]))
      calc _ ≤ μ (closedBall foot (3*r)) := measure_mono hs3
           _ ≤ ENNReal.ofReal (B*(3*r)^(1+2*β)) := (hfMass (3*r) (by positivity) (by linarith)).1
           _ ≤ _ := by
             apply ENNReal.ofReal_le_ofReal
             rw [Real.mul_rpow (by norm_num : 0≤(3:ℝ)) hr.le,←mul_assoc]
             exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hr hr1
               (by have := min_le_right γ β; dsimp only [α]; linarith)) (Real.rpow_nonneg hr.le _) hE
    · have hpos (y : SpatialPoint) (hy : y∈closedBall x (2*r)) : 0<y 0 := by
        have hcoord : |y 0-x 0| ≤ dist y x := by
          simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) 0
        linarith [(abs_le.mp (hcoord.trans (mem_closedBall.mp hy))).1]
      obtain ⟨p,b,hfit⟩ := hbounds x hx8 (2*r) (by positivity) (by linarith)
      have hmass := interiorEst z F (c.tensorInCoordinates data) a τ U x r p b hU ht
        (hsub.trans hOU) (hsub.trans hOV) hr hr1 ha hz hf (fun y hy => by
          have yy : y∈O := ⟨hOU (hsub hy),hpos y hy⟩
          obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y yy.1 (hpos y hy).le
          exact ⟨hm.trans he₂',hd,hfl,hce,hK,hcap,hΓ,htrace y yy,hfit y hy (hpos y hy).le,hF y yy⟩)
      calc _ ≤ (volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
                  data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))) (closedBall x r) :=
                  Measure.restrict_le_self _
           _ ≤ ENNReal.ofReal (J*r^(1+2*γ)) := by rw [withDensity_apply _ isClosed_closedBall.measurableSet]; exact hmass
           _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr hr1
                   (by have := min_le_left γ β; dsimp only [α]; linarith)) (Real.rpow_nonneg hr.le _) hE)
  intro r hr hrr
  refine ⟨mass r hr hrr,?_⟩
  have hp := newtonian_potential_le_of_morrey_radius μ x (R/32) E (2*α) (by positivity) hE
    (by positivity) mass hr hrr
  convert hp using 2
  ring
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.first_trace_source_on_closed_half_patch
