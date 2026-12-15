import JSPPenrose.ExhaustionIntrinsicJet

/-! Intrinsic first jets and the strict height margin on the entire prepared double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)


def height (F Z : M → ℝ) (x : M) : ℝ :=
  profileHeight (V:=ℝ) P.n P.positive (Z x,data.tangentNorm x (data.gradient F x))

variable {P}

theorem LocalLimit.intrinsic_jets (G : P.LocalLimit) (x : M) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G.F x ∧
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G.Z x ∧
    Tendsto (fun i => data.gradient (G.u i).F x) atTop (𝓝 (data.gradient G.F x)) ∧
    Tendsto (fun i => data.gradient (G.u i).Z x) atTop (𝓝 (data.gradient G.Z x)) ∧
    Tendsto (fun i => data.tangentNorm x (data.gradient (G.u i).F x)) atTop
      (𝓝 (data.tangentNorm x (data.gradient G.F x))) ∧
    Tendsto (fun i => data.tangentNorm x (data.gradient (G.u i).Z x)) atTop
      (𝓝 (data.tangentNorm x (data.gradient G.Z x))) := by
  obtain ⟨c,_,h0,_,hx,hx0,hg,_⟩ :=
    exists_slope_aligned_normal_chart data (fun _ : M => (0:ℝ)) x (P.geom.interior x) mdifferentiableAt_const
  obtain ⟨r,hr,_,hf,hz⟩ := G.normal_jets c h0 hg
  have hit : c.chart x ∈ ball 0 r := by rw [hx0]; exact mem_ball_self hr
  obtain ⟨cf,df,nf⟩ := jet_intrinsic data hx hit hf
  obtain ⟨cz,dz,nz⟩ := jet_intrinsic data hx hit hz
  exact ⟨cf,cz,df,dz,nf,nz⟩

theorem LocalLimit.regular (G : P.LocalLimit) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G.F ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G.Z :=
  ⟨fun x => (G.intrinsic_jets x).1,fun x => (G.intrinsic_jets x).2.1⟩

theorem LocalLimit.height_limit (G : P.LocalLimit) (x : M) :
    Tendsto (fun i => truncationHeight data (P.cut (G.u i).r) (G.u i).F (G.u i).Z
      P.n P.positive x) atTop (𝓝 (P.height G.F G.Z x)) := by
  have values := (G.at_point x).2.prodMk_nhds (G.intrinsic_jets x).2.2.2.2.1
  have h := ((profileHeight_contDiff (V := ℝ) P.n P.positive).continuous.tendsto _).comp values
  apply h.congr'
  filter_upwards [G.inside (isCompact_singleton (x := x))] with i hi
  exact (truncationHeight_eq_interior _ _ _ _ _ _ (hi (mem_singleton _))).symm

theorem LocalLimit.bounds (G : P.LocalLimit) :
    ∃ B > (0:ℝ), ∀ x, |G.F x| ≤ B ∧ |G.Z x| ≤ B ∧
      data.tangentNorm x (data.gradient G.F x) ≤ B := by
  obtain ⟨B,hB,L,h⟩ := P.global_bounds
  refine ⟨B,hB,?_⟩
  intro x
  have ev := (G.escape.eventually (eventually_ge_atTop L)).and (G.inside (isCompact_singleton (x := x)))
  obtain ⟨f,z⟩ := G.at_point x
  refine ⟨le_of_tendsto f.abs ?_,le_of_tendsto z.abs ?_,
    le_of_tendsto (G.intrinsic_jets x).2.2.2.2.1 ?_⟩
  · exact ev.mono fun i hi => (h _ hi.1 x (interior_subset (hi.2 (mem_singleton _)))).1
  · exact ev.mono fun i hi => (h _ hi.1 x (interior_subset (hi.2 (mem_singleton _)))).2.1
  filter_upwards [ev] with i hi
  have hit := hi.2 (mem_singleton _)
  have hh := (h _ hi.1 x (interior_subset hit)).2.2
  rwa [data.gradientWithin_eq_gradient_of_mem_interior _ _ hit] at hh

theorem select_strict_limit {J : SheetReflection data} {lower : ℝ}
    (available : P.Available J lower) (hl : -P.ε < lower) :
    ∃ G : P.LocalLimit, (∀ x, G.F (J.map x) = -G.F x) ∧ (∀ x, G.Z (J.map x) = G.Z x) ∧
      (∀ x, lower ≤ P.height G.F G.Z x) ∧ (∀ x, -P.ε < P.height G.F G.Z x) := by
  obtain ⟨G,odd,even,margin⟩ := select_limit available
  have h (x : M) : lower ≤ P.height G.F G.Z x := by
    apply ge_of_tendsto (G.height_limit x)
    filter_upwards [G.inside (isCompact_singleton (x := x))] with i hi
    exact margin i x (interior_subset (hi (mem_singleton _)))
  exact ⟨G,odd,even,h,fun x => hl.trans_le (h x)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
