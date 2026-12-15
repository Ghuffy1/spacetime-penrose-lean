import JSPPenrose.CapillaryFamilyContact
import JSPPenrose.CutLocalConvexGradient
import ExpandedChartEdges
import FiniteChartComparison
import CoordinatePatchContact
import FirstLogBoundaryPairs

/-! A common logarithmic comparison on a compact cut for varying
prescriptions with a common value and physical gradient bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold CoupledWarp FixedProfileJet OuterAtlas
open scoped Topology ContDiff Manifold NNReal Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem common_local_radius {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    {a : ℝ} (ha : 0 < a) : ∃ δ > (0:ℝ), δ ≤ a ∧ ∀ i, δ ≤ d i := by
  classical
  let s := insert a (Finset.univ.image d)
  have ne : s.Nonempty := Finset.insert_nonempty _ _
  let δ := s.min' ne
  have pos : 0 < δ := by
    have mem := s.min'_mem ne
    change δ ∈ insert a (Finset.univ.image d) at mem
    rcases Finset.mem_insert.mp mem with eq | other
    · exact eq ▸ ha
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp other
      exact eq ▸ hd i
  exact ⟨δ,pos,Finset.min'_le _ _ (Finset.mem_insert_self _ _),fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

theorem intrinsic_cut_first_family_modulus (data : SmoothInitialData M) (D : Set M) (compact : IsCompact D)
    (ambient : ∀ p ∈ D, (𝓡∂ 3).IsInteriorPoint p)
    (loc : LocallyConvexInCharts D)
    (extension : ∀ Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      ∃ Y : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Y ∧ EqOn Y Z D ∧
        ∀ p ∈ D, data.gradient Y p = data.gradientWithin D Z p) :
    ∃ (t : Finset D) (e : t → SmoothCoordinateChart M), (∀ i, (e i).chart.target = univ) ∧
    (∀ p ∈ D, ∃ i, p ∈ innerPatch (e i)) ∧ ∃ r ∈ Ioo (1/2:ℝ) 1, ∃ R : t → ℝ,
    (∀ i, 0 < R i ∧ expandedCut (e i) D r ⊆ closedBall 0 (R i)) ∧
    ∀ n C V G : ℝ, 4 ≤ n → 0 ≤ C → 0 ≤ V → 0 ≤ G →
    ∃ k > (0:ℝ), ∃ δ > (0:ℝ), ∀ B > (0:ℝ), 1 ≤ B*δ → ∀ ν ≥ (0:ℝ), ∀ Z : M → ℝ,
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D → (∀ p ∈ D, |Z p| ≤ V) →
    (∀ p ∈ D, data.tangentNorm p (data.gradientWithin D Z p) ≤ G) → ∀ F : M → ℝ,
    ContinuousOn F D → ClassicalFirstOn data D Z F n ν C →
    (∀ i, ∀ x ∈ expandedCut (e i) D r, ∀ y ∈ expandedCut (e i) D r,
      F (fromExpanded (e i) x)-F (fromExpanded (e i) y) ≤ Real.log (1+B*δ)/k) →
    (∀ i, ∀ x ∈ expandedCut (e i) D r, ∀ y ∈ expandedCut (e i) D r,
      fromExpanded (e i) x ∈ frontier D ∨ fromExpanded (e i) y ∈ frontier D →
      F (fromExpanded (e i) x)-F (fromExpanded (e i) y) ≤ Real.log (1+B*dist x y)/k) →
    ∀ i, ∀ x ∈ expandedCut (e i) D r, ∀ y ∈ expandedCut (e i) D r,
      F (fromExpanded (e i) x)-F (fromExpanded (e i) y) ≤ Real.log (1+B*dist x y)/k := by
  classical
  obtain ⟨t,e,target,cover⟩ := exists_normalized_cut_atlas D compact ambient
  have rawTarget (i : t) : closedBall 0 1 ⊆ (e i).chart.target := by rw [target i]; exact subset_univ _
  obtain ⟨r,hr,a,ha,edge⟩ := atlas_artificial_edge_transfer e D compact.isClosed rawTarget cover
  let K (i : t) := expandedCut (e i) D r
  let c (i : t) := expandedChart (e i)
  have ck (i : t) : IsCompact (K i) := expandedCut_compact _ _ compact.isClosed hr.2 (rawTarget i)
  choose R hR sub using (fun i => (ck i).isBounded.subset_closedBall_lt 0 (0:SpatialPoint))
  let S (i : t) := closedBall (0:SpatialPoint) (R i)
  have hit (i : t) (x : SpatialPoint) : x ∈ (c i).chart.target := by
    rw [show (c i).chart.target = univ from expandedChart_target _ (rawTarget i)]; trivial
  have metric (i : t) (x : SpatialPoint) : ContDiffAt ℝ 1 ((c i).metricInCoordinates data) x :=
    ((c i).metricInCoordinates_contDiffAt data (hit i x)).of_le (by simp)
  have ct (i : t) : ContinuousOn ((c i).tensorInCoordinates data) (S i) :=
    continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun l => fun x _ =>
      (chart_prepared_tensor_regular (c i) data x (hit i x) j l).continuousAt.continuousWithinAt
  refine ⟨t,e,target,cover,r,hr,R,fun i => ⟨hR i,sub i⟩,?_⟩
  intro n C V G hn hC hV hG
  have inCut (i : t) : MapsTo (c i).chart.symm (K i) D := fun _ hx => fromExpanded_mem _ hr.2 hx
  choose L hL increments using (fun i : t => cut_chart_family_lipschitz data D loc (c i) (K i)
    (ck i) (fun x _ => hit i x) (inCut i) V G hG)
  choose k₀ pk₀ scales using (fun i : t => exists_family_coordinate_contact_threshold
    ((c i).metricInCoordinates data) ((c i).tensorInCoordinates data) V (L i) hV (hL i)
    (S i) (isCompact_closedBall _ _) (convex_closedBall _ _) ⟨0,mem_closedBall_self (hR i).le⟩
    (fun x _ => metric i x) (fun x _ => (c i).metricInCoordinates_posDef data (hit i x))
    (ct i) n C hn hC)
  let k : ℝ := 1 + ∑ i, k₀ i
  have sumNonneg : 0 ≤ ∑ i, k₀ i := Finset.sum_nonneg (fun i _ => (pk₀ i).le)
  have pk : 0 < k := by dsimp only [k]; linarith only [sumNonneg]
  have high (i : t) : k₀ i ≤ k := by
    have := Finset.single_le_sum (f := k₀) (fun j _ => (pk₀ j).le) (Finset.mem_univ i)
    dsimp only [k]; linarith only [this]
  choose radii posR small exclude using (fun i => scales i k (high i))
  obtain ⟨δ,hδ,δa,δR⟩ := common_local_radius radii posR ha
  refine ⟨k,pk,δ,hδ,?_⟩
  intro B hB wide ν hν Z hZ vals grads F cont regular osc faces
  obtain ⟨Y,hY,agree,same⟩ := extension Z hZ
  have yvals (x : M) (hx : x ∈ D) : |Y x| ≤ V := by rw [agree hx]; exact vals x hx
  have ygrads (x : M) (hx : x ∈ D) : data.tangentNorm x (data.gradient Y x) ≤ G := by
    rw [same x hx]; exact grads x hx
  have bound (i : t) (x : SpatialPoint) (hx : x ∈ K i) (y : SpatialPoint) (hy : y ∈ K i) :
      |Z ((c i).chart.symm x) - Z ((c i).chart.symm y)| ≤ L i * dist x y := by
    rw [← agree (inCut i hx),← agree (inCut i hy)]
    exact increments i Y hY yvals ygrads x hx y hy
  let f (i : t) (x : SpatialPoint) := F (fromExpanded (e i) x)
  have ci (i : t) : ContinuousOn (f i) (K i) := cont.comp
    ((c i).chart.continuousOn_symm.mono (fun x _ => hit i x)) (fun _ hx => fromExpanded_mem _ hr.2 hx)
  apply finite_chart_modulus K ck f ci (fun i x => fromExpanded (e i) x ∈ frontier D)
    B k δ hB pk hδ osc faces
  · intro i x hx y hy distinct near offx offy outside
    obtain ⟨j,u,hu,v,hv,sameX,sameY,cost⟩ := edge i x hx y hy distinct (near.trans_le δa) offx offy outside
    exact ⟨j,u,hu,v,hv,by simp only [f,sameX,sameY],cost⟩
  · intro i x hx y hy distinct near maximum
    obtain ⟨height,load,pointwise⟩ := regular (c i)
    exact exclude i ν B hν hB (wide.trans (mul_le_mul_of_nonneg_left (δR i) hB.le)) (Z ∘ (c i).chart.symm) height
      (F ∘ (c i).chart.symm) load x (sub i (interior_subset hx)) y (sub i (interior_subset hy))
      (vals _ (fromExpanded_mem _ hr.2 (interior_subset hx)))
      (vals _ (fromExpanded_mem _ hr.2 (interior_subset hy)))
      (bound i x (interior_subset hx) y (interior_subset hy))
      (pointwise x (hit i x) (fromExpanded_mem_interior _ D hr.2 (rawTarget i) hx))
      (pointwise y (hit i y) (fromExpanded_mem_interior _ D hr.2 (rawTarget i) hy))
      distinct (near.trans_le (δR i)) maximum

end JSPPenrose.ChartComparison
