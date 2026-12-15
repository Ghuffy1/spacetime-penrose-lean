import JSPPenrose.DeformationFluxRaise

/-! The full flux from geometry equals the coordinate finite-jet flux of the weak second equation, component by component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def System.principal (S : System) (x : SpatialPoint) :=
  FixedProfileJet.tracePrincipal (S.inv x) S.n S.hn (S.jet x)

def System.jetFlux (S : System) (x : SpatialPoint) (k : SpatialIndex) :=
  density S.g x * (S.u x * (∑ i, S.principal x i k * (4 * partialDerivative i S.z x)) +
    FixedProfileJet.vectorLoad (S.inv x) (S.K x) S.n S.hn 0 (S.jet x) k)

variable {S : System} {x : SpatialPoint}

theorem System.Matches.principal_eq (h : S.Matches x) :
    S.principal x = S.inv x - S.axial x • Matrix.vecMulVec (S.s x) (S.s x) := by
  change S.inv x - S.c x • Matrix.vecMulVec
    (coordinateGradient S.g S.f x) (coordinateGradient S.g S.f x) = _
  rw [h.correction_eq,h.s_normal,vector_product_square,smul_smul]

theorem System.Matches.principal_symmetric (h : S.Matches x) (i j : SpatialIndex) :
    S.principal x i j = S.principal x j i := by
  have hi : S.inv x i j = S.inv x j i := h.patch.positive.inv.isHermitian.isSymm.apply _ _
  simp only [h.principal_eq,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,hi]
  ring

theorem System.Matches.drift_eq (h : S.Matches x) :
    FixedProfileJet.tensorDrift (S.inv x) (S.K x) S.n S.hn (S.jet x) =
      S.principal x *ᵥ (S.K x *ᵥ S.s x) := by
  unfold FixedProfileJet.tensorDrift
  rw [h.slope_eq,h.symmetric.eq]
  change S.inv x *ᵥ (S.K x *ᵥ S.s x) -
    (S.c x * FixedProfileJet.tensorPairing (S.K x) (S.s x) (coordinateGradient S.g S.f x)) •
      coordinateGradient S.g S.f x = _
  rw [h.principal_eq,Matrix.sub_mulVec,Matrix.smul_mulVec,dyad_action,smul_smul,pairing_vector]
  congr 1
  have eq : S.s x ⬝ᵥ (S.K x *ᵥ S.s x) =
      S.b x * (S.s x ⬝ᵥ (S.K x *ᵥ coordinateGradient S.g S.f x)) := by
    nth_rw 2 [h.s_normal]
    rw [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [eq,h.correction_eq,h.s_normal,smul_smul]
  congr 1
  ring

theorem System.Matches.flux_principal (h : S.Matches x) :
    S.flux x = (density S.g x * S.u x) • (S.principal x *ᵥ S.load x) := by
  rw [h.flux_rank_one,h.principal_eq,Matrix.sub_mulVec,Matrix.smul_mulVec,dyad_action,smul_smul]

theorem System.Matches.flux_eq (h : S.Matches x) : S.flux x = S.jetFlux x := by
  have eq (k : SpatialIndex) : (S.principal x *ᵥ ((4:ℝ) • differential S.z x)) k =
      ∑ i, S.principal x i k * (4 * partialDerivative i S.z x) := by
    change (∑ i, S.principal x k i * (4 * partialDerivative i S.z x)) = _
    exact Finset.sum_congr rfl fun i _ => by rw [h.principal_symmetric k i]
  rw [h.flux_principal,System.load,Matrix.mulVec_add]
  funext k
  simp only [System.jetFlux,FixedProfileJet.vectorLoad,sub_zero,max_eq_left zero_le_one,one_mul,
    h.drift_eq,Pi.smul_apply,Pi.add_apply,smul_eq_mul,eq]
  unfold System.u
  ring

end JSPPenrose.Deformation
