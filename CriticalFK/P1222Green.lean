import CriticalFK.P1155Dense
import CriticalFK.P1150Stable
import CriticalFK.P801Stable
import IGBlueprint.Lib.N25_1MarkovGrid

/-! P1222: in a stable window `D` the Green variance of a test is approached by
the variances, in a larger window, of the test minus tests supported off `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz ambientRiesz_mem)
open IGBlueprint.Lib.N26_1Fin (ambientRiesz_add ambientRiesz_smul)
open IGBlueprint.Lib.N30_2CompletedMultiplier (supportedEnergy)
open IGBlueprint.Lib.N30_2MultiplierRiesz (testVector)
open scoped RealInnerProductSpace ContDiff
namespace CriticalFK.P1222
open P201 (gv adm)
open P801 (StableWindow)

/-- A test does not see the window `D`. -/
def Off {U : Window} (D : Window) (ψ : Test U) : Prop := Disjoint (tsupport ψ) (points D)

theorem off_zero {U D : Window} {ψ : Test U} (h : Off D ψ) {z : ℂ} (hz : z ∈ points D) : ψ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => Set.disjoint_left.1 h h' hz

/-- Tests off `D` as a subspace. -/
def offS (U D : Window) : Submodule ℝ (Test U) := P1155.inS U (points D)ᶜ

theorem mem_offS {U D : Window} {ψ : Test U} : ψ ∈ offS U D ↔ Off D ψ :=
  subset_compl_iff_disjoint_right

theorem gv_off {U D : Window} (φ : Test U) {ψ : Test U} (h : Off D ψ) :
    gv (D : Set ℂ) (φ - ψ) = gv (D : Set ℂ) φ :=
  P201.gv_congr D fun z hz => by
    show φ z - ψ z = φ z
    rw [off_zero h hz, sub_zero]

theorem gv_off_zero {U D : Window} {ψ : Test U} (h : Off D ψ) : gv (D : Set ℂ) ψ = 0 := by
  have h1 := P201.gv_congr (U := U) D (φ := ψ) (ψ := 0) fun z hz => off_zero h hz
  rw [h1]
  exact P801.greenCov_zero _

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

theorem gv_low {D A : Window} (hDA : D ≤ A) (hA : A ≤ U) (φ : Test U) {ψ : Test U} (h : Off D ψ) :
    gv (D : Set ℂ) φ ≤ gv (A : Set ℂ) (φ - ψ) :=
  (gv_off φ h).symm.trans_le (P201.gv_mono hU hDA hA _)

/-- The Riesz vectors, inside the energy space. -/
def tv : Test U →ₗ[ℝ] gradClosure (U : Set ℂ) (zeroSpace U) where
  toFun φ := ⟨ambientRiesz U φ, ambientRiesz_mem U φ⟩
  map_add' φ ψ := Subtype.ext (ambientRiesz_add (adm hU) le_rfl φ ψ)
  map_smul' a φ := Subtype.ext (ambientRiesz_smul (adm hU) le_rfl a φ)

theorem tv_eq (φ : Test U) : tv hU φ = testVector φ := by
  rw [← Lib.N22_1.ambientVector_incl (adm hU) le_rfl φ]
  have : InteractingSLE.GFF.testIncl U U φ = φ := by
    ext z; exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
  rw [this]; rfl

theorem tv_sq (φ : Test U) : ‖tv hU φ‖ ^ 2 = gv (U : Set ℂ) φ :=
  (P1155.gv_sq hU le_rfl φ).symm

theorem near_one {D : Window} (hne : (points U).Nonempty) (hs : StableWindow D)
    (hD : closure (points D) ⊆ points U) (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test U, Off D ψ ∧ gv (U : Set ℂ) (φ - ψ) < gv (D : Set ℂ) φ + ε := by
  let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  obtain ⟨V₀, hV₀, hDV, hg⟩ := hs φ' (ε / 2) (half_pos hε)
  let V : Window := V₀ ⊓ U
  have hVU : V ≤ U := inf_le_right
  have hVg : gv (V : Set ℂ) φ ≤ gv (D : Set ℂ) φ + ε / 2 :=
    (P1150.cov_mono hV₀ (V := V) inf_le_left φ').trans hg
  have hKc : IsCompact (closure (points D)) := hs.bounded.isCompact_closure
  have hKV : closure (points D) ⊆ points V := subset_inter hDV hD
  obtain ⟨K', hK', h1, h2⟩ := exists_compact_between hKc V.isOpen hKV
  obtain ⟨χ, c1, c2, c3a, c3b, c4, c5, -⟩ := P1155.exists_theta hK' V.isOpen h2
  let S : Submodule ℝ (gradClosure (U : Set ℂ) (zeroSpace U)) :=
    ((offS U D).map (tv hU)).topologicalClosure
  have hSc : IsClosed (S : Set (gradClosure (U : Set ℂ) (zeroSpace U))) :=
    Submodule.isClosed_topologicalClosure _
  let T := supportedEnergy U (points V)
  have hTc : IsClosed (T : Set (gradClosure (U : Set ℂ) (zeroSpace U))) :=
    Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace S := hSc.completeSpace_coe
  let _ : CompleteSpace T := hTc.completeSpace_coe
  let v := tv hU φ
  let r := v - S.starProjection v
  have hr : r ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hrT : r ∈ T := by
    refine Lib.N25_1.proper_cutoff_orth_mem_supported hne (adm hU)
      (O := (closure (points D))ᶜ) c1 (fun z => ⟨c3a z, c3b z⟩) c4 ?_ (c2.fderiv ℝ) fun ψ hψ => ?_
    · refine inter_subset_left.trans fun z hz hzD => ?_
      have : (fun z => 1 - χ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isOpen_interior.mem_nhds (h1 hzD)] with y hy
        rw [c5 y (interior_subset hy), sub_self]
      exact (notMem_tsupport_iff_eventuallyEq.2 this) hz
    · rw [← tv_eq hU]
      refine (Submodule.mem_orthogonal S r).1 hr _
        (Submodule.le_topologicalClosure _ ⟨ψ, ?_, rfl⟩)
      exact hψ.trans (compl_subset_compl.2 subset_closure)
  have hPV : ‖T.starProjection v‖ ^ 2 = gv (V : Set ℂ) φ := by
    have := Lib.N25_1.norm_sq_proj_supportedEnergy (adm hU) hVU φ
    rw [← tv_eq hU] at this
    exact this
  have hrr : ‖r‖ ^ 2 = ⟪T.starProjection v, r⟫ := by
    have e1 : ⟪S.starProjection v, r⟫ = 0 :=
      (Submodule.mem_orthogonal S r).1 hr _ (S.starProjection_apply_mem v)
    have e2 : ⟪r, v - T.starProjection v⟫ = 0 :=
      (Submodule.mem_orthogonal T _).1 (T.sub_starProjection_mem_orthogonal v) _ hrT
    rw [real_inner_comm, inner_sub_left] at e2
    rw [← real_inner_self_eq_norm_sq]
    have e3 : ⟪r, r⟫ = ⟪v, r⟫ - ⟪S.starProjection v, r⟫ := by
      show ⟪v - S.starProjection v, r⟫ = _
      rw [inner_sub_left]
    linarith
  have hle : ‖r‖ ^ 2 ≤ gv (V : Set ℂ) φ := by
    have := real_inner_le_norm (T.starProjection v) r
    rw [← hPV]
    nlinarith [norm_nonneg r, norm_nonneg (T.starProjection v),
      sq_nonneg (‖T.starProjection v‖ - ‖r‖)]
  have hm : S.starProjection v ∈ closure (((offS U D).map (tv hU) :
      Submodule ℝ _) : Set (gradClosure (U : Set ℂ) (zeroSpace U))) := by
    rw [← Submodule.topologicalClosure_coe]; exact S.starProjection_apply_mem v
  have ho : IsOpen {y : gradClosure (U : Set ℂ) (zeroSpace U) |
      ‖v - y‖ ^ 2 < gv (D : Set ℂ) φ + ε} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨y, hy, ψ, hψ, rfl⟩ := mem_closure_iff.1 hm _ ho
    (show ‖r‖ ^ 2 < _ by linarith)
  refine ⟨ψ, mem_offS.1 hψ, ?_⟩
  rw [← tv_sq hU, map_sub]
  exact hy

theorem near_seq {D : Window} (hne : (points U).Nonempty) (hs : StableWindow D)
    (hD : closure (points D) ⊆ points U) (φ : Test U) :
    ∃ ψ : ℕ → Test U, (∀ k, Off D (ψ k)) ∧
      Tendsto (fun k => gv (U : Set ℂ) (φ - ψ k)) atTop (𝓝 (gv (D : Set ℂ) φ)) := by
  choose ψ h1 h2 using fun k : ℕ => near_one hU hne hs hD φ (Nat.one_div_pos_of_nat (n := k) (α := ℝ))
  refine ⟨ψ, h1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => gv_low hU (subset_closure.trans hD) le_rfl φ (h1 k)) fun k => (h2 k).le⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (gv (D : Set ℂ) φ)

end
end CriticalFK.P1222
