import CriticalFK.P1222Green
import CriticalFK.P1155Stage

/-! P1305: in a bounded window `M`, for a test in a stable window `D`, the part of its Riesz vector
outside `D` is a limit of Riesz vectors of tests off `D` in a GIVEN neighbourhood `O` of the closure
of `D`. This is `P1222.near_one` with a cutoff. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N37_4Fin (lapT)
open IGBlueprint.Lib.N30_2CompletedMultiplier (supportedEnergy mulGrad)
open IGBlueprint.Lib.N30_2MultiplierRiesz (testVector cutoffTest inner_mulGrad_test)
open scoped RealInnerProductSpace ContDiff
namespace CriticalFK.P1305
open P201 (gv adm)
open P801 (StableWindow)
open P1222 (Off offS tv tv_eq tv_sq)

theorem tsupport_lapT {U : Window} (u : Test U) : tsupport (lapT U u) ⊆ tsupport u := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hn
  refine hz ?_
  rw [Lib.N37_4Fin.lapT_apply, QuantumZipper.K3.laplacian_eq_zero_of_notMem_tsupport hn, mul_zero]

variable {M : Window} (hM : Bornology.IsBounded (points M))
include hM

/-- The part of the Riesz vector in a window. -/
def part (A : Window) : Submodule ℝ (gradClosure (M : Set ℂ) (zeroSpace M)) := supportedEnergy M (points A)

omit hM in
theorem isClosed_part (A : Window) : IsClosed (part (M := M) A : Set (gradClosure (M : Set ℂ) (zeroSpace M))) :=
  Submodule.isClosed_topologicalClosure _

instance (A : Window) : CompleteSpace (part (M := M) A) := (isClosed_part A).completeSpace_coe

omit hM in
theorem part_mono {A B : Window} (h : A ≤ B) : part (M := M) A ≤ part B := by
  refine Submodule.topologicalClosure_mono (Submodule.map_mono fun f hf => ?_)
  exact ⟨hf.1, hf.2.1, hf.2.2.trans (inter_subset_inter_right _ h)⟩

theorem part_sq {A : Window} (hA : A ≤ M) (φ : Test M) :
    ‖(part A).starProjection (tv hM φ)‖ ^ 2 = gv (A : Set ℂ) φ := by
  have := Lib.N25_1.norm_sq_proj_supportedEnergy (adm hM) hA φ
  rw [← tv_eq hM] at this
  exact this

theorem tv_lap (u : Test M) : tv hM (lapT M u) =
    gradLin M ⟨u, u.contDiff, u.hasCompactSupport, u.tsupport_subset⟩ :=
  Subtype.ext (P1155.riesz_lapT hM le_rfl u u.tsupport_subset)

/-- The tests off `D` in `O`. -/
def ring (M D : Window) (O : Set ℂ) : Submodule ℝ (Test M) := offS M D ⊓ P1155.inS M O

theorem outer_mem (hne : (points M).Nonempty) {D : Window} (hs : StableWindow D)
    (hD : closure (points D) ⊆ points M) {O : Set ℂ} (hO : IsOpen O) (hDO : closure (points D) ⊆ O)
    (φ : Test M) (hφ : tsupport φ ⊆ points D) :
    tv hM φ - (part D).starProjection (tv hM φ) ∈ ((ring M D O).map (tv hM)).topologicalClosure := by
  have hDM : D ≤ M := subset_closure.trans hD
  have hKc : IsCompact (closure (points D)) := hs.bounded.isCompact_closure
  obtain ⟨K', hK', k1, k2⟩ := exists_compact_between hKc hO hDO
  obtain ⟨θ, c1, c2, c3a, c3b, c4, c5, -⟩ := P1155.exists_theta hK' hO k2
  have hab : ∀ z, |θ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [c3a z], c3b z⟩
  have hin : ∀ (ψ : Test M) (w : gradClosure (M : Set ℂ) (zeroSpace M)),
      ⟪tv hM ψ, mulGrad M θ c1 w⟫ = ⟪tv hM (cutoffTest θ c1 ψ), w⟫ := fun ψ w => by
    rw [tv_eq, tv_eq]
    exact inner_mulGrad_test hne (adm hM) c1 (c2.fderiv ℝ) zero_le_one hab ψ w
  have hone : ∀ ψ : Test M, tsupport ψ ⊆ points D → cutoffTest θ c1 ψ = ψ := fun ψ hψ => by
    ext z
    show θ z * ψ z = ψ z
    by_cases hz : z ∈ tsupport ψ
    · rw [c5 z (interior_subset (k1 (subset_closure (hψ hz)))), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  set v := tv hM φ
  set b := (part D).starProjection v with hb
  set S := ((ring M D O).map (tv hM)).topologicalClosure with hS
  have hSc : IsClosed (S : Set (gradClosure (M : Set ℂ) (zeroSpace M))) :=
    Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace S := hSc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
  intro r hr
  let r1 := mulGrad M θ c1 r
  -- `r1` is orthogonal to all tests off the closure
  have h1 : ∀ ψ : Test M, tsupport ψ ⊆ (closure (points D))ᶜ → ⟪tv hM ψ, r1⟫ = 0 := by
    intro ψ hψ
    rw [hin]
    refine (Submodule.mem_orthogonal S r).1 hr _ (Submodule.le_topologicalClosure _ ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · refine P1222.mem_offS.2 (Set.disjoint_left.2 fun z hz hzD => ?_)
      exact hψ (tsupport_mul_subset_right hz) (subset_closure hzD)
    · exact fun z hz => c4 (tsupport_mul_subset_left hz)
  have h2 : ∀ V : Window, closure (points D) ⊆ points V → r1 ∈ part V := by
    intro V hV
    obtain ⟨L, hL, l1, l2⟩ := exists_compact_between hKc V.isOpen hV
    obtain ⟨χ, d1, d2, d3a, d3b, d4, d5, -⟩ := P1155.exists_theta hL V.isOpen l2
    refine Lib.N25_1.proper_cutoff_orth_mem_supported hne (adm hM)
      (O := (closure (points D))ᶜ) d1 (fun z => ⟨d3a z, d3b z⟩) d4 ?_ (d2.fderiv ℝ) fun ψ hψ => ?_
    · refine inter_subset_left.trans fun z hz hzD => ?_
      have : (fun z => 1 - χ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isOpen_interior.mem_nhds (l1 hzD)] with y hy
        rw [d5 y (interior_subset hy), sub_self]
      exact (notMem_tsupport_iff_eventuallyEq.2 this) hz
    · rw [← tv_eq hM]; exact h1 ψ hψ
  -- `r` and `r1` agree on `v` and on the part in `D`
  have h3 : ⟪v, r⟫ = ⟪v, r1⟫ := by rw [hin, hone φ hφ]
  have h4 : ∀ x ∈ part (M := M) D, ⟪x, r⟫ = ⟪x, r1⟫ := by
    have hcl : IsClosed {x : gradClosure (M : Set ℂ) (zeroSpace M) | ⟪x, r⟫ = ⟪x, r1⟫} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    intro x hx
    refine closure_minimal ?_ hcl (show x ∈ closure _ from hx)
    rintro _ ⟨f, hf, rfl⟩
    let u : Test M := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
    have hu : tsupport u ⊆ points D := fun z hz => (hf.2.2 hz).2
    have e : gradLin M f = tv hM (lapT M u) := (tv_lap hM u).symm
    show ⟪gradLin M f, r⟫ = ⟪gradLin M f, r1⟫
    rw [e, hin, hone _ ((tsupport_lapT u).trans hu)]
  have hbD : b ∈ part (M := M) D := Submodule.starProjection_apply_mem _ v
  have h5 : ⟪r, v - b⟫ = ⟪v - b, r1⟫ := by
    rw [real_inner_comm, inner_sub_left, inner_sub_left, h3, h4 b hbD]
  rw [h5]
  -- stability
  have h6 : ∀ ε : ℝ, 0 < ε → |⟪v - b, r1⟫| ≤ √ε * ‖r1‖ := by
    intro ε hε
    let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    obtain ⟨V₀, hV₀, hDV, hg⟩ := hs φ' ε hε
    let V : Window := V₀ ⊓ M
    have hVM : V ≤ M := inf_le_right
    have hVD : D ≤ V := le_inf (subset_closure.trans hDV) hDM
    have hVg : gv (V : Set ℂ) φ ≤ gv (D : Set ℂ) φ + ε :=
      (P1150.cov_mono hV₀ (V := V) inf_le_left φ').trans hg
    set c := (part V).starProjection v
    have e1 : ⟪v - c, r1⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal v) r1
        (h2 V (subset_inter hDV hD))
    have e2 : ⟪c, b⟫ = ‖b‖ ^ 2 := by
      have a1 : ⟪b, v - c⟫ = 0 := (Submodule.mem_orthogonal _ _).1
        (Submodule.sub_starProjection_mem_orthogonal v) b (part_mono hVD hbD)
      have a2 : ⟪b, v - b⟫ = 0 := (Submodule.mem_orthogonal _ _).1
        (Submodule.sub_starProjection_mem_orthogonal v) b hbD
      rw [inner_sub_right] at a1 a2
      rw [real_inner_comm, ← real_inner_self_eq_norm_sq]; linarith
    have e3 : ‖c - b‖ ^ 2 ≤ ε := by
      rw [norm_sub_sq_real, e2]
      have a1 : ‖c‖ ^ 2 = gv (V : Set ℂ) φ := part_sq hM hVM φ
      have a2 : ‖b‖ ^ 2 = gv (D : Set ℂ) φ := part_sq hM hDM φ
      rw [a1, a2]; linarith
    have e4 : ⟪v - b, r1⟫ = ⟪c - b, r1⟫ := by
      rw [show v - b = (v - c) + (c - b) by abel, inner_add_left, e1, zero_add]
    rw [e4]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le e3) (norm_nonneg _))
  have h7 : Tendsto (fun ε : ℝ => √ε * ‖r1‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => √ε * ‖r1‖) (𝓝 0) (𝓝 (√0 * ‖r1‖)) :=
      ((Real.continuous_sqrt.tendsto 0).mul_const _)
    rw [Real.sqrt_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.1 (ge_of_tendsto h7 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h6 ε hε))

end CriticalFK.P1305
