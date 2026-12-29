import CriticalFK.P1323Density
import CriticalFK.P1305Exterior

/-! P1349: density with a cutoff. In a bounded window `M`, for a stable window `D` and an open
neighbourhood `O` of its closure, every test in `O` is, in the energy norm of `M`, a limit of sums of
a Laplacian of a test in `D` and a test in `O` off the closure of `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N37_4Fin (lapT)
open IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N30_2CompletedMultiplier (supportedEnergy mulGrad)
open IGBlueprint.Lib.N30_2MultiplierRiesz (testVector cutoffTest inner_mulGrad_test)
open scoped RealInnerProductSpace ContDiff
namespace CriticalFK.P1349
open P201 (gv adm)
open P801 (StableWindow)
open P1222 (tv tv_eq tv_sq)
open P1305 (toPlane dirTest lapT_dirTest)
open P1180 (lap)

/-- As `P1323.vec_zero`, with tests off the closure only. -/
theorem vec_zero {U : Window} (hU : ZBAdmissible U) (hne : (points U).Nonempty) {D : Window}
    (hD : StableWindow D) (hDU : closure (points D) ⊆ points U)
    {x : gradClosure (U : Set ℂ) (zeroSpace U)}
    (h1 : ∀ u : Test U, tsupport u ⊆ points D → ⟪testVector (lapT U u), x⟫ = 0)
    (h2 : ∀ a : Test U, tsupport a ⊆ (closure (points D))ᶜ → ⟪testVector a, x⟫ = 0) : x = 0 := by
  have hK : IsCompact (closure (points D)) := hD.bounded.isCompact_closure
  have hx : x ∈ supportedEnergy U (points D) := by
    refine P1323.mem_of_outer hU hne hD hDU fun V hVU hcV => ?_
    obtain ⟨χ, hχ, hb, hc, hs, hs'⟩ := P1323.exists_cutoff hK V.isOpen hcV
    exact Lib.N25_1.proper_cutoff_orth_mem_supported hne hU (O := (closure (points D))ᶜ) hχ hb hs
      (inter_subset_left.trans hs') (hc.fderiv (𝕜 := ℝ)) fun ψ hψ => h2 ψ hψ
  have h3 : ∀ w ∈ supportedEnergy U (points D), ⟪w, x⟫ = 0 := by
    intro w hw
    unfold supportedEnergy at hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
    refine closure_minimal ?_
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw
    rintro _ ⟨f, hf, rfl⟩
    have := h1 ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩ (hf.2.2.trans inter_subset_right)
    rwa [P1323.testVector_lapT hU hne] at this
  exact inner_self_eq_zero.1 (h3 x hx)

/-- The sums of a Laplacian in `D` and a test in `O` off the closure of `D`. -/
def sums (M D : Window) (O : Set ℂ) : Submodule ℝ (Test M) :=
  (P1323.inS M (points D)).map (lapT M : Test M →ₗ[ℝ] Test M) ⊔
    P1323.inS M (O ∩ (closure (points D))ᶜ)

theorem mem_closure_sums {M : Window} (hM : Bornology.IsBounded (points M))
    (hne : (points M).Nonempty) {D : Window} (hs : StableWindow D)
    (hD : closure (points D) ⊆ points M) {O : Set ℂ} (hO : IsOpen O)
    (hDO : closure (points D) ⊆ O) (φ : Test M) (hφ : tsupport φ ⊆ O) :
    tv hM φ ∈ ((sums M D O).map (tv hM)).topologicalClosure := by
  have hKc : IsCompact (closure (points D) ∪ tsupport φ) :=
    hs.bounded.isCompact_closure.union φ.hasCompactSupport
  obtain ⟨θ, c1, c2, c3a, c3b, c4, c5, -⟩ := P1155.exists_theta hKc hO (union_subset hDO hφ)
  have hab : ∀ z, |θ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [c3a z], c3b z⟩
  have hin : ∀ (ψ : Test M) (w : gradClosure (M : Set ℂ) (zeroSpace M)),
      ⟪tv hM ψ, mulGrad M θ c1 w⟫ = ⟪tv hM (cutoffTest θ c1 ψ), w⟫ := fun ψ w => by
    rw [tv_eq, tv_eq]
    exact inner_mulGrad_test hne (adm hM) c1 (c2.fderiv ℝ) zero_le_one hab ψ w
  have hone : ∀ ψ : Test M, tsupport ψ ⊆ closure (points D) ∪ tsupport φ →
      cutoffTest θ c1 ψ = ψ := fun ψ hψ => by
    ext z
    show θ z * ψ z = ψ z
    by_cases hz : z ∈ tsupport ψ
    · rw [c5 z (hψ hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  set S := ((sums M D O).map (tv hM)).topologicalClosure with hS
  have hSc : IsClosed (S : Set (gradClosure (M : Set ℂ) (zeroSpace M))) :=
    Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace S := hSc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
  intro r hr
  have hr' : ∀ ψ ∈ sums M D O, ⟪tv hM ψ, r⟫ = 0 := fun ψ hψ =>
    (Submodule.mem_orthogonal S r).1 hr _ (Submodule.le_topologicalClosure _ ⟨_, hψ, rfl⟩)
  have h0 : mulGrad M θ c1 r = 0 := by
    refine vec_zero (adm hM) hne hs hD (fun u hu => ?_) fun a ha => ?_
    · rw [← tv_eq hM, hin, hone _ (((P1305.tsupport_lapT u).trans hu).trans
        (subset_closure.trans subset_union_left))]
      exact hr' _ (Submodule.mem_sup_left ⟨u, hu, rfl⟩)
    · rw [← tv_eq hM, hin]
      exact hr' _ (Submodule.mem_sup_right fun z hz =>
        ⟨c4 (tsupport_mul_subset_left hz), ha (tsupport_mul_subset_right hz)⟩)
  rw [real_inner_comm, ← hone φ subset_union_right, ← hin, h0, inner_zero_right]

/-- **Density with a cutoff.** -/
theorem exists_split {M D : Window} {O : Set ℂ} (hM : Bornology.IsBounded (points M))
    (hs : StableWindow D) (hO : IsOpen O) (hDO : closure (points D) ⊆ O) (hOM : O ⊆ points M)
    (χ : PlaneTest) (hχ : tsupport χ ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : zsSub (points D)) (a : PlaneTest), tsupport a ⊆ O ∩ (closure (points D))ᶜ ∧
      greenCov (points M) (χ - lap u - a : PlaneTest) (χ - lap u - a : PlaneTest) ≤ ε := by
  by_cases hne : (points M).Nonempty
  swap
  · have h0 : χ = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, hOM (hχ hz)⟩
    refine ⟨0, 0, ?_, ?_⟩
    · have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
      rw [this]; exact empty_subset _
    · have : ((χ - lap (0 : zsSub (points D)) - 0 : PlaneTest) : ℂ → ℝ) = 0 := by
        have h1 : ((0 : zsSub (points D)).1 : ℂ → ℝ) = 0 := rfl
        have h2 : tsupport (lap (0 : zsSub (points D)) : ℂ → ℝ) ⊆ ∅ :=
          (P1180.tsupport_lap _).trans (by rw [h1, tsupport_eq_empty_iff.2 rfl])
        funext z
        have h3 : lap (0 : zsSub (points D)) z = 0 := image_eq_zero_of_notMem_tsupport (h2 ·)
        show χ z - lap (0 : zsSub (points D)) z - 0 = 0
        rw [h3, h0]; simp
      rw [this, P801.greenCov_zero]; exact hε.le
  have hDM : D ≤ M := (subset_closure.trans hDO).trans hOM
  let φ : Test M := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ.trans hOM⟩
  have hm := mem_closure_sums hM hne hs (hDO.trans hOM) hO hDO φ hχ
  have hm' : tv hM φ ∈ closure (((sums M D O).map (tv hM) : Submodule ℝ _) :
      Set (gradClosure (M : Set ℂ) (zeroSpace M))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hm
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hm' (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  obtain ⟨_, ⟨u, hu, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hψ
  let u' : zsSub (points D) := ⟨u, u.contDiff, u.hasCompactSupport, hu⟩
  refine ⟨u', toPlane a, ha, ?_⟩
  have e : ((φ - (lapT M u + a) : Test M) : ℂ → ℝ) = (χ - lap u' - toPlane a : PlaneTest) := by
    funext z
    show χ z - (lapT M u z + a z) = χ z - lap u' z - a z
    have : lapT M u z = lap u' z := lapT_dirTest hDM u' z
    rw [this]; ring
  rw [← e]
  show gv (M : Set ℂ) (φ - (lapT M u + a)) ≤ ε
  rw [← tv_sq hM, map_sub]
  rw [dist_eq_norm] at hd
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
  rwa [Real.sq_sqrt hε.le] at h3

end CriticalFK.P1349
