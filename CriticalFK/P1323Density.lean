import CriticalFK.P1308Plan
import CriticalFK.P801Stable
import IGBlueprint.Lib.N25_1MarkovGrid
import IGBlueprint.Lib.N26_1FinPlate

/-! P1323: deterministic density for stable windows (`P1308.Gap1`). An energy vector of the
ambient window which sees no test off `D` lies in the energy space of every neighbourhood of
`closure D` (cutoff); by stability these spaces decrease to the one of `D`; there it is killed
by the Laplacians of the tests in `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint.Lib.N37_4Fin (lapT lapT_eq zsT)
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz ambientRiesz_mem)
open IGBlueprint.Lib.N30_2MultiplierRiesz (testVector)
open IGBlueprint.Lib.N30_2CompletedMultiplier (supportedEnergy)
open IGBlueprint.Lib.N26_1Fin
open scoped RealInnerProductSpace ContDiff Manifold
namespace CriticalFK.P1323
open S10 P801

/-- A smooth cutoff between a compact set and an open neighbourhood. -/
theorem exists_cutoff {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ V ∧ tsupport (fun z => 1 - χ z) ⊆ Kᶜ := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨f, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ) hK.isClosed hKL
  have hs : tsupport (f : ℂ → ℝ) ⊆ L :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hL.isClosed
  refine ⟨f, f.contMDiff.contDiff, fun z => h01 z,
    hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLV, fun z hz hzK => ?_⟩
  have h2 : ∀ᶠ w in 𝓝 z, f w = 1 := h1.filter_mono (nhds_le_nhdsSet hzK)
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  filter_upwards [h2] with w hw
  simp [hw]

variable {U : Window} (hU : ZBAdmissible U)

include hU in
theorem testVector_coe (hne : (points U).Nonempty) (φ : Test U) :
    ((testVector φ : gradClosure (U : Set ℂ) (zeroSpace U)) : GradSpace (U : Set ℂ)) =
      ambientRiesz U φ :=
  (ambientRiesz_eq hU le_rfl (zbRiesz_mem φ) fun _ hf =>
    inner_zbRiesz_gradFeat hU (hasPos hne) φ hf).symm

include hU in
theorem testVector_lapT (hne : (points U).Nonempty) (u : Test U) :
    testVector (lapT U u) = gradLin U (zsT u) := by
  refine Subtype.ext ?_
  rw [testVector_coe hU hne, lapT_eq]
  exact ambientRiesz_lap hU le_rfl (zsT u)

/-- The test vectors as a linear map. -/
def tL (hne : (points U).Nonempty) : Test U →ₗ[ℝ] gradClosure (U : Set ℂ) (zeroSpace U) where
  toFun := testVector
  map_add' φ ψ := Subtype.ext <| by
    rw [Submodule.coe_add, testVector_coe hU hne, testVector_coe hU hne, testVector_coe hU hne,
      ambientRiesz_add hU le_rfl]
  map_smul' c φ := Subtype.ext <| by
    rw [RingHom.id_apply, Submodule.coe_smul, testVector_coe hU hne, testVector_coe hU hne,
      ambientRiesz_smul hU le_rfl]

include hU in
theorem cov_eq (hne : (points U).Nonempty) (φ : Test U) :
    greenCov (points U) φ φ = ‖testVector φ‖ ^ 2 := by
  rw [greenCov_eq hU le_rfl, real_inner_self_eq_norm_sq, ← testVector_coe hU hne]; rfl

include hU in
/-- A vector which is orthogonal to all test vectors vanishes. -/
theorem eq_zero_of_tests (hne : (points U).Nonempty)
    {x : gradClosure (U : Set ℂ) (zeroSpace U)}
    (h : ∀ φ : Test U, ⟪x, testVector φ⟫ = 0) : x = 0 := by
  have h1 : ∀ w : gradClosure (U : Set ℂ) (zeroSpace U), ⟪x, w⟫ = 0 := fun w => by
    refine (denseRange_gradLin U).induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun f => ?_
    have := h (lapT U ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩)
    rwa [testVector_lapT hU hne] at this
  exact inner_self_eq_zero.1 (h1 x)

theorem supported_mono {A B : Set ℂ} (h : A ⊆ B) : supportedEnergy U A ≤ supportedEnergy U B := by
  refine Submodule.topologicalClosure_mono (Submodule.map_mono fun f hf => ?_)
  exact ⟨hf.1, hf.2.1, hf.2.2.trans (inter_subset_inter_right _ h)⟩

local instance (A : Set ℂ) : CompleteSpace (supportedEnergy U A) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

include hU in
/-- **Stability.** The energy spaces of the neighbourhoods of `closure D` decrease to that of `D`. -/
theorem mem_of_outer (hne : (points U).Nonempty) {D : Window} (hD : StableWindow D)
    (hDU : closure (points D) ⊆ points U) {x : gradClosure (U : Set ℂ) (zeroSpace U)}
    (hx : ∀ V : Window, V ≤ U → closure (points D) ⊆ points V →
      x ∈ supportedEnergy U (points V)) : x ∈ supportedEnergy U (points D) := by
  have hDU' : D ≤ U := fun z hz => hDU (subset_closure hz)
  set PD := (supportedEnergy U (points D)).starProjection with hPD
  suffices h : x - PD x = 0 by
    rw [sub_eq_zero.1 h]; exact Submodule.starProjection_apply_mem _ _
  refine eq_zero_of_tests hU hne fun φ => ?_
  have key : ∀ ε : ℝ, 0 < ε → |⟪x - PD x, testVector φ⟫| ≤ ‖x‖ * Real.sqrt ε := by
    intro ε hε
    let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    obtain ⟨V₀, hb, hc, hg⟩ := hD φ' ε hε
    set V : Window := V₀ ⊓ U with hV
    have hVU : V ≤ U := inf_le_right
    have hcV : closure (points D) ⊆ points V := subset_inter hc hDU
    have hg' : greenCov (points V) φ φ ≤ greenCov (points D) φ φ + ε :=
      (greenCov_mono (W := V) (V := V₀) inter_subset_left hb φ').trans hg
    set PV := (supportedEnergy U (points V)).starProjection with hPV
    have hle : supportedEnergy U (points D) ≤ supportedEnergy U (points V) :=
      supported_mono (subset_closure.trans hcV)
    have nV : ‖PV (testVector φ)‖ ^ 2 = greenCov (points V) φ φ :=
      Lib.N25_1.norm_sq_proj_supportedEnergy hU hVU φ
    have nD : ‖PD (testVector φ)‖ ^ 2 = greenCov (points D) φ φ :=
      Lib.N25_1.norm_sq_proj_supportedEnergy hU hDU' φ
    have mD : PD (testVector φ) ∈ supportedEnergy U (points D) :=
      Submodule.starProjection_apply_mem _ _
    have e1 : ⟪PV (testVector φ), PD (testVector φ)⟫ = ‖PD (testVector φ)‖ ^ 2 := by
      rw [hPV, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (hle mD), ← real_inner_self_eq_norm_sq, hPD,
        Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 mD]
    have e2 : ‖PV (testVector φ) - PD (testVector φ)‖ ≤ Real.sqrt ε := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_sub_sq_real, e1, nV, nD]
      linarith
    have e3 : ⟪x - PD x, testVector φ⟫ = ⟪x, PV (testVector φ) - PD (testVector φ)⟫ := by
      have e4 : ⟪x, PV (testVector φ)⟫ = ⟪x, testVector φ⟫ := by
        rw [hPV, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 (hx V hVU hcV)]
      rw [inner_sub_left, inner_sub_right, e4, hPD, Submodule.inner_starProjection_left_eq_right]
    rw [e3]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left e2 (norm_nonneg _))
  have hlim : Tendsto (fun ε : ℝ => ‖x‖ * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ‖x‖ * Real.sqrt ε) (𝓝 0) (𝓝 (‖x‖ * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))

include hU in
/-- The energy vector which sees neither Laplacians in `D` nor tests off `D` vanishes. -/
theorem vec_zero (hne : (points U).Nonempty) {D : Window} (hD : StableWindow D)
    (hDU : closure (points D) ⊆ points U) {x : gradClosure (U : Set ℂ) (zeroSpace U)}
    (h1 : ∀ u : Test U, tsupport u ⊆ points D → ⟪testVector (lapT U u), x⟫ = 0)
    (h2 : ∀ a : Test U, Disjoint (tsupport a) (points D) → ⟪testVector a, x⟫ = 0) : x = 0 := by
  have hK : IsCompact (closure (points D)) := hD.bounded.isCompact_closure
  have hx : x ∈ supportedEnergy U (points D) := by
    refine mem_of_outer hU hne hD hDU fun V hVU hcV => ?_
    obtain ⟨χ, hχ, hb, hc, hs, hs'⟩ := exists_cutoff hK V.isOpen hcV
    exact Lib.N25_1.proper_cutoff_orth_mem_supported hne hU (O := (closure (points D))ᶜ) hχ hb hs
      (inter_subset_left.trans hs') (hc.fderiv (𝕜 := ℝ)) fun ψ hψ =>
        h2 ψ (disjoint_left.2 fun z hz hzD => hψ hz (subset_closure hzD))
  have h3 : ∀ w ∈ supportedEnergy U (points D), ⟪w, x⟫ = 0 := by
    intro w hw
    unfold supportedEnergy at hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
    refine closure_minimal ?_
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw
    rintro _ ⟨f, hf, rfl⟩
    have := h1 ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩ (hf.2.2.trans inter_subset_right)
    rwa [testVector_lapT hU hne] at this
  exact inner_self_eq_zero.1 (h3 x hx)

/-- Tests supported in a set. -/
def inS (U : Window) (F : Set ℂ) : Submodule ℝ (Test U) where
  carrier := {u | tsupport u ⊆ F}
  zero_mem' := by
    show tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ F
    simp [tsupport]
  add_mem' := fun {a b} ha hb => (tsupport_add (a : ℂ → ℝ) b).trans (union_subset ha hb)
  smul_mem' := fun c a ha => (tsupport_smul_subset_right (fun _ : ℂ => c) (a : ℂ → ℝ)).trans ha

/-- **Density for stable windows.** -/
theorem Gap1_of : CriticalFK.P1308.Gap1 := by
  intro U D hU hD _ hDU ψ ε hε
  by_cases hne : (points U).Nonempty
  swap
  · refine ⟨0, 0, (inS U (points D)).zero_mem, ?_, ?_⟩
    · exact disjoint_left.2 fun z hz _ => hne ⟨z, (0 : Test U).tsupport_subset hz⟩
    · have h0 : ((ψ - (P1308.lap U 0 + 0) : Test U) : ℂ → ℝ) = 0 := funext fun z =>
        image_eq_zero_of_notMem_tsupport fun hz =>
          hne ⟨z, (ψ - (P1308.lap U 0 + 0) : Test U).tsupport_subset hz⟩
      show greenCov (points U) (ψ - (P1308.lap U 0 + 0) : Test U)
        (ψ - (P1308.lap U 0 + 0) : Test U) ≤ ε
      rw [h0, greenCov_zero]; exact hε.le
  set S : Submodule ℝ (gradClosure (U : Set ℂ) (zeroSpace U)) :=
    ((inS U (points D)).map (lapT U : Test U →ₗ[ℝ] Test U) ⊔ inS U (points D)ᶜ).map
      (tL hU hne) with hS
  have hbot : Sᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hxS : ∀ φ ∈ (inS U (points D)).map (lapT U : Test U →ₗ[ℝ] Test U) ⊔ inS U (points D)ᶜ,
        ⟪testVector φ, x⟫ = 0 := fun φ hφ =>
      (Submodule.mem_orthogonal _ _).1 hx _ ⟨φ, hφ, rfl⟩
    exact vec_zero hU hne hD hDU (fun u hu => hxS _ (Submodule.mem_sup_left ⟨u, hu, rfl⟩))
      fun a ha => hxS _ (Submodule.mem_sup_right (subset_compl_iff_disjoint_right.2 ha))
  have hy : testVector ψ ∈ closure (S : Set (gradClosure (U : Set ℂ) (zeroSpace U))) := by
    rw [← Submodule.topologicalClosure_coe, (Submodule.topologicalClosure_eq_top_iff).2 hbot]
    trivial
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hy (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  obtain ⟨_, ⟨u, hu, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hφ
  refine ⟨u, a, hu, subset_compl_iff_disjoint_right.1 ha, ?_⟩
  have e : testVector (ψ - (lapT U u + a)) = testVector ψ - testVector (lapT U u + a) :=
    (tL hU hne).map_sub _ _
  show greenCov (points U) (ψ - (lapT U u + a) : Test U) (ψ - (lapT U u + a) : Test U) ≤ ε
  rw [cov_eq hU hne, e]
  rw [dist_eq_norm] at hd
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
  rw [Real.sq_sqrt hε.le] at h3
  exact h3

end CriticalFK.P1323
