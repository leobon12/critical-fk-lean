import CriticalFK.P104Post
import CriticalFK.S07DefsRecursiveLaws
import MoT.S03A5I
import MoT.S03A1BG
import IGBlueprint.Lib.N27_1FinAtm

/-! P155, part 10: the boundary length of a field does not change when the field is changed in a compact part of the inside. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05

/-- The two fields agree on all tests supported off `K`. -/
def Off {U : Window} (K : Set ℂ) (h h' : Fld U) : Prop := ∀ φ : Test U, Disjoint (tsupport φ) K → h φ = h' φ

theorem Off.symm {U : Window} {K : Set ℂ} {h h' : Fld U} (H : Off K h h') : Off K h' h := fun φ hφ => (H φ hφ).symm

theorem Off.mono {U : Window} {K K' : Set ℂ} {h h' : Fld U} (H : Off K h h') (hK : ∀ z ∈ points U, z ∈ K → z ∈ K') : Off K' h h' :=
  fun φ hφ => H φ (Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 hφ hz (hK z (φ.tsupport_subset hz) hz'))

theorem Off.rfl' {U : Window} {K : Set ℂ} {h : Fld U} : Off K h h := fun _ _ => rfl

theorem off_empty {U : Window} {h h' : Fld U} (H : Off ∅ h h') : h = h' := S03S2.fext fun φ => H φ (Set.disjoint_empty _)

theorem Off.pull {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) {K : Set ℂ} {h h' : Fld U}
    (H : Off K h h') : Off (f ⁻¹' K) (pullAdd V f b h) (pullAdd V f b h') := fun φ hφ => by
  obtain ⟨ψ, hψ, hs⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  rw [hψ.apply hf.diff hf.inj hf.maps hb, hψ.apply hf.diff hf.inj hf.maps hb, H ψ]
  refine Set.disjoint_left.2 fun y hy hyK => ?_
  obtain ⟨z, hz, rfl⟩ := hs hy
  exact Set.disjoint_left.1 hφ hz hyK

theorem Off.chg {U V : Window} (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) {K : Set ℂ} {h h' : Fld U}
    (H : Off K h h') : Off (f ⁻¹' K) (chg γ V f h) (chg γ V f h') := Off.pull hf (hf.corr_cont γ) H

/-- A compact set of the image has a compact preimage. -/
theorem compact_pre {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ f '' points V) :
    IsCompact (f ⁻¹' K ∩ points V) := by
  have h1 : ∀ x ∈ points V, Function.invFunOn f (points V) (f x) = x := fun x hx => hf.inj.leftInvOn_invFunOn hx
  have h2 := SmallGammaGeodesics.CC.continuousOn_leftInv (W := points V) V.isOpen hf.diff hf.inj h1
  have h3 := hK.image_of_continuousOn (h2.mono hs)
  convert h3 using 1
  ext z
  constructor
  · rintro ⟨h4, h5⟩; exact ⟨f z, h4, h1 z h5⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hs hy
    rw [h1 x hx]; exact ⟨hy, hx⟩

theorem edge_test {x s : ℝ} {z : ℂ} (hz : z ∈ tsupport (atScale edgeBump (x : ℂ) s)) : dist z x ≤ Real.exp (-s) := by
  have h1 := S03A5.edge_tsupp (S03A1B.tsupport_atScale edgeBump x s hz)
  have h2 : ‖(Real.exp s : ℝ) • (z - (x : ℂ))‖ ≤ 1 := by
    calc _ = ‖((Real.exp s : ℝ) • (z - (x : ℂ)) - Complex.I / 2) + Complex.I / 2‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 4 + 1 / 2 := (norm_add_le _ _).trans (add_le_add h1 (by simp))
      _ ≤ 1 := by norm_num
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le] at h2
  rw [dist_eq_norm, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos s), mul_comm]
  exact h2

/-- On a compact part of the edge the approximations agree from some level on. -/
theorem edgeApp_eq {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points hWin) {h h' : HField} (H : Off K h h') {C : Set ℝ} (hC : IsCompact C) (γ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ C, ∀ s ≥ (n : ℝ), edgeDens γ h s x = edgeDens γ h' s x := by
  have hC' : IsCompact ((fun x : ℝ => (x : ℂ)) '' C) := hC.image Complex.continuous_ofReal
  have hd : Disjoint ((fun x : ℝ => (x : ℂ)) '' C) K := Set.disjoint_left.2 fun z hz hzK => by
    obtain ⟨x, -, rfl⟩ := hz
    have := S03F1.mem_half.1 (hKU hzK)
    simp at this
  obtain ⟨δ, hδ, h1⟩ := hd.exists_thickenings hC' hK.isClosed
  obtain ⟨n₀, hn₀⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ)).exists
  refine ⟨n₀, fun n hn x hx s hs => ?_⟩
  unfold edgeDens
  split_ifs with hb
  · congr 3
    refine H _ (Set.disjoint_left.2 fun z hz hzK => ?_)
    have hz' : z ∈ tsupport (atScale edgeBump (x : ℂ) s) := by
      refine closure_mono (fun w hw => ?_) hz
      by_contra h0
      exact hw ((S10.edT_coe s x w).trans (by simpa using h0))
    have h2 : dist z x < δ := (edge_test hz').trans_lt (lt_of_le_of_lt (Real.exp_le_exp.2 (by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith)) hn₀)
    exact Set.disjoint_left.1 h1 (Metric.mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, h2⟩) (Metric.self_subset_thickening hδ _ hzK)
  · rfl

theorem int_density {g g' : ℝ → ℝ≥0∞} {C : Set ℝ} (hC : MeasurableSet C) (h : ∀ x ∈ C, g x = g' x) {f : ℝ → ℝ} (hf : ∀ x ∉ C, f x = 0) :
    ∫ x, f x ∂volume.withDensity g = ∫ x, f x ∂volume.withDensity g' := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) fun x hx => hf x hx,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (μ := volume.withDensity g') fun x hx => hf x hx,
    restrict_withDensity hC, restrict_withDensity hC,
    withDensity_congr_ae ((ae_restrict_iff' hC).2 (ae_of_all _ h))]

theorem vague_iff {J : Set ℝ} {a b : ℕ → Measure ℝ} (h : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ᶠ k in atTop, ∫ t, f t ∂a k = ∫ t, f t ∂b k)
    (ν : Measure ℝ) : QuantumZipper.IsVagueLimitOnR J a ν ↔ QuantumZipper.IsVagueLimitOnR J b ν := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun f => forall_congr' fun h1 => forall_congr' fun h2 =>
    forall_congr' fun _ => tendsto_congr' ((h f h1 h2))

/-- **The boundary length of a half-plane field is local.** -/
theorem edgeLen_eq {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points hWin) {h h' : HField} (H : Off K h h') (γ : ℝ) (J : Set ℝ) :
    edgeLen γ J h = edgeLen γ J h' := by
  have e : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) = QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h') := by
    funext ν
    refine propext (vague_iff (fun f hf hc => ?_) ν)
    obtain ⟨n₀, hn₀⟩ := edgeApp_eq hK hKU H hc.isCompact γ
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually_ge_atTop n₀] with j hj
    refine int_density hc.isCompact.measurableSet (fun x hx => ?_) fun x hx => image_eq_zero_of_notMem_tsupport hx
    congr 2
    refine intervalIntegral.integral_congr fun s hs => hn₀ _ hj x hx s ?_
    rw [uIcc_of_le (by have : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
                       linarith)] at hs
    exact hs.1
  classical
  have k : ∀ {p q : Measure ℝ → Prop}, p = q → (if H : ∃ ν, p ν then H.choose else 0) = if H : ∃ ν, q ν then H.choose else 0 := by
    rintro p _ rfl; rfl
  exact k e

theorem critical_eq {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points hWin) {h h' : HField} (H : Off K h h') (J : Set ℝ) :
    boundaryCritical hWin J h = boundaryCritical hWin J h' := by
  have e : ∀ a : ℕ → ℝ, BoundarySequenceLimit J a h = BoundarySequenceLimit J a h' := fun a => by
    funext μ; unfold BoundarySequenceLimit boundaryBelow
    simp only [edgeLen_eq hK hKU H]
  classical
  have k : ∀ {p q : Measure ℝ → Prop}, p = q → (if H : ∃ ν, p ν then H.choose else 0) = if H : ∃ ν, q ν then H.choose else 0 := by
    rintro p _ rfl; rfl
  exact k (e _)

/-- **The boundary length of a strip field is local.** -/
theorem strip_eq {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points quantumStrip) {h h' : StripField} (H : Off K h h') :
    stripLengthInitial 2 h = stripLengthInitial 2 h' := by
  have hl := S06P9.conf_log
  have hs : K ⊆ Complex.log '' points hWin := fun z hz => ⟨Complex.exp z, S06O2.conf_exp.maps (hKU hz), by
    have h1 := S06O2.mem_strip.1 (hKU hz)
    exact Complex.log_exp (by linarith [h1.1, Real.pi_pos]) h1.2.le⟩
  have h1 : Off (Complex.log ⁻¹' K ∩ points hWin) (chg 2 hWin Complex.log h) (chg 2 hWin Complex.log h') :=
    (Off.chg 2 hl H).mono fun z hz hz' => ⟨hz', hz⟩
  unfold stripLengthInitial
  rw [ite_eq_left rfl, ite_eq_left rfl]
  unfold stripBoundaryCritical
  rw [critical_eq (compact_pre hl hK hs) inter_subset_right h1]

theorem length_eq' {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points quantumStrip) {h h' : StripField} (H : Off K h h') :
    stripLength 2 h = stripLength 2 h' := by
  unfold stripLength; rw [strip_eq hK hKU H]

/-- A chart which is constant forgets the field. -/
theorem pull_const {U V : Window} (hV : (points V).Nonempty) {f : ℂ → ℂ} {c : ℂ} (hf : EqOn f (fun _ => c) (points V)) (b : ℂ → ℝ) (h h' : Fld U) :
    pullAdd V f b h = pullAdd V f b h' := by
  obtain ⟨φ, hφ0⟩ := Lib.N27_1Fin.exists_test hV
  obtain ⟨z, hφ⟩ : ∃ z, φ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (S06O2.test_ext fun z => (h z).trans (by rfl))
  have hz : z ∈ points V := by_contra fun h => hφ (S03F1.test_off φ h)
  have hd : deriv f z = 0 := by rw [hf.deriv V.isOpen hz]; simp
  have hno : ∀ (g : Fld U) (k : Fld V), ¬ PullAdd f b g k := fun g k H => by
    obtain ⟨ψ, -, h2, -⟩ := H φ
    exact hφ (by rw [← h2 z hz, hd]; simp)
  unfold pullAdd
  congr 1
  funext k
  exact propext ⟨fun H => absurd H (hno h k), fun H => absurd H (hno h' k)⟩

end CriticalFK.P155
