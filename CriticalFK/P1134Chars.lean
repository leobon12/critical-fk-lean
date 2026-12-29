import CriticalFK.P1134Piece
import IGBlueprint.Lib.N42_1CharLimit

/-! P1134: scalar conditional Gaussian characters, given the new record, for
every ambient test: cutoffs on both sides and an L¹ limit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (gv gv_congr gv_smul gv_union meas_gv mulT)
open P801
open IGBlueprint.Lib.N32_3FinSp (ev continuous_ev norm_ev ev_add char_ev)
open IGBlueprint.Lib.N25_1Fin (continuous_cis norm_cis cis_add measurable_cis)

variable {U : Window}

abbrev Ix := Finset ℕ × Finset ℕ

/-- The indices of the balls inside `W`, and of the balls in the rest. -/
def kap (N : ℕ) (O W : Window) : Ix :=
  (sel N fun p => points (win p) ⊆ points W,
    sel N fun p => points (win p) ⊆ points O ∧ Disjoint (closure (points (win p))) (points W))

theorem mem_sel {N : ℕ} {Q : ℕ → Prop} {p : ℕ} : p ∈ sel N Q ↔ p < N ∧ Q p := by
  unfold sel; rw [Finset.mem_filter, Finset.mem_range]

def tA (φ : Test U) (s : Finset ℕ) : Test U := mulT (chi s) (chi_smooth s) φ

/-- The error of the two-sided cutoff. -/
def err (φ : Test U) (i : Ix) : Test U := tA φ i.1 + tA φ i.2 - φ

theorem err_apply (φ : Test U) (i : Ix) (z : ℂ) : err φ i z = (chi i.1 z + chi i.2 z - 1) * φ z := by
  show chi i.1 z * φ z + chi i.2 z * φ z - φ z = _
  ring

theorem err_sq (φ : Test U) (i : Ix) (z : ℂ) : err φ i z ^ 2 ≤ φ z ^ 2 := by
  rw [err_apply, mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [chi_nn i.1 z, chi_nn i.2 z, chi_le i.1 z, chi_le i.2 z]

theorem tA_supp (φ : Test U) (s : Finset ℕ) : tsupport (tA φ s) ⊆ ⋃ p ∈ s, points (win p) :=
  (tsupport_mul_subset_left (f := chi s) (g := φ)).trans (chi_supp s)

theorem kap_in (φ : Test U) (N : ℕ) (O W : Window) :
    tsupport (tA φ (kap N O W).1) ⊆ points W ∧ Rest O W (tA φ (kap N O W).2) := by
  refine ⟨(tA_supp φ _).trans (iUnion₂_subset fun p hp => (mem_sel.1 hp).2),
    (tA_supp φ _).trans (iUnion₂_subset fun p hp => (mem_sel.1 hp).2.1), ?_⟩
  refine Disjoint.mono_left (tA_supp φ _) ?_
  simp only [disjoint_iUnion_left]
  exact fun p hp => (mem_sel.1 hp).2.2.mono_left subset_closure

section Var
variable (hU : Bornology.IsBounded (points U))
include hU

theorem err_bound (φ : Test U) : ∃ K : ℝ, ∀ (V : Window) (i : Ix), V ≤ U → gv (points V) (err φ i) ≤ K := by
  obtain ⟨C, hC, hP⟩ := P201.gv_le_l2 hU
  have hi : ∀ χ : Test U, Integrable fun z => χ z ^ 2 := fun χ =>
    P201.sq_int χ.continuous χ.hasCompactSupport
  refine ⟨C * ∫ z, φ z ^ 2, fun V i hV => (hP V hV _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact (setIntegral_le_integral (hi _) (ae_of_all _ fun z => sq_nonneg _)).trans
    (integral_mono (hi _) (hi φ) fun z => err_sq φ i z)

theorem err_tendsto {O W : Window} (hO : O ≤ U) (hs : Split O W) (φ : Test U) :
    Tendsto (fun N => gv (points O) (err φ (kap N O W))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := P201.gv_le_l2 hU
  obtain ⟨R, hR, hd⟩ := hs
  have hRO : points R ⊆ points O := fun z hz => hR.symm.subset (Or.inr hz)
  have hlim : Tendsto (fun N => ∫ z in points O, err φ (kap N O W) z ^ 2) atTop
      (𝓝 (∫ z in points O, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun N => ((err φ _).continuous.pow 2).aestronglyMeasurable)
      (P201.sq_int φ.continuous φ.hasCompactSupport).integrableOn
      (fun N => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact err_sq φ _ z
    · filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      rcases hR.subset hz with hW | hzR
      · obtain ⟨p, h1, h2⟩ := exists_bmp W.isOpen hW
        filter_upwards [chi_event (Q := fun p => points (win p) ⊆ points W) h1 h2] with N hN
        have h3 : chi (kap N O W).2 z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (chi_supp _ h)
          exact Set.disjoint_left.1 (mem_sel.1 hq).2.2 (subset_closure h4) hW
        rw [err_apply, h3, show chi (kap N O W).1 z = 1 from hN]; ring
      · obtain ⟨p, h1, h2⟩ := exists_bmp R.isOpen hzR
        have h1' : points (win p) ⊆ points O ∧ Disjoint (closure (points (win p))) (points W) :=
          ⟨h1.trans hRO, (hd.symm.mono_left h1).closure_left W.isOpen⟩
        filter_upwards [chi_event (Q := fun p => points (win p) ⊆ points O ∧
          Disjoint (closure (points (win p))) (points W)) h1' h2] with N hN
        have h3 : chi (kap N O W).1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (chi_supp _ h)
          exact Set.disjoint_left.1 hd ((mem_sel.1 hq).2 h4) hzR
        rw [err_apply, h3, show chi (kap N O W).2 z = 1 from hN]; ring
  have h1 := hlim.const_mul C
  rw [integral_zero, mul_zero] at h1
  exact squeeze_zero (fun N => vnn hU hO _) (fun N => hP O hO _) h1

end Var

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window}

omit mΩ in
theorem Xc_add (a b : Test U) (ω : Ω) : Xc G h g (a + b) ω = Xc G h g a ω + Xc G h g b ω := by
  unfold Xc; split_ifs
  · rw [map_add, map_add]; ring
  · ring

namespace Setup
variable (S : Setup 𝒢 P U G h g O W)
include S

theorem kap_meas (N : ℕ) : Measurable[𝒢] fun ω => kap N (O ω) (W ω) := by
  have h1 := @sel_measurable Ω 𝒢 N (fun ω p => points (win p) ⊆ points (W ω))
    fun p => S.mW (P201.meas_sub (win p).isOpen)
  have h2 := @sel_measurable Ω 𝒢 N (fun ω p => points (win p) ⊆ points (O ω) ∧
      Disjoint (closure (points (win p))) (points (W ω)))
    fun p => @MeasurableSet.inter Ω 𝒢 _ _ (S.full.om (P201.meas_sub (win p).isOpen))
      (S.mW (meas_disjoint isClosed_closure))
  exact h1.prodMk h2

variable [IsProbabilityMeasure P]

/-- The stage: the reading of the two-sided cutoff of the test. -/
def stage (_ : Setup 𝒢 P U G h g O W) (φ : Test U) (N : ℕ) (ω : Ω) : ℝ :=
  Xc G h g φ ω + Xc G h g (err φ (kap N (O ω) (W ω))) ω

omit [IsProbabilityMeasure P] in
theorem stage_eq (φ : Test U) {N : ℕ} {ω : Ω} {i : Ix} (hi : kap N (O ω) (W ω) = i) :
    S.stage φ N ω = Xc G h g (tA φ i.1 + tA φ i.2) ω := by
  unfold stage
  rw [hi, ← Xc_add]
  congr 1
  unfold err; abel

theorem err_L2 (φ : Test U) (N : ℕ) :
    MemLp (fun ω => Xc G h g (err φ (kap N (O ω) (W ω))) ω) 2 P ∧
      ∫ ω, Xc G h g (err φ (kap N (O ω) (W ω))) ω ^ 2 ∂P ≤
        ∫ ω, (if ω ∈ G then gv (points (O ω ⊓ U)) (err φ (kap N (O ω) (W ω))) else 0) ∂P := by
  obtain ⟨K, hK⟩ := err_bound S.bdd φ
  exact S.Xc_second (S.kap_meas N) (err φ) fun ω i => hK _ i inf_le_right

theorem stage_int (φ : Test U) (N : ℕ) : Integrable (S.stage φ N) P :=
  (S.Xc_int φ).add ((S.err_L2 φ N).1.integrable one_le_two)

theorem stage_lim (φ : Test U) :
    Tendsto (fun N => ∫ ω, ‖S.stage φ N ω - Xc G h g φ ω‖ ∂P) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := err_bound S.bdd φ
  let V : ℕ → Ω → ℝ := fun N ω =>
    if ω ∈ G then gv (points (O ω ⊓ U)) (err φ (kap N (O ω) (W ω))) else 0
  have hle := S.full.le
  have hVm : ∀ N, Measurable (V N) := fun N =>
    Measurable.ite (hle _ S.full.success) (comp_idx (f := fun i ω => gv (points (O ω ⊓ U)) (err φ i))
      (fun i => (S.varO (err φ i)).mono hle le_rfl) ((S.kap_meas N).mono hle le_rfl)) measurable_const
  have hlim : Tendsto (fun N => ∫ ω, V N ω ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |K|)
      (fun N => (hVm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) ?_
    · show ‖ite _ _ _‖ ≤ _
      split_ifs
      · rw [Real.norm_of_nonneg (vnn S.bdd inf_le_right _)]
        exact (hK _ _ inf_le_right).trans (le_abs_self K)
      · rw [norm_zero]; exact abs_nonneg K
    · filter_upwards [S.incl] with ω h1
      by_cases hG : ω ∈ G
      · obtain ⟨hO, -, hs⟩ := h1 hG
        simp only [V, ite_eq_left hG, inf_eq_left.2 hO]
        exact err_tendsto S.bdd hO hs φ
      · simp only [V, ite_eq_right hG]; exact tendsto_const_nhds
  rw [integral_zero] at hlim
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h2
  refine squeeze_zero (fun N => integral_nonneg fun _ => norm_nonneg _) (fun N => ?_) h2
  have h3 : ∀ ω, S.stage φ N ω - Xc G h g φ ω = Xc G h g (err φ (kap N (O ω) (W ω))) ω := fun ω => by
    unfold stage; ring
  simp only [h3]
  exact (first_le (S.err_L2 φ N).1).trans (Real.sqrt_le_sqrt (S.err_L2 φ N).2)

/-- The variance on `W` of a test, on the success event. -/
def vW (_ : Setup 𝒢 P U G h g O W) (φ : Test U) (ω : Ω) : ℝ :=
  if ω ∈ G then gv (points (W ω ⊓ U)) φ else 0

theorem stage_char (φ : Test U) (N : ℕ) :
    P[fun ω => cis (S.stage φ N ω) | newRec 𝒢 G h O W] =ᵐ[P] fun ω =>
      charGaussian ((P[S.stage φ N | newRec 𝒢 G h O W]) ω)
        (S.vW (φ + err φ (kap N (O ω) (W ω))) ω) := by
  have hle := S.newRec_le
  have hGH : 𝒢 ≤ newRec 𝒢 G h O W := le_newRec
  have hG := S.full.success
  have hci : ∀ {X : Ω → ℝ}, Integrable X P → Integrable (fun ω => cis (X ω)) P := fun {X} hX =>
    Integrable.of_bound (continuous_cis.comp_aestronglyMeasurable hX.1) 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hsi := S.stage_int φ N
  have hF : ∀ i : Ix, MeasurableSet[newRec 𝒢 G h O W] {ω | ω ∈ G ∧ kap N (O ω) (W ω) = i} := fun i =>
    hGH _ (hG.inter (S.kap_meas N (measurableSet_singleton i)))
  have l1 := ae_all_iff.2 fun i : Ix => condExp_local hle (hF i) hsi
    (S.Xc_int (tA φ i.1 + tA φ i.2)) fun ω hω => S.stage_eq φ hω.2
  have l2 := ae_all_iff.2 fun i : Ix => condExp_local hle (hF i) (hci hsi)
    (hci (S.Xc_int (tA φ i.1 + tA φ i.2))) fun ω hω => by rw [S.stage_eq φ hω.2]
  have l3 := ae_all_iff.2 fun i : Ix => S.pair_cond (tA φ i.1) (tA φ i.2)
  have hz : ∀ ω ∈ Gᶜ, S.stage φ N ω = 0 := fun ω hω => by
    unfold stage Xc; rw [ite_eq_right hω, ite_eq_right hω, add_zero]
  have l4 := condExp_local hle (hGH _ hG.compl) hsi (integrable_zero Ω ℝ P) hz
  have l5 := condExp_local hle (hGH _ hG.compl) (hci hsi) (integrable_const (1 : ℂ)) fun ω hω => by
    rw [hz ω hω]; simp [cis]
  filter_upwards [l1, l2, l3, l4, l5, S.incl] with ω a1 a2 a3 a4 a5 a6
  by_cases hω : ω ∈ G
  · set i := kap N (O ω) (W ω) with hi
    obtain ⟨hO, hW, hs⟩ := a6 hω
    obtain ⟨k1, k2⟩ := kap_in φ N (O ω) (W ω)
    obtain ⟨b1, b2⟩ := a3 i ⟨⟨hω, k1⟩, ⟨hω, k2⟩⟩
    rw [a1 i ⟨hω, rfl⟩, a2 i ⟨hω, rfl⟩, b1, b2]
    have e : S.vW (φ + err φ i) ω = gv (points (W ω ⊓ U)) (tA φ i.1) := by
      unfold vW
      rw [ite_eq_left hω, inf_eq_left.2 hW]
      refine gv_congr (W ω) fun z hz => ?_
      have h1 : tA φ i.2 z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        Set.disjoint_left.1 k2.2 h hz
      show φ z + (tA φ i.1 z + tA φ i.2 z - φ z) = tA φ i.1 z
      rw [h1]; ring
    rw [e, char_ev _ (vnn S.bdd inf_le_right _)]
  · rw [a4 hω, a5 hω, condExp_const hle]
    have e : S.vW (φ + err φ (kap N (O ω) (W ω))) ω = 0 := ite_eq_right hω
    rw [e, condExp_zero]
    simp [charGaussian]

/-- **All ambient tests**: the conditional character of the centred reading. -/
theorem char_lim (φ : Test U) :
    P[fun ω => cis (Xc G h g φ ω) | newRec 𝒢 G h O W] =ᵐ[P] fun ω =>
      charGaussian ((P[Xc G h g φ | newRec 𝒢 G h O W]) ω) (S.vW φ ω) := by
  refine Lib.N42_1CharLimit.condExp_char_limit (mΩ := mΩ) (P := P) (G := newRec 𝒢 G h O W)
    (X := Xc G h g φ) (Xn := S.stage φ) (V := S.vW φ)
    (Vn := fun N ω => S.vW (φ + err φ (kap N (O ω) (W ω))) ω)
    (S.Xc_int φ) (S.stage_int φ) (S.stage_lim φ) ?_ (S.stage_char φ)
  filter_upwards [S.incl] with ω h1
  by_cases hω : ω ∈ G
  · obtain ⟨hO, hW, hs⟩ := h1 hω
    simp only [vW, ite_eq_left hω, inf_eq_left.2 hW]
    have hWO : W ω ≤ O ω := by
      obtain ⟨R, hR, -⟩ := hs
      exact fun z hz => hR.symm.subset (Or.inl hz)
    have h2 := squeeze_zero (fun N => vnn S.bdd hW (err φ (kap N (O ω) (W ω))))
      (fun N => P201.gv_mono S.bdd hWO hO _) (err_tendsto S.bdd hO hs φ)
    refine (P201.gv_tendsto S.bdd hW φ h2).congr fun N => ?_
    rw [add_comm]; rfl
  · simp only [vW, ite_eq_right hω]; exact tendsto_const_nhds

/-- The scalar conditional law of the field itself, on the success event. -/
theorem scalar (hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P) (φ : Test U) :
    ∀ᵐ ω ∂P, ω ∈ G →
      (P[fun ω => h ω φ | newRec 𝒢 G h O W]) ω =
        (P[Xc G h g φ | newRec 𝒢 G h O W]) ω + g ω φ ∧
      (P[fun ω => cis (h ω φ) | newRec 𝒢 G h O W]) ω =
        charGaussian ((P[fun ω => h ω φ | newRec 𝒢 G h O W]) ω) (gv (points (W ω)) φ) := by
  have hle := S.newRec_le
  have hGH : 𝒢 ≤ newRec 𝒢 G h O W := le_newRec
  have hG := hGH _ S.full.success
  let c : Ω → ℝ := G.indicator fun ω => g ω φ
  have hcm : Measurable[newRec 𝒢 G h O W] c :=
    ((pairM S.full.gm φ).mono hGH le_rfl).indicator hG
  have hc : c = fun ω => G.indicator (fun ω => h ω φ) ω - Xc G h g φ ω := by
    funext ω
    by_cases hω : ω ∈ G
    · simp only [c, indicator_of_mem hω, Xc, ite_eq_left hω]; ring
    · simp only [c, indicator_of_notMem hω, Xc, ite_eq_right hω, sub_zero]
  have hci : Integrable c P := by
    rw [hc]; exact ((hint φ).indicator (hle _ hG)).sub (S.Xc_int φ)
  have hsum : ∀ ω ∈ G, h ω φ = Xc G h g φ ω + c ω := fun ω hω => by
    simp only [c, indicator_of_mem hω, Xc, ite_eq_left hω]; ring
  have hcX : Integrable (fun ω => cis (Xc G h g φ ω)) P := by
    simpa only [one_mul] using cis_int (P := P) (S.Xc_meas φ) 1
  have hch : Integrable (fun ω => cis (h ω φ)) P := by
    simpa only [one_mul] using cis_int (P := P) (pairM S.full.hm φ) 1
  have hcc : AEStronglyMeasurable[newRec 𝒢 G h O W] (fun ω => cis (c ω)) P :=
    (measurable_cis.comp hcm).stronglyMeasurable.aestronglyMeasurable
  have hpr : Integrable (fun ω => cis (c ω) * cis (Xc G h g φ ω)) P :=
    hcX.bdd_mul (hcc.mono hle) (ae_of_all _ fun ω => (norm_cis _).le)
  have l1 := condExp_local hle hG (hint φ) ((S.Xc_int φ).add hci) hsum
  have l2 := condExp_add (S.Xc_int φ) hci (newRec 𝒢 G h O W)
  have l3 := condExp_of_stronglyMeasurable hle hcm.stronglyMeasurable hci
  have l4 := condExp_local hle hG hch hpr fun ω hω => by
    rw [hsum ω hω, cis_add, mul_comm]
  have l5 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := newRec 𝒢 G h O W)
    (ContinuousLinearMap.mul ℝ ℂ) hcc hpr hcX
  filter_upwards [l1, l2, l4, l5, S.char_lim φ, S.incl] with ω a1 a2 a4 a5 a6 a7 hω
  obtain ⟨hO, hW, hs⟩ := a7 hω
  have hcω : c ω = g ω φ := indicator_of_mem hω _
  have b1 : (P[fun ω => h ω φ | newRec 𝒢 G h O W]) ω =
      (P[Xc G h g φ | newRec 𝒢 G h O W]) ω + g ω φ := by
    rw [a1 hω, a2, Pi.add_apply, l3, hcω]
  have a5' : (P[fun ω => cis (c ω) * cis (Xc G h g φ ω) | newRec 𝒢 G h O W]) ω =
      cis (c ω) * (P[fun ω => cis (Xc G h g φ ω) | newRec 𝒢 G h O W]) ω := a5
  refine ⟨b1, ?_⟩
  have e : S.vW φ ω = gv (points (W ω)) φ := by
    unfold vW; rw [ite_eq_left hω, inf_eq_left.2 hW]
  rw [a4 hω, a5', a6, b1, e, char_ev _ (vnn S.bdd hW φ), char_ev _ (vnn S.bdd hW φ), cis_add, hcω]
  ring

/-- For a test inside `W` the conditional mean is the old mean. -/
theorem mean_eq (hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P) (φ : Test U) :
    ∀ᵐ ω ∂P, ω ∈ G → tsupport φ ⊆ points (W ω) →
      (P[fun ω => h ω φ | newRec 𝒢 G h O W]) ω = g ω φ := by
  filter_upwards [S.scalar hint φ, S.pair_cond φ 0] with ω a1 a2 hω hs
  have h0 : tsupport ((0 : Test U) : ℂ → ℝ) = ∅ := tsupport_zero
  have h1 := (a2 ⟨⟨hω, hs⟩, hω, by rw [h0]; exact empty_subset _,
    by rw [h0]; exact empty_disjoint _⟩).1
  rw [add_zero] at h1
  rw [(a1 hω).1, h1]
  simp [Xc]

end Setup
end CriticalFK.P1134
