import CriticalFK.P1234Pair
import CriticalFK.P1134

/-! P1234: every ambient test is a limit of tests inside `W` plus tests off `W`; the
cut-offs depend on `W` only, hence are read from the exact record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open P201 (gv gv_congr meas_gv)
open P801
open P1134 (Setup Split inW Xc pairM vnn Ix kap kap_in tA err err_apply err_sq err_bound sel
  sel_measurable win exists_bmp chi chi_event chi_supp mem_sel comp_idx first_le meas_disjoint
  condExp_local agree_all)
open IGBlueprint.Lib.N32_3FinSp (char_ev)
open IGBlueprint.Lib.N25_1Fin (continuous_cis norm_cis cis_add)

variable {U : Window}

/-- Off the boundary of `W` the error of the cut-offs is eventually zero. -/
theorem err_event (W : Window) (φ : Test U) {z : ℂ} (hz : z ∈ closure (points W) → z ∈ points W) :
    ∀ᶠ N in atTop, err φ (kap N ⊤ W) z = 0 := by
  by_cases hW : z ∈ points W
  · obtain ⟨p, h1, h2⟩ := exists_bmp W.isOpen hW
    filter_upwards [chi_event (Q := fun p => points (win p) ⊆ points W) h1 h2] with N hN
    have h3 : chi (kap N ⊤ W).2 z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (chi_supp _ h)
      exact Set.disjoint_left.1 (mem_sel.1 hq).2.2 (subset_closure h4) hW
    rw [err_apply, h3, show chi (kap N ⊤ W).1 z = 1 from hN]; ring
  · have hR : z ∈ (closure (points W))ᶜ := fun h => hW (hz h)
    obtain ⟨p, h1, h2⟩ := exists_bmp isClosed_closure.isOpen_compl hR
    have hd : Disjoint (points (win p)) (points W) :=
      Set.disjoint_left.2 fun x hx hxW => h1 hx (subset_closure hxW)
    have h1' : points (win p) ⊆ points (⊤ : Window) ∧
        Disjoint (closure (points (win p))) (points W) :=
      ⟨fun x _ => trivial, hd.closure_left W.isOpen⟩
    filter_upwards [chi_event (Q := fun p => points (win p) ⊆ points (⊤ : Window) ∧
      Disjoint (closure (points (win p))) (points W)) h1' h2] with N hN
    have h3 : chi (kap N ⊤ W).1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (chi_supp _ h)
      exact hW ((mem_sel.1 hq).2 h4)
    rw [err_apply, h3, show chi (kap N ⊤ W).2 z = 1 from hN]; ring

theorem split_closure {O W : Window} (hs : Split O W) {z : ℂ} (hz : z ∈ points O)
    (hc : z ∈ closure (points W)) : z ∈ points W := by
  obtain ⟨R, hR, hd⟩ := hs
  refine (hR.subset hz).resolve_right fun h => ?_
  exact Set.disjoint_left.1 (hd.closure_left R.isOpen) hc h

theorem err_gv {O W : Window} (hU : Bornology.IsBounded (points U)) (hO : O ≤ U) (hs : Split O W)
    (φ : Test U) : Tendsto (fun N => gv (points O) (err φ (kap N ⊤ W))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := P201.gv_le_l2 hU
  have hlim : Tendsto (fun N => ∫ z in points O, err φ (kap N ⊤ W) z ^ 2) atTop
      (𝓝 (∫ z in points O, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun N => ((err φ _).continuous.pow 2).aestronglyMeasurable)
      (P201.sq_int φ.continuous φ.hasCompactSupport).integrableOn
      (fun N => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact err_sq φ _ z
    · filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [err_event W φ (split_closure hs hz)] with N hN
      rw [hN]; ring
  have h1 := hlim.const_mul C
  rw [integral_zero, mul_zero] at h1
  exact squeeze_zero (fun N => vnn hU hO _) (fun N => hP O hO _) h1

theorem err_abs (φ : Test U) (i : Ix) (z : ℂ) : |err φ i z| ≤ |φ z| := sq_le_sq.1 (err_sq φ i z)

theorem err_mean {O W : Window} (hs : Split O W) (φ : Test U) {m : ℂ → ℝ} {B : ℝ}
    (hm : Measurable m) (hB : ∀ z, |m z| ≤ B) (h0 : ∀ z ∈ points U, z ∉ O → m z = 0) :
    Tendsto (fun N => ∫ z, m z * err φ (kap N ⊤ W) z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N => ∫ z, m z * err φ (kap N ⊤ W) z) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => B * |φ z|)
      (fun N => (hm.mul (err φ _).continuous.measurable).aestronglyMeasurable)
      ((P201.test_int φ).abs.const_mul _) (fun N => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB z) (err_abs φ _ z) (abs_nonneg _) ((abs_nonneg _).trans (hB z))
    · by_cases hO : z ∈ points O
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [err_event W φ (split_closure hs hO)] with N hN
        rw [hN, mul_zero]
      · refine tendsto_const_nhds.congr fun N => ?_
        by_cases hU : z ∈ points U
        · rw [h0 z hU hO, zero_mul]
        · have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hU (φ.tsupport_subset h)
          rw [err_apply, h2, mul_zero, mul_zero]
  rwa [integral_zero] at h1

theorem kap_meas {X : Type} [MeasurableSpace X] {W : X → Window} (hW : Measurable W) (N : ℕ) :
    Measurable fun x => kap N ⊤ (W x) := by
  have h1 := sel_measurable N (Q := fun x p => points (win p) ⊆ points (W x))
    fun p => hW (P201.meas_sub (win p).isOpen)
  have h2 := sel_measurable N (Q := fun x p => points (win p) ⊆ points (⊤ : Window) ∧
      Disjoint (closure (points (win p))) (points (W x)))
    fun p => (MeasurableSet.const _).inter (hW (meas_disjoint isClosed_closure))
  exact h1.prodMk h2

variable {Ω : Type} {J 𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window} {H : Ω → ℝ}

namespace Exact
variable (S : Exact J 𝒢 P U G h g O W H)
include S

/-- The stage: the reading of the two-sided cut-off of the test. -/
def stage (_ : Exact J 𝒢 P U G h g O W H) (φ : Test U) (N : ℕ) (ω : Ω) : ℝ :=
  Y G h φ ω + Y G h (err φ (kap N ⊤ (W ω))) ω

theorem stage_eq (φ : Test U) {N : ℕ} {ω : Ω} {i : Ix} (hi : kap N ⊤ (W ω) = i) :
    S.stage φ N ω = Y G h (tA φ i.1 + tA φ i.2) ω := by
  unfold stage
  rw [hi, ← Y_add]
  congr 1
  unfold err; abel

variable [IsProbabilityMeasure P]

/-- The deterministic part of the error. -/
theorem mean_lim (φ : Test U) :
    (∀ N, Integrable (fun ω => if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0) P) ∧
    Tendsto (fun N => ∫ ω, ‖if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0‖ ∂P) atTop (𝓝 0) := by
  obtain ⟨m, B, hm, hB, hr, h0⟩ := S.rep
  have hle := S.set.full.le
  have hκ : ∀ N, Measurable fun ω => kap N ⊤ (W ω) := fun N => kap_meas (S.mW.mono S.le le_rfl) N
  have hM : ∀ N, Measurable fun ω => if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0 := fun N =>
    Measurable.ite (S.le _ S.mG) (comp_idx (f := fun i ω => g ω (err φ i))
      (fun i => pairM (S.set.full.gm.mono hle le_rfl) (err φ i)) (hκ N)) measurable_const
  let C : ℝ := ∫ z, B * |φ z|
  have hC : ∀ N ω, ‖if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0‖ ≤ C := fun N ω => by
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω 0)
    have hC0 : 0 ≤ C := integral_nonneg fun z => mul_nonneg hB0 (abs_nonneg _)
    split_ifs
    · rw [hr]
      refine norm_integral_le_of_norm_le ((P201.test_int φ).abs.const_mul _) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB ω z) (err_abs φ _ z) (abs_nonneg _) hB0
    · rw [norm_zero]; exact hC0
  refine ⟨fun N => Integrable.of_bound (hM N).aestronglyMeasurable C (ae_of_all _ (hC N)), ?_⟩
  have h1 : Tendsto (fun N => ∫ ω, ‖if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0‖ ∂P) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (hM N).norm.aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => by rw [norm_norm]; exact hC N ω) ?_
    filter_upwards [S.set.incl, h0] with ω h2 h3
    by_cases hω : ω ∈ G
    · simp only [ite_eq_left hω, hr]
      have := (err_mean (h2 hω).2.2 φ (hm ω) (hB ω) (h3 hω)).norm
      rwa [norm_zero] at this
    · simp only [ite_eq_right hω, norm_zero]; exact tendsto_const_nhds
  rwa [integral_zero] at h1

theorem err_L2 (φ : Test U) (N : ℕ) :
    MemLp (fun ω => Xc G h g (err φ (kap N ⊤ (W ω))) ω) 2 P ∧
      ∫ ω, Xc G h g (err φ (kap N ⊤ (W ω))) ω ^ 2 ∂P ≤
        ∫ ω, (if ω ∈ G then gv (points (O ω ⊓ U)) (err φ (kap N ⊤ (W ω))) else 0) ∂P := by
  obtain ⟨K, hK⟩ := err_bound S.set.bdd φ
  exact S.set.Xc_second (@kap_meas Ω 𝒢 W S.set.mW N) (err φ) fun ω i => hK _ i inf_le_right

theorem var_lim (φ : Test U) :
    Tendsto (fun N => ∫ ω, ‖Xc G h g (err φ (kap N ⊤ (W ω))) ω‖ ∂P) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := err_bound S.set.bdd φ
  let V : ℕ → Ω → ℝ := fun N ω =>
    if ω ∈ G then gv (points (O ω ⊓ U)) (err φ (kap N ⊤ (W ω))) else 0
  have hle := S.set.full.le
  have hVm : ∀ N, Measurable (V N) := fun N =>
    Measurable.ite (S.le _ S.mG) (comp_idx (f := fun i ω => gv (points (O ω ⊓ U)) (err φ i))
      (fun i => (S.set.varO (err φ i)).mono hle le_rfl) (kap_meas (S.mW.mono S.le le_rfl) N))
      measurable_const
  have hlim : Tendsto (fun N => ∫ ω, V N ω ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |K|)
      (fun N => (hVm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) ?_
    · show ‖ite _ _ _‖ ≤ _
      split_ifs
      · rw [Real.norm_of_nonneg (vnn S.set.bdd inf_le_right _)]
        exact (hK _ _ inf_le_right).trans (le_abs_self K)
      · rw [norm_zero]; exact abs_nonneg K
    · filter_upwards [S.set.incl] with ω h1
      by_cases hG : ω ∈ G
      · obtain ⟨hO, -, hs⟩ := h1 hG
        simp only [V, ite_eq_left hG, inf_eq_left.2 hO]
        exact err_gv S.set.bdd hO hs φ
      · simp only [V, ite_eq_right hG]; exact tendsto_const_nhds
  rw [integral_zero] at hlim
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h2
  exact squeeze_zero (fun N => integral_nonneg fun _ => norm_nonneg _)
    (fun N => (first_le (S.err_L2 φ N).1).trans (Real.sqrt_le_sqrt (S.err_L2 φ N).2)) h2

omit [IsProbabilityMeasure P] in
theorem err_split (φ : Test U) (N : ℕ) (ω : Ω) : S.stage φ N ω - Y G h φ ω =
    Xc G h g (err φ (kap N ⊤ (W ω))) ω + if ω ∈ G then g ω (err φ (kap N ⊤ (W ω))) else 0 := by
  unfold stage Y Xc; split_ifs <;> ring

theorem stage_int (φ : Test U) (N : ℕ) : Integrable (S.stage φ N) P := by
  refine ((S.Y_int φ).add (((S.err_L2 φ N).1.integrable one_le_two).add
    ((S.mean_lim φ).1 N))).congr (ae_of_all _ fun ω => ?_)
  show Y G h φ ω + (_ + _) = _
  rw [← S.err_split φ N ω]; ring

theorem stage_lim (φ : Test U) :
    Tendsto (fun N => ∫ ω, ‖S.stage φ N ω - Y G h φ ω‖ ∂P) atTop (𝓝 0) := by
  have h1 := (S.var_lim φ).add (S.mean_lim φ).2
  rw [add_zero] at h1
  refine squeeze_zero (fun N => integral_nonneg fun _ => norm_nonneg _) (fun N => ?_) h1
  have i1 := ((S.err_L2 φ N).1.integrable one_le_two).norm
  have i2 := ((S.mean_lim φ).1 N).norm
  rw [← integral_add i1 i2]
  refine integral_mono ((S.stage_int φ N).sub (S.Y_int φ)).norm (i1.add i2) fun ω => ?_
  show ‖S.stage φ N ω - Y G h φ ω‖ ≤ _
  rw [S.err_split]; exact norm_add_le _ _

theorem stage_char (φ : Test U) (N : ℕ) :
    P[fun ω => cis (S.stage φ N ω) | J] =ᵐ[P] fun ω =>
      charGaussian ((P[S.stage φ N | J]) ω) (S.set.vW (φ + err φ (kap N ⊤ (W ω))) ω) := by
  have hle := S.le
  have hG := S.mG
  have hci : ∀ {X : Ω → ℝ}, Integrable X P → Integrable (fun ω => cis (X ω)) P := fun {X} hX =>
    Integrable.of_bound (continuous_cis.comp_aestronglyMeasurable hX.1) 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hsi := S.stage_int φ N
  have hF : ∀ i : Ix, MeasurableSet[J] {ω | ω ∈ G ∧ kap N ⊤ (W ω) = i} := fun i =>
    hG.inter (@kap_meas Ω J W S.mW N _ (measurableSet_singleton i))
  have l1 := ae_all_iff.2 fun i : Ix => condExp_local hle (hF i) hsi
    (S.Y_int (tA φ i.1 + tA φ i.2)) fun ω hω => S.stage_eq φ hω.2
  have l2 := ae_all_iff.2 fun i : Ix => condExp_local hle (hF i) (hci hsi)
    (hci (S.Y_int (tA φ i.1 + tA φ i.2))) fun ω hω => by rw [S.stage_eq φ hω.2]
  have l3 := ae_all_iff.2 fun i : Ix => S.pair_cond (tA φ i.1) (tA φ i.2)
  have hz : ∀ ω ∈ Gᶜ, S.stage φ N ω = 0 := fun ω hω => by
    unfold stage Y; rw [ite_eq_right hω, ite_eq_right hω, add_zero]
  have l4 := condExp_local hle hG.compl hsi (integrable_zero Ω ℝ P) hz
  have l5 := condExp_local hle hG.compl (hci hsi) (integrable_const (1 : ℂ)) fun ω hω => by
    rw [hz ω hω]; simp [cis]
  filter_upwards [l1, l2, l3, l4, l5, S.set.incl] with ω a1 a2 a3 a4 a5 a6
  by_cases hω : ω ∈ G
  · set i := kap N ⊤ (W ω) with hi
    obtain ⟨hO, hW, hs⟩ := a6 hω
    obtain ⟨k1, k2⟩ := kap_in φ N ⊤ (W ω)
    obtain ⟨b1, b2⟩ := a3 i ⟨⟨hω, k1⟩, ⟨hω, k2.2⟩⟩
    rw [a1 i ⟨hω, rfl⟩, a2 i ⟨hω, rfl⟩, b1, b2]
    have e : S.set.vW (φ + err φ i) ω = gv (points (W ω ⊓ U)) (tA φ i.1) := by
      unfold Setup.vW
      rw [ite_eq_left hω, inf_eq_left.2 hW]
      refine gv_congr (W ω) fun z hz => ?_
      have h1 : tA φ i.2 z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        Set.disjoint_left.1 k2.2 h hz
      show φ z + (tA φ i.1 z + tA φ i.2 z - φ z) = tA φ i.1 z
      rw [h1]; ring
    rw [e, char_ev _ (vnn S.set.bdd inf_le_right _)]
  · rw [a4 hω, a5 hω, condExp_const hle]
    have e : S.set.vW (φ + err φ (kap N ⊤ (W ω))) ω = 0 := ite_eq_right hω
    rw [e, condExp_zero]
    simp [charGaussian]

/-- **All ambient tests**: the conditional character given the exact record. -/
theorem char_lim (φ : Test U) :
    P[fun ω => cis (Y G h φ ω) | J] =ᵐ[P] fun ω =>
      charGaussian ((P[Y G h φ | J]) ω) (S.set.vW φ ω) := by
  refine Lib.N42_1CharLimit.condExp_char_limit (mΩ := mΩ) (P := P) (G := J)
    (X := Y G h φ) (Xn := S.stage φ) (V := S.set.vW φ)
    (Vn := fun N ω => S.set.vW (φ + err φ (kap N ⊤ (W ω))) ω)
    (S.Y_int φ) (S.stage_int φ) (S.stage_lim φ) ?_ (S.stage_char φ)
  filter_upwards [S.set.incl] with ω h1
  by_cases hω : ω ∈ G
  · obtain ⟨hO, hW, hs⟩ := h1 hω
    simp only [Setup.vW, ite_eq_left hω, inf_eq_left.2 hW]
    have hWO : W ω ≤ O ω := by
      obtain ⟨R, hR, -⟩ := hs
      exact fun z hz => hR.symm.subset (Or.inl hz)
    have h2 := squeeze_zero (fun N => vnn S.set.bdd hW (err φ (kap N ⊤ (W ω))))
      (fun N => P201.gv_mono S.set.bdd hWO hO _) (err_gv S.set.bdd hO hs φ)
    refine (P201.gv_tendsto S.set.bdd hW φ h2).congr fun N => ?_
    rw [add_comm]; rfl
  · simp only [Setup.vW, ite_eq_right hω]; exact tendsto_const_nhds

/-- **The full record given the exact record.** -/
theorem full : ∃ k : Ω → Fld U, FullRecordOn J P U G h k W ∧
    ∀ᵐ ω ∂P, ω ∈ G → ∀ φ : Test U, tsupport φ ⊆ points (W ω) → k ω φ = H ω * ∫ z, φ z := by
  have hle := S.le
  have hG := S.mG
  have hYG : ∀ φ : Test U, ∀ ω ∈ G, h ω φ = Y G h φ ω := fun φ ω hω => (ite_eq_left hω).symm
  have hsub : ∀ᵐ ω ∂P, ω ∈ G → W ω ≤ U := S.set.incl.mono fun ω h1 h2 => (h1 h2).2.1
  have m1 := fun φ : Test U => condExp_local hle hG (S.int φ) (S.Y_int φ) (hYG φ)
  have hc : P1072.ScalarCharacters J P U G h W := fun φ => by
    refine (ae_restrict_iff' (hle _ hG)).2 ?_
    have hch : Integrable (fun ω => cis (h ω φ)) P := by
      simpa only [one_mul] using P1134.cis_int (P := P) (pairM S.set.full.hm φ) 1
    filter_upwards [m1 φ, condExp_local hle hG hch (S.Y_cis φ) fun ω hω => by rw [hYG φ ω hω],
      S.char_lim φ, hsub] with ω a1 a2 a3 a4 hω
    rw [a2 hω, a3, a1 hω]
    unfold Setup.vW
    rw [ite_eq_left hω, inf_eq_left.2 (a4 hω)]
    rfl
  have hv := P1072.meanVersion_of_scalar S.set.bdd hle S.set.full.hm
    ((ae_restrict_iff' (hle _ hG)).2 hsub) hc
  obtain ⟨k, hk, hkm⟩ := hv
  refine ⟨k, ⟨hle, S.set.full.hm, hk, S.mW, hG, hsub, ?_⟩, ?_⟩
  · intro E hE hEG φ
    have hi : Integrable (fun ω => cis (h ω φ)) P := by
      simpa only [one_mul] using P1134.cis_int (P := P) (pairM S.set.full.hm φ) 1
    rw [← setIntegral_condExp hle hi hE]
    refine integral_congr_ae ?_
    have hl : P.restrict E ≤ P.restrict G := Measure.restrict_mono hEG le_rfl
    filter_upwards [ae_mono hl (hc φ), ae_mono hl (hkm φ)] with ω h1 h2
    rw [h1, h2]
  · have hag : ∀ᵐ ω ∂P, ω ∈ G → ∀ φ : Test U, tsupport φ ⊆ points (W ω) → k ω φ = g ω φ := by
      refine agree_all fun φ => ?_
      have h0 : tsupport ((0 : Test U) : ℂ → ℝ) = ∅ := tsupport_zero
      filter_upwards [(ae_restrict_iff' (hle _ hG)).1 (hkm φ), m1 φ, S.pair_cond φ 0, S.mean]
        with ω a1 a2 a3 a4 hω hs
      have a5 := (a3 ⟨⟨hω, hs⟩, hω, by rw [h0]; exact empty_disjoint _⟩).1
      rw [add_zero, map_zero, add_zero] at a5
      exact (a1 hω).trans ((a2 hω).trans (a5.trans (a4 hω φ hs).symm))
    filter_upwards [hag, S.mean] with ω h1 h2 hω φ hφ
    rw [h1 hω φ hφ, h2 hω φ hφ]

end Exact
end CriticalFK.P1234
