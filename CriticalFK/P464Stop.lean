import CriticalFK.P464PastThree
import CriticalFK.P209SideId

/-! P464, part 8: **`Q13_stop` from `Q13_grid`** (and the transport of the field, for the measurability of the exploration). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

variable {c : ℝ} {x y : ℂ}

theorem cis_meas (φ : Test dWin) : Measurable fun h : Fld dWin => cis (h φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)

/-- The conditional character is a Borel function of the layer. -/
theorem meas_chr (φ : Test dWin) : Measurable (chr φ) := by
  have h := P209.measurable_cc dWin (⟨φ, φ.contDiff, φ.hasCompactSupport, by simp⟩ : PlaneTest)
  have e : chr φ = fun A : S10.Layer => charGaussian (∫ z, S10.layerMean dWin A z * φ z) (greenCov (points (P202.offL dWin A)) φ φ) := by
    funext A
    rw [P202.points_offL, points_disk]; rfl
  rw [e]; exact h

/-- The character at a random time. -/
def at' (c : ℝ) (x y : ℂ) (φ : Test dWin) (S : Fld dWin → ℝ≥0) (J : Fld dWin) : ℂ :=
  chr φ ((signedExploration c x y J).revealed (S J))

/-- The identity of the local set, for sets of the completed past. -/
def Loc (c : ℝ) (x y : ℂ) (S : Fld dWin → ℝ≥0) : Prop :=
  ∀ A, MeasurableSet[Nul (levelLaw c) (Pst c x y S)] A → ∀ φ : Test dWin,
    ∫ h in A, cis (h φ) ∂levelLaw c = ∫ h in A, at' c x y φ S h ∂levelLaw c

theorem loc_of {τ : SignedRecord → ℝ≥0} (h : LocalAt c x y τ) : Loc c x y fun J => τ (signedExploration c x y J) := by
  rintro A ⟨B, hB, e⟩ φ
  rw [pst_eq] at hB
  obtain ⟨B', hB', rfl⟩ := hB
  rw [setIntegral_congr_set e, setIntegral_congr_set e]
  exact h.2 B' hB' φ

section
variable (h1 : Q13_transport) (hg : GoodMarks x y)
include h1 hg

omit hg in
theorem level_meas (t : ℝ≥0) :
    Measurable fun J => (signedExploration c x y J).revealed t :=
  (measurable_pi_apply t).comp (measurable_snd.comp ((comap_measurable fun e : SignedRecord => (e.geometry, e.revealed)).comp (meas_F h1)))

/-- The character at a time without a loop is measurable, and it is the limit from the right. -/
theorem at_meas {S : Fld dWin → ℝ≥0} (hS : Measurable S)
    (h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S J)) (φ : Test dWin) :
    AEStronglyMeasurable (at' c x y φ S) (levelLaw c) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => at' c x y φ fun J => up n (S J)) (fun n => ?_) ?_
  · exact ((meas_chr φ).comp (meas_at (X := fun t J => (signedExploration c x y J).revealed t) (S := fun J => up n (S J))
      (level_meas h1) ((measurable_up n).comp hS) ((up_range n).mono (by rintro _ ⟨J, rfl⟩; exact ⟨_, rfl⟩)))).aestronglyMeasurable
  · filter_upwards [ae_reg h1 hg, h0] with J hR h0
    unfold at'
    simp only [rev_eq hg]
    exact (chr_right hR (c := c) h0 φ).comp (up_tendsto _)

omit h1 in
theorem at_norm {J : Fld dWin} (hR : Reg (geometricMarks x y) (signedExploration c x y J).geometry) (φ : Test dWin) (S : Fld dWin → ℝ≥0) :
    ‖at' c x y φ S J‖ ≤ 1 := by
  unfold at'
  rw [rev_eq hg]
  exact norm_chr_le φ (green_nn hR φ _)

theorem pst_const (r : ℝ≥0) : Pst c x y (fun _ => r) ≤ (inferInstance : MeasurableSpace (Fld dWin)) := by
  refine measurable_iff_comap_le.1 (measurable_const.prodMk (measurable_pi_iff.2 fun s => ?_))
  exact ((P106.measurable_full _).comp ((measurable_fst.comp (comap_measurable fun e : SignedRecord => (e.geometry, e.revealed))).comp
    (meas_F h1))).prodMk (level_meas h1 _)

/-- Sets of the past are measurable up to null sets. -/
theorem past_null {S : Fld dWin → ℝ≥0} (hSs : Stp c x y S)
    (h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S J))
    {A : Set (Fld dWin)} (hA : MeasurableSet[Pst c x y S] A) : NullMeasurableSet A (levelLaw c) := by
  have e : A = ⋃ n : ℕ, A ∩ {J | S J < n} := by
    rw [← inter_iUnion]
    refine (inter_eq_left.2 fun J _ => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (S J)
    exact mem_iUnion.2 ⟨n, hn⟩
  rw [e]
  refine NullMeasurableSet.iUnion fun n => ?_
  obtain ⟨B, hB, he⟩ := past_sub (S := fun _ => (n : ℝ≥0)) hSs h1 hg h0 hA
  exact (pst_const h1 hg n B hB).nullMeasurableSet.congr he.symm

/-- The first of the times `Z k` after `S`. -/
def fst' (S : Fld dWin → ℝ≥0) (Z : ℕ → Fld dWin → ℝ≥0) (J : Fld dWin) : ℝ≥0 :=
  if h : ∃ k, S J < Z k J then Z (Nat.find h) J else 0

omit h1 hg in
theorem fst_on {S : Fld dWin → ℝ≥0} {Z : ℕ → Fld dWin → ℝ≥0} {J : Fld dWin} {k : ℕ} (h : S J < Z k J) (h' : ∀ j < k, ¬ S J < Z j J) :
    fst' S Z J = Z k J := by
  have hx : ∃ k, S J < Z k J := ⟨k, h⟩
  rw [fst', dite_eq_left hx, (Nat.find_eq_iff hx).2 ⟨h, h'⟩]

omit h1 hg in
/-- The first grid time of the level `n` after `T` tends to `T`. -/
theorem fst_near {S : Fld dWin → ℝ≥0} {J : Fld dWin} {q : ℝ≥0 → Fld dWin → ℝ≥0} (hm : StrictMono fun s => q s J)
    (hc : ∀ s, ContinuousWithinAt (fun s => q s J) (Ici s) s) (hap : ∀ ε > 0, ∃ s, S J < q s J ∧ q s J < S J + ε) :
    Tendsto (fun n : ℕ => fst' S (fun k J => q ((k : ℝ≥0) / 2 ^ n) J) J) atTop (𝓝[≥] (S J)) := by
  have hle : ∀ (n k : ℕ), S J < q ((k : ℝ≥0) / 2 ^ n) J → S J < fst' S (fun k J => q ((k : ℝ≥0) / 2 ^ n) J) J ∧
      fst' S (fun k J => q ((k : ℝ≥0) / 2 ^ n) J) J ≤ q ((k : ℝ≥0) / 2 ^ n) J := fun n k hk => by
    have hx : ∃ k : ℕ, S J < q ((k : ℝ≥0) / 2 ^ n) J := ⟨k, hk⟩
    rw [fst', dite_eq_left hx]
    refine ⟨Nat.find_spec hx, hm.monotone ?_⟩
    have := Nat.find_min' hx hk
    gcongr
  have key : ∀ s, S J < q s J → ∀ n : ℕ, S J < q (((⌊s * 2 ^ n⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) J := fun s hs n =>
    hs.trans (hm (by have := lt_up n s; unfold up at this; push_cast; exact this))
  obtain ⟨s0, hs0, -⟩ := hap 1 one_pos
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hle n _ (key s0 hs0 n)).1.le⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hle n _ (key s0 hs0 n)).1, fun a ha => ?_⟩
  obtain ⟨s, h1, h2⟩ := hap (a - S J) (tsub_pos_of_lt ha)
  rw [add_tsub_cancel_of_le ha.le] at h2
  have h3 : ∀ᶠ n in atTop, q (up n s) J < a := (up_tendsto s).eventually ((hc s).eventually (gt_mem_nhds h2))
  filter_upwards [h3] with n hn
  refine (hle n _ (key s h1 n)).2.trans_lt ?_
  have e : ((⌊s * 2 ^ n⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n = up n s := by unfold up; push_cast; rfl
  rw [e]; exact hn

/-- **The identity at the first time of a sequence after `S`.** The `Z k` are local times, increasing in `k`. -/
theorem loc_step {S : Fld dWin → ℝ≥0} (hS : Measurable S) (hSs : Stp c x y S)
    (h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S J))
    {Z : ℕ → Fld dWin → ℝ≥0} (hZm : ∀ k, Measurable (Z k)) (hZs : ∀ k, Stp c x y (Z k)) (hZl : ∀ k, Loc c x y (Z k))
    (hZ0 : ∀ k, ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (Z k J))
    (hZi : ∀ j k, j < k → ∀ᵐ J ∂levelLaw c, Z j J < Z k J) (hZe : ∀ᵐ J ∂levelLaw c, ∃ k, S J < Z k J)
    {A : Set (Fld dWin)} (hA : MeasurableSet[Pst c x y S] A) (φ : Test dWin) :
    AEStronglyMeasurable (at' c x y φ (fst' S Z)) (levelLaw c) ∧
      ∫ h in A, cis (h φ) ∂levelLaw c = ∫ h in A, at' c x y φ (fst' S Z) h ∂levelLaw c := by
  have := level_prob (c := c)
  have hAn := past_null h1 hg hSs h0 hA
  let E : ℕ → Set (Fld dWin) := fun k => {J | S J < Z k J} \ ⋃ j ∈ Finset.range k, {J | S J < Z j J}
  have hE : ∀ k J, J ∈ E k ↔ S J < Z k J ∧ ∀ j < k, ¬ S J < Z j J := fun k J => by
    simp only [E, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, Finset.mem_range, not_exists]
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurableSet_lt hS (hZm k)).diff (Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt hS (hZm j))
  have hEd : ∀ j k, j ≠ k → Disjoint (E j) (E k) := fun j k hjk => disjoint_left.2 fun J h2 h3 => by
    rw [hE] at h2 h3
    rcases lt_or_gt_of_ne hjk with l | l
    · exact h3.2 j l h2.1
    · exact h2.2 k l h3.1
  have hEu : (⋃ k, E k) =ᵐ[levelLaw c] univ := by
    filter_upwards [hZe] with J hJ
    refine propext ⟨fun _ => trivial, fun _ => mem_iUnion.2 ⟨Nat.find hJ, (hE _ _).2 ⟨Nat.find_spec hJ, fun j hj => Nat.find_min hJ hj⟩⟩⟩
  have hon : ∀ k, ∀ J ∈ E k, at' c x y φ (fst' S Z) J = at' c x y φ (Z k) J := fun k J hJ => by
    unfold at'
    rw [fst_on ((hE k J).1 hJ).1 ((hE k J).1 hJ).2]
  have hm : AEStronglyMeasurable (at' c x y φ (fst' S Z)) (levelLaw c) := by
    rw [← Measure.restrict_univ (μ := levelLaw c), ← Measure.restrict_congr_set hEu, aestronglyMeasurable_iUnion_iff]
    exact fun k => ((at_meas h1 hg (hZm k) (hZ0 k) φ).restrict).congr
      ((ae_restrict_mem (hEm k)).mono fun J hJ => (hon k J hJ).symm)
  refine ⟨hm, ?_⟩
  have hi1 : Integrable (fun h : Fld dWin => cis (h φ)) (levelLaw c) :=
    Integrable.of_bound (cis_meas φ).aestronglyMeasurable 1 (ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
  have hi2 : Integrable (at' c x y φ (fst' S Z)) (levelLaw c) :=
    Integrable.of_bound hm 1 ((ae_reg h1 hg).mono fun J hJ => at_norm hg hJ φ _)
  have hAE : A =ᵐ[levelLaw c] ⋃ k, A ∩ E k := by
    rw [← inter_iUnion]
    filter_upwards [hEu] with J hJ
    have : J ∈ ⋃ k, E k := by have := hJ.symm.le; exact this trivial
    exact propext ⟨fun h => ⟨h, this⟩, fun h => h.1⟩
  have hnu : ∀ k, NullMeasurableSet (A ∩ E k) (levelLaw c) := fun k => hAn.inter (hEm k).nullMeasurableSet
  have hdi : Pairwise (Function.onFun (AEDisjoint (levelLaw c)) fun k => A ∩ E k) := fun j k hjk =>
    ((hEd j k hjk).mono inter_subset_right inter_subset_right).aedisjoint
  rw [setIntegral_congr_set hAE, setIntegral_congr_set hAE, integral_iUnion_ae hnu hdi hi1.integrableOn,
    integral_iUnion_ae hnu hdi hi2.integrableOn]
  refine tsum_congr fun k => ?_
  have hN : MeasurableSet[Nul (levelLaw c) (Pst c x y (Z k))] (A ∩ E k) := by
    let := Nul (levelLaw c) (Pst c x y (Z k))
    have k1 := past_sub (S := Z k) hSs h1 hg h0 hA
    have k2 : ∀ j ∈ Finset.range k, MeasurableSet {J | S J < Z j J} := fun j hj =>
      nul_mono (hZs j) h1 hg (hZ0 j) (hZi j k (Finset.mem_range.1 hj)) _ (stp_lt hSs)
    have e : A ∩ E k = (A ∩ {J | S J < Z k J}) \ ⋃ j ∈ Finset.range k, {J | S J < Z j J} := by
      ext J; exact and_assoc.symm
    rw [e]
    exact k1.diff (Finset.measurableSet_biUnion _ k2)
  rw [hZl k _ hN φ]
  refine integral_congr_ae ?_
  have : ∀ᵐ J ∂(levelLaw c).restrict (E k), at' c x y φ (Z k) J = at' c x y φ (fst' S Z) J :=
    (ae_restrict_mem (hEm k)).mono fun J hJ => (hon k J hJ).symm
  exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl) this

end

/-- **`Q13_stop`.** -/
theorem Q13_stop_of (h1 : CriticalFK.S44.Q13_transport) (h : CriticalFK.S44.Q13_grid) : CriticalFK.S44.Q13_stop := by
  intro c x y hg τ hτ hfree
  have := level_prob (c := c)
  obtain ⟨ς, hς, hae⟩ := h c x y hg
  have hF : Measurable (signedExploration c x y) := meas_F h1
  let S : Fld dWin → ℝ≥0 := fun J => τ (signedExploration c x y J)
  let Z : ℕ → ℕ → Fld dWin → ℝ≥0 := fun n k J => ς ((k : ℝ≥0) / 2 ^ n) (signedExploration c x y J)
  have hS : Measurable S := hτ.1.comp hF
  have h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S J) := hfree.mono fun J hJ => hJ.1
  -- the first grid time of the level `n` after `S`
  have hnear : ∀ᵐ J ∂levelLaw c, Tendsto (fun n => fst' S (Z n) J) atTop (𝓝[≥] (S J)) := by
    filter_upwards [hae, hfree] with J hJ hf
    obtain ⟨hmono, hcont, -, hap⟩ := hJ
    exact fst_near (S := S) (q := fun s J => ς s (signedExploration c x y J)) hmono hcont (hap _ hf)
  have hex : ∀ n, ∀ᵐ J ∂levelLaw c, ∃ k, S J < Z n k J := fun n => by
    filter_upwards [hae, hfree] with J hJ hf
    obtain ⟨s, hs, -⟩ := hJ.2.2.2 _ hf 1 one_pos
    exact ⟨⌊s * 2 ^ n⌋₊ + 1, hs.trans (hJ.1 (by have := lt_up n s; unfold up at this; push_cast; exact this))⟩
  have hstep := fun (A : Set (Fld dWin)) (hA : MeasurableSet[Pst c x y S] A) (φ : Test dWin) (n : ℕ) =>
    loc_step h1 hg hS (stp_of hτ) h0 (Z := Z n) (fun k => (hς _).1.1.comp hF) (fun k => stp_of (hς _).1)
      (fun k => loc_of (hς _).2) (fun k => hae.mono fun J hJ => hJ.2.2.1 _)
      (fun j k hjk => hae.mono fun J hJ => hJ.1 (by gcongr)) (hex n) hA φ
  refine ⟨?_, fun B hB φ => ?_⟩
  · filter_upwards [ae_reg h1 hg] with J hR
    dsimp only
    rw [rev_eq hg]
    exact ⟨valid_rev hR _, rev_trace, fun n _ => rule_rev hR _ n⟩
  · have hA : MeasurableSet[Pst c x y S] (signedExploration c x y ⁻¹' B) := by rw [pst_eq]; exact ⟨B, hB, rfl⟩
    have hlim : Tendsto (fun n => ∫ h in signedExploration c x y ⁻¹' B, at' c x y φ (fst' S (Z n)) h ∂levelLaw c) atTop
        (𝓝 (∫ h in signedExploration c x y ⁻¹' B, at' c x y φ S h ∂levelLaw c)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hstep _ hA φ n).1.restrict) (integrable_const _)
        (fun n => ae_restrict_of_ae ((ae_reg h1 hg).mono fun J hJ => at_norm hg hJ φ _)) (ae_restrict_of_ae ?_)
      filter_upwards [ae_reg h1 hg, h0, hnear] with J hR h0 hn
      unfold at'
      simp only [rev_eq hg]
      exact (chr_right hR (c := c) h0 φ).comp hn
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hstep _ hA φ n).2) hlim

end CriticalFK.P464
