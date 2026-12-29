import CriticalFK.P464Sigma

/-! P464, part 5: **the past of a stopping time without a loop, before a second stopping time, belongs to the past of the second one**
(`past_sub`), up to null sets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

variable {c : ℝ} {x y : ℂ}

/-! ## The sample -/

theorem rev_eq (hg : GoodMarks x y) (J : Fld dWin) (t : ℝ≥0) :
    (signedExploration c x y J).revealed t = revealedLayer c x y (signedExploration c x y J).geometry t := by
  simp only [signedExploration, signedExplorationFamily, hg, ite_true]; rfl

theorem marks (hg : GoodMarks x y) : P112.Marks (geometricMarks x y) := hg

/-- **Almost every sample is regular.** -/
theorem ae_reg (h1 : Q13_transport) (hg : GoodMarks x y) :
    ∀ᵐ J ∂levelLaw c, Reg (geometricMarks x y) (signedExploration c x y J).geometry := by
  by_cases H : ∃ G, IsCritMap G
  · have hc := h1.2.1 c x y hg
    have h := (crit_spec H).2.2
    rw [← hc.2] at h
    filter_upwards [ae_of_ae_map hc.1.aemeasurable h] with J hJ
    rw [geometry_eq c x y J hg]
    exact reg_tour (marks hg) hJ
  · refine ae_of_all _ fun J => ?_
    rw [geometry_eq c x y J hg, S44.crit, dite_eq_right H]
    exact reg_empty (marks hg)

theorem meas_F (h1 : Q13_transport) : Measurable (signedExploration c x y) := h1.1.comp (by fun_prop)

theorem level_prob : IsProbabilityMeasure (levelLaw c) := P202.isProbability_gff disk_adm c

/-! ## The two sigma-algebras -/

/-- The path and the layer, stopped at `r`. -/
def stp (c : ℝ) (x y : ℂ) (r : ℝ≥0) (J : Fld dWin) : ℝ≥0 → ℂ × S10.Layer := fun s =>
  ((signedExploration c x y J).geometry.full (min s r), (signedExploration c x y J).revealed (min s r))

/-- The past of the random time `S`. -/
@[reducible] def Pst (c : ℝ) (x y : ℂ) (S : Fld dWin → ℝ≥0) : MeasurableSpace (Fld dWin) :=
  MeasurableSpace.comap (fun J => (S J, stp c x y (S J) J)) inferInstance

theorem pst_eq (τ : SignedRecord → ℝ≥0) : Pst c x y (fun J => τ (signedExploration c x y J)) =
    MeasurableSpace.comap (signedExploration c x y) (signedStopPast τ) := by
  unfold signedStopPast
  rw [MeasurableSpace.comap_comp]; rfl

theorem fix_eq (t : ℝ≥0) : MeasurableSpace.comap (signedExploration c x y) (signedPast t) =
    MeasurableSpace.comap (stp c x y t) inferInstance := by
  unfold signedPast
  rw [MeasurableSpace.comap_comp]; rfl

variable {S S' : Fld dWin → ℝ≥0}

theorem pst_time : Measurable[Pst c x y S] S := (measurable_fst.comp (comap_measurable _))
theorem pst_stp : Measurable[Pst c x y S] fun J => stp c x y (S J) J := (measurable_snd.comp (comap_measurable _))

/-- A stopping time, read on the fields. -/
def Stp (c : ℝ) (x y : ℂ) (S : Fld dWin → ℝ≥0) : Prop :=
  ∀ t, ∃ A, MeasurableSet[MeasurableSpace.comap (stp c x y t) inferInstance] A ∧ {J | S J ≤ t} =ᵐ[levelLaw c] A

theorem stp_of {τ : SignedRecord → ℝ≥0} (h : AEStop c x y τ) : Stp c x y fun J => τ (signedExploration c x y J) := fun t => by
  obtain ⟨A, hA, he⟩ := h.2 t
  refine ⟨signedExploration c x y ⁻¹' A, ?_, ?_⟩
  · rw [← fix_eq]; exact ⟨A, hA, rfl⟩
  · filter_upwards [he] with J hJ using propext hJ

/-- What happened before the fixed time `t ≤ S` is in the past of `S`. -/
theorem fix_pst {t : ℝ≥0} {A : Set (Fld dWin)} (hA : MeasurableSet[MeasurableSpace.comap (stp c x y t) inferInstance] A) :
    MeasurableSet[Pst c x y S] (A ∩ {J | t ≤ S J}) := by
  obtain ⟨B, hB, rfl⟩ := hA
  let r : (ℝ≥0 → ℂ × S10.Layer) → ℝ≥0 → ℂ × S10.Layer := fun p s => p (min s t)
  have hr : Measurable r := measurable_pi_iff.2 fun s => measurable_pi_apply _
  have e : stp c x y t ⁻¹' B ∩ {J | t ≤ S J} = (fun J => stp c x y (S J) J) ⁻¹' (r ⁻¹' B) ∩ {J | t ≤ S J} := by
    ext J
    refine and_congr_left fun hJ => ?_
    have : r (stp c x y (S J) J) = stp c x y t J := by
      funext s
      have : min (min s t) (S J) = min s t := min_eq_left ((min_le_right _ _).trans hJ)
      simp only [r, stp, this]
    simp only [mem_preimage, this]
  rw [e]
  exact (pst_stp (hr hB)).inter (pst_time measurableSet_Ici)

theorem stp_le (hS' : Stp c x y S') (t : ℝ≥0) : MeasurableSet[Nul (levelLaw c) (Pst c x y S)] ({J | S' J ≤ t} ∩ {J | t ≤ S J}) := by
  obtain ⟨A, hA, he⟩ := hS' t
  exact ⟨_, fix_pst hA, he.inter (ae_eq_refl _)⟩

theorem nul_time {t : ℝ≥0} : MeasurableSet[Nul (levelLaw c) (Pst c x y S)] {J | t < S J} := le_nul _ (pst_time measurableSet_Ioi)

/-- `{S' < S}` with `{S' ≤ t}`. -/
theorem stp_lt_le (hS' : Stp c x y S') (t : ℝ≥0) :
    MeasurableSet[Nul (levelLaw c) (Pst c x y S)] ({J | S' J ≤ t} ∩ {J | S' J < S J}) := by
  have e : {J | S' J ≤ t} ∩ {J | S' J < S J} =
      ⋃ q : ℚ, ({J | S' J ≤ min t (q : ℝ).toNNReal} ∩ {J | min t (q : ℝ).toNNReal ≤ S J}) ∩ {J | (q : ℝ).toNNReal < S J} := by
    ext J
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 h2
      exact ⟨q, ⟨le_min h1 hq1.le, (min_le_right _ _).trans hq2.le⟩, hq2⟩
    · rintro ⟨q, ⟨h1, -⟩, h2⟩
      exact ⟨h1.trans (min_le_left _ _), (h1.trans (min_le_right _ _)).trans_lt h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => (stp_le hS' _).inter nul_time

theorem stp_lt (hS' : Stp c x y S') : MeasurableSet[Nul (levelLaw c) (Pst c x y S)] {J | S' J < S J} := by
  have e : {J | S' J < S J} = ⋃ n : ℕ, {J | S' J ≤ n} ∩ {J | S' J < S J} := by
    rw [← iUnion_inter]
    refine (inter_eq_right.2 fun J _ => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge (S' J)
    exact mem_iUnion.2 ⟨n, hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => stp_lt_le hS' _

/-- `S'` where it is smaller than `S`. -/
def cutT (S S' : Fld dWin → ℝ≥0) (J : Fld dWin) : ℝ≥0 := if S' J < S J then S' J else 0

theorem meas_cutT (hS' : Stp c x y S') : Measurable[Nul (levelLaw c) (Pst c x y S)] (cutT S S') := by
  let := Nul (levelLaw c) (Pst c x y S)
  refine measurable_of_Iic fun t => ?_
  have e : cutT S S' ⁻¹' Iic t = ({J | S' J ≤ t} ∩ {J | S' J < S J}) ∪ {J | S' J < S J}ᶜ := by
    ext J
    simp only [cutT, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [e]
  exact (stp_lt_le hS' t).union (stp_lt hS').compl

end CriticalFK.P464
