import CriticalFK.P286Wedge
import CriticalFK.P286Read

/-! P286, 21: chains without a last bead: a measurable property of the class, true for `chainBy` at almost every length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw chainLen rate chainBy chainUpTo Q3_chain)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

section Gen
variable {X : Type} {f : X → ℝ≥0∞} {r s : RawChain X}

/-- Every bead ends before the total size. -/
def OpenC (f : X → ℝ≥0∞) (C : Chain X) : Prop := Open f (S13V.sumOf f C) C

theorem openC_mk : OpenC f (Chain.mk r) ↔ Fine f r ∧ ∀ n, (r n).isSome → rawEnd f r n < rawTot f r := by
  constructor
  · rintro ⟨s, h, h1, h2⟩
    have hs : SameChain r s := Quotient.exact h
    refine ⟨fine_same hs.symm h1, fun n hn => ?_⟩
    obtain ⟨e, a, b⟩ := hs
    rw [rawEnd_same e a b ⟨n, hn⟩]
    exact h2 _ (e ⟨n, hn⟩).2
  · exact fun h => ⟨r, rfl, h.1, h.2⟩

theorem meas_openC [MeasurableSpace X] (hf : Measurable f) : MeasurableSet {C : Chain X | OpenC f C} := by
  show MeasurableSet (Chain.mk ⁻¹' {C : Chain X | OpenC f C})
  have : (Chain.mk ⁻¹' {C : Chain X | OpenC f C}) = {r : RawChain X | Fine f r} ∩ ⋂ n, {r | (r n).isSome}ᶜ ∪ {r | rawEnd f r n < rawTot f r} := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    exact openC_mk.trans (and_congr_right fun _ => forall_congr' fun n => imp_iff_not_or)
  rw [this]
  exact (meas_fine hf).inter (MeasurableSet.iInter fun n => (meas_isSome n).compl.union (measurableSet_lt (meas_end hf n) (meas_rawTot hf)))

/-- The part up to `u`, if there is no label `u` and the labels are dense. -/
theorem open_upTo (hF : Fine f r) (hl : Lbl r) {u : ℝ} (hu : ∀ i, (r i).isSome → lab r i ≠ u) : OpenC f (Chain.mk (Sk04.upTo u r)) := by
  rw [upTo_eq]
  have hF' := fine_pick hF fun n => lab r n ≤ u
  refine openC_mk.2 ⟨hF', fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := pick'_some.1 hn
  obtain ⟨m, hm, h3⟩ := hl.2.2 _ u (hl.2.1 n h1).le (lt_of_le_of_ne h2 (hu n h1))
  have hm' : (pick' (fun n => lab r n ≤ u) r m).isSome := pick'_some.2 ⟨hm, h3.2.le⟩
  have hlt : lab (pick' (fun n => lab r n ≤ u) r) n < lab (pick' (fun n => lab r n ≤ u) r) m := by
    rw [lab_pick (p := fun n => lab r n ≤ u) h2, lab_pick (p := fun n => lab r n ≤ u) h3.2.le]; exact h3.1
  exact ((pre_add _ hn hlt).trans_lt (ENNReal.lt_add_right (hF'.pre m hm').ne (hF'.size m hm').1.ne')).trans_le (end_le_tot _)

/-- Only countably many `u` are labels. -/
theorem ae_no_label (r : RawChain X) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ i, (r i).isSome → lab r i ≠ u := by
  refine ae_restrict_of_ae ?_
  have h : (Set.range fun i => lab r i).Countable := countable_range _
  have := measure_eq_zero_iff_ae_notMem.1 (h.measure_zero volume)
  exact this.mono fun u hu i _ e => hu ⟨i, e⟩
end Gen

variable {γ : ℝ}

theorem upTo_map {X Y : Type} (g : X → Y) (u : ℝ) (r : RawChain X) : Sk04.upTo u (r.map g) = (Sk04.upTo u r).map g := by
  funext n
  show ((r n).map fun p => (p.1, g p.2)).bind _ = ((r n).bind _).map _
  cases r n with
  | none => rfl
  | some p => by_cases h : p.1 ≤ u <;> simp [h]

theorem lbl_map {r : RawChain HField} (h : Lbl r) : Lbl (r.map (Bead.of γ)) := by
  refine ⟨fun i j hi hj hl => h.1 i j (S15A4.map_isSome.1 hi) (S15A4.map_isSome.1 hj) (by rwa [S15A4.lab_map, S15A4.lab_map] at hl), fun i hi => ?_,
    fun a b ha hab => ?_⟩
  · rw [S15A4.lab_map]; exact h.2.1 i (S15A4.map_isSome.1 hi)
  · obtain ⟨i, hi, hl⟩ := h.2.2 a b ha hab
    exact ⟨i, S15A4.map_isSome.2 hi, by rwa [S15A4.lab_map]⟩

/-- Measurability in the length. -/
theorem meas_by (s : Side) {F : RawChain HField → ℝ≥0∞} (hF : Measurable F) : Measurable fun t => ∫⁻ r, F r ∂chainBy γ (chainWeight γ) s t := by
  simp only [lint_by s _ hF]
  refine (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul _)).mul (Measurable.lintegral_prod_right'
    (f := fun q : ℝ × RawChain HField => P281.upLen γ s q.2 ^ (-bb γ) * F (S41.setChainLen γ s q.1 (S41.upTo 1 q.2))) ?_)
  exact (((P281.measurable_upLen γ s).comp measurable_snd).pow_const _).mul (hF.comp (meas_scaled γ s))

/-- For almost every length `t`, almost every chain of length `t` has no last bead. -/
theorem ae_open_by (Q : Q3_chain) (h : NearBelow γ) (s s' : Side) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    ∀ᵐ r ∂chainBy γ (chainWeight γ) s t, OpenC (fl (cu γ) γ s') (plainBeads γ r) := by
  have := bead_sigma h
  obtain ⟨-, -, -, h4, -⟩ := Q γ (below' h)
  have mO := meas_openC (meas_fl (cu γ) γ s')
  let F : Chain (Bead γ) → ℝ≥0∞ := {C | OpenC (fl (cu γ) γ s') C}ᶜ.indicator fun _ => 1
  have mF : Measurable F := measurable_const.indicator mO.compl
  have mFp : Measurable fun r => F (plainBeads γ r) := mF.comp (measurable_plainBeads γ)
  have hl : ∀ᵐ r ∂chainLaw γ (chainWeight γ), Lbl r := by
    rw [chain_one]; exact ae_lbl _ (beadLaw_top (drift_bead h).2.le)
  have hf : ∀ᵐ r ∂chainLaw γ (chainWeight γ), FineC (fl (cu γ) γ s') (plainBeads γ r) := by
    have := wedge_fine h s'
    rw [wedge_eq h] at this
    exact ae_of_ae_map (measurable_plainBeads γ).aemeasurable this
  have m2 : Measurable fun p : ℝ × RawChain HField => S41.upTo p.1 p.2 := P284.measurable_upTo
  have e1 : ∫⁻ r, F (plainBeads γ r) ∂chainUpTo γ (chainWeight γ) = 0 := by
    unfold chainUpTo
    have m3 : Measurable fun p : ℝ × RawChain HField => F (plainBeads γ (S41.upTo p.1 p.2)) := mFp.comp m2
    rw [lintegral_map mFp m2, lintegral_prod_symm _ m3.aemeasurable, lintegral_eq_zero_iff' m3.lintegral_prod_left'.aemeasurable]
    filter_upwards [hl, hf] with r h1 h2
    refine (lintegral_congr_ae ((ae_no_label r).mono fun u hu => ?_)).trans lintegral_zero
    have ho : OpenC (fl (cu γ) γ s') (Chain.mk ((S41.upTo u r).map (Bead.of γ))) := by
      rw [s41_up, ← upTo_map]
      exact open_upTo (fineC_mk.1 h2) (lbl_map h1) fun i hi => by rw [S15A4.lab_map]; exact hu i (S15A4.map_isSome.1 hi)
    exact indicator_of_notMem (s := {C | OpenC (fl (cu γ) γ s') C}ᶜ) (fun hc => hc ho) _
  rw [h4 s F mF, lintegral_eq_zero_iff (meas_by s mFp)] at e1
  refine e1.mono fun t ht => ?_
  have h5 := (lintegral_eq_zero_iff mFp).1 ht
  refine h5.mono fun r hr => ?_
  by_contra hc
  exact one_ne_zero ((indicator_of_mem (s := {C | OpenC (fl (cu γ) γ s') C}ᶜ) hc fun _ => (1 : ℝ≥0∞)).symm.trans hr)

end CriticalFK.P286
