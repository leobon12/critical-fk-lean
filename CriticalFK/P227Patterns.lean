import CriticalFK.P223Geometry
import CriticalFK.P223Shrink
import CriticalFK.P231Slots

/-! P227: P6.11 for the callers of the comparison experiment, in each smaller window. The proof of P223 for the
measurable choice is repeated up to the finite list; then the finite list is a measurable event of the array. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P223

theorem finite_readings (h1 : S11.P6_11) (ha : S10.U6_1a) (hh : S10.U6_1h)
    {d : DepthReader} (hd : IsGraphDepth d) {K : Set ℂ} {U : Window} {p q : Sph} (hB : Buffered K U p q) {L : LiftFamily}
    (hL : ∀ n, Measurable (L n)) (hLgood : ∀ᵐ J ∂auxiliaryLaw, LiftGood L J) :
    ∃ e : ℕ → {v : ObsIx // v.Valid K U}, ∃ ei : ℕ → CallerIx, Function.Surjective ei ∧
      (∀ v r i, Measurable fun J => observed d L U p q (e v).1 r (ei i) J) ∧
      ∀ κ : Kernel (LocalAuxiliaryField U) ExtensionArray, ConditionalMarginals U κ →
        ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, ∃ v, (range (readAll (fun v r i J => observed d L U p q (e v).1 r (ei i) J) v 0 J)).Finite := by
  have hs : CallerFamilyMeasurable := ha.1.2
  let _ : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  let _ : Nonempty AuxiliaryField := ⟨addPhase 0 0⟩
  let _ : StandardBorelSpace CellPattern := pattern_standardBorel
  let _ : Countable ObsIx := obsIx_countable
  let _ : Nonempty {v : ObsIx // v.Valid K U} :=
    let ⟨v, hv⟩ := exists_valid hB.1 hB.2.1; ⟨⟨v, hv⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {v : ObsIx // v.Valid K U}
  let _ : Countable Side := side_countable
  obtain ⟨ei, hei⟩ := exists_surjective_nat CallerIx
  have hk : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let _ : IsMarkovKernel (exteriorKernel U) := hk.1
  let _ : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  let G : Set AuxiliaryField := {J | ∃ r, RingSeparates J r p q}
  have hG : MeasurableSet G := by
    have : G = ⋃ r, {J | RingSeparates J r p q} := by ext J; simp [G]
    rw [this]; exact MeasurableSet.iUnion fun r => measurable_ringSeparates hh r p q
  let f : ℕ → ℕ → ℕ → AuxiliaryField → CellPattern := fun v r i =>
    observed d L U p q (e v).1 r (ei i)
  have hfm (v r i) : Measurable (f v r i) := measurable_observed hs hh hL hd _ _ _
  obtain ⟨κ₀, hκ₀, hac⟩ := exists_coinKernel (exteriorKernel U) hG
  have hm₀ : ConditionalMarginals U κ₀ := fun s => Eventually.of_forall fun x => hκ₀ x s
  obtain ⟨v, hv, l, hl, hvl⟩ := select_index_and_list hfm (auxiliaryLaw.map (localField U))
    (condKernel (exteriorKernel U) hG) {x | exteriorKernel U x G ≠ 0}
    (fun r J => RingSeparates J r p q) noPattern
    (fun v r i J hr => ite_eq_right fun h => hr h.1)
    (Eventually.of_forall fun x (hx : exteriorKernel U x G ≠ 0) => by
      rw [condKernel_apply, ite_eq_right hx]
      exact Measure.ae_smul_measure (ae_restrict_mem hG) _)
    (by
      filter_upwards [h1 d hd K U p q hB κ₀ hm₀,
        P220.ae_conditional_copies U κ₀ hm₀ _ hLgood] with x hx1 hx2 hx
      refine (hac x hx).ae_le ?_
      filter_upwards [hx1, hx2] with J hJ1 hJ2 roots hr
      obtain ⟨w, hw, hfin⟩ := finite_observed (d := d) (L := L) (p := p) (q := q)
        hB.1 hJ2 (hJ1 roots hr).1
      obtain ⟨n, hn⟩ := he ⟨w, hw⟩
      refine ⟨n, hfin.subset (iUnion_mono fun s => ?_)⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨ei i, by simp only [f, hn]⟩)
  refine ⟨e, ei, hei, hfm, fun κ hκ => ?_⟩
  filter_upwards [hvl, ae_all_iff.2 hκ] with x hx hmarg
  have h2 : ∀ᵐ a ∂exteriorKernel U x, a ∈ G → ∀ r i, f (v x) r i a ∈ l x := by
    rw [← ae_restrict_iff' hG, ← smul_condKernel _ hG]
    by_cases h0 : exteriorKernel U x G = 0
    · rw [h0, zero_smul]; exact ae_zero.symm ▸ mem_bot
    · exact Measure.ae_smul_measure (hx h0) _
  have h3 : ∀ᵐ J ∂κ x, ∀ s, J s ∈ G → ∀ r i, f (v x) r i (J s) ∈ l x := by
    refine ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (f := fun J : ExtensionArray => J s)
      (p := fun a => a ∈ G → ∀ r i, f (v x) r i a ∈ l x) (measurable_pi_apply s).aemeasurable ?_
    rw [hmarg s]; exact h2
  filter_upwards [h3] with J hJ
  refine ⟨v x, ((l x).finite_toSet.insert noPattern).subset ?_⟩
  rw [range_readAll]
  refine iUnion₂_subset fun s r => ?_
  rintro _ ⟨i, rfl⟩
  simp only [zero_add]
  by_cases h : J s ∈ G
  · exact Or.inr (hJ s h r i)
  · exact Or.inl (ite_eq_right fun hh => h ⟨r, hh.1⟩)

/-- **P6.11 for the experiment**, in each window U of the common window U₀. -/
theorem patterns_ae (h1 : S11.P6_11) (ha : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hf : S10.U6_1f_measurability)
    {d : DepthReader} (hd : IsGraphDepth d) {K₀ : Set ℂ} {U₀ : Window} {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K₀ U₀ p q P) {K : Set ℂ} {U : Window} (hU : U ≤ U₀) (hB : Buffered K U p q) :
    ∀ᵐ b ∂P, FiniteCallerPatterns d b.scalar b.roots K U := by
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  let _ : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  let _ : StandardBorelSpace CellPattern := pattern_standardBorel
  obtain ⟨e, ei, hei, hm, H⟩ := finite_readings h1 ha hh hd hB hL hLg
  set f : ℕ → ℕ → ℕ → AuxiliaryField → CellPattern := fun v r i J => observed d L U p q (e v).1 r (ei i) J with hf'
  obtain ⟨κ, hκ, hPκ⟩ := hP.2.2.1
  obtain ⟨κ', hκ', e1⟩ := exists_shrink hU hκ
  have mA : MeasurableSet {J : ExtensionArray | ∃ v, (range (readAll f v 0 J)).Finite} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun v => (measurable_readAll hm v 0) measurableSet_finite_range
  have a1 : ∀ᵐ J ∂copiesLaw U κ', ∃ v, (range (readAll f v 0 J)).Finite := ae_copies mA (H κ' hκ')
  have a2 : ∀ᵐ b ∂P, ∃ v, (range (readAll f v 0 b.scalar)).Finite :=
    ae_of_ae_map P231.measurable_scalar.aemeasurable (by
      rw [hPκ]; change ∀ᵐ J ∂copiesLaw U₀ κ, _; rw [← e1]; exact a1)
  filter_upwards [a2, hP.2.2.2.1, P231.ae_scalar hP hLg] with b hb1 hb2 hb3
  obtain ⟨v, hv⟩ := hb1
  obtain ⟨o, ho, hall⟩ := mem_of_observed (d := d) hb3 hb2.1 (e v).2 (l := hv.toFinset.toList) fun s r i => by
    obtain ⟨m, rfl⟩ := hei i
    rw [Finset.mem_toList, Set.Finite.mem_toFinset, range_readAll]
    exact mem_iUnion₂.2 ⟨s, r, m, by simp only [zero_add, f]⟩
  exact ⟨rwin (e v).1.win, (e v).2.1, (e v).2.2.1, o, ho, _, hall⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.patterns_ae
