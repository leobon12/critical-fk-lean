import CriticalFK.P1830Plan
import CriticalFK.ST4Witnesses

/-! P1841, part 1: thinning a loop collection by coins is Borel, jointly in collection and coins. The occurrences with number < N
form a finite collection which is Borel, and these converge to the thinned collection. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1841
open ST3 P1830

/-- A collection whose multiplicities count a family of loops is this family. -/
theorem occurrence_family {ι : Type} (Γ : LoopCollection) (f : ι → NonconstantLoop) (hf : ∀ a, Finite {i // f i = a})
    (h : ∀ a, Γ.multiplicity a = Nat.card {i // f i = a}) :
    ∃ e : Occurrence Γ ≃ ι, ∀ i, occurrenceLoop i = (f (e i)).val := by
  let A : Occurrence Γ ≃ Σ a, Fin (Γ.multiplicity a) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B : ∀ a, Fin (Γ.multiplicity a) ≃ {i // f i = a} := fun a =>
    (finCongr (h a)).trans (have := hf a; (Finite.equivFin {i // f i = a}).symm)
  refine ⟨A.trans ((Equiv.sigmaCongrRight B).trans (Equiv.sigmaFiberEquiv f)), fun i => ?_⟩
  exact congrArg Subtype.val (B i.1.1 ⟨i.1.2, i.2⟩).2.symm

/-- Two families of which the first is a part of the second, up to small loops. -/
theorem family_matching {ι κ : Type} {Γ Δ : LoopCollection} (e : Occurrence Γ ≃ ι) (e' : Occurrence Δ ≃ κ) (j : ι → κ)
    (hj : Function.Injective j) (h1 : ∀ i, occurrenceLoop (e.symm i) = occurrenceLoop (e'.symm (j i))) {ε : ℝ}
    (hε : 0 ≤ ε) (h2 : ∀ k, k ∉ range j → (occurrenceLoop (e'.symm k)).diameter ≤ ε) : EpsilonMatching ε Γ Δ := by
  let g : Occurrence Γ → Occurrence Δ := fun i => e'.symm (j (e i))
  have hg : Function.Injective g := e'.symm.injective.comp (hj.comp e.injective)
  refine ⟨⟨univ, range g, (Equiv.Set.univ _).trans (Equiv.ofInjective g hg)⟩, ?_, fun i hi => (hi (mem_univ i)).elim, fun k hk => ?_⟩
  · intro i
    change dLoop (occurrenceLoop i.val) (occurrenceLoop (g i.val)) ≤ ε
    have := h1 (e i.val)
    rw [Equiv.symm_apply_apply] at this
    rw [this, dLoop_properties.1]
    exact hε
  · have := h2 (e' k) fun ⟨i, hi⟩ => hk ⟨e.symm i, by simp only [g, Equiv.apply_symm_apply, hi, Equiv.symm_apply_apply]⟩
    rwa [Equiv.symm_apply_apply] at this

/-- The loop number n as a nonconstant loop. -/
def slotLoop (Γ : LoopCollection) (n : ℕ) : NonconstantLoop :=
  (S07.loopEnumerator Γ n).elim ST4.Tests.nonconstant_loops_nonempty.some (·.1)

theorem slotLoop_measurable (n : ℕ) : Measurable fun Γ => slotLoop Γ n :=
  (P493.measurable_option_elim _ measurable_fst).comp (P493.measurable_enum n)

/-- The slot n is taken and its coin shows s. -/
def slotBit (Γ : LoopCollection) (σ : ℕ → Bool) (s : Bool) (n : ℕ) : Bool :=
  decide (S07.loopEnumerator Γ n ≠ none ∧ σ n = s)

theorem slotBit_measurable (s : Bool) (n : ℕ) : Measurable fun p : LoopCollection × (ℕ → Bool) => slotBit p.1 p.2 s n := by
  have h1 : MeasurableSet {p : LoopCollection × (ℕ → Bool) | S07.loopEnumerator p.1 n ≠ none} :=
    measurable_fst (P493.measurableSet_enum_present n)
  have h2 : MeasurableSet {p : LoopCollection × (ℕ → Bool) | p.2 n = s} :=
    measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_snd) measurable_const
  refine measurable_to_bool ?_
  convert h1.inter h2 using 1
  ext p
  simp [slotBit]

/-- The thinned collection of the first N slots, for given bits and loops. -/
def bitCollection (N : ℕ) (b : Fin N → Bool) (f : Fin N → NonconstantLoop) : LoopCollection :=
  finiteCollection ((Finset.univ : Finset {i // b i = true}).val.map fun i => f i.1)

theorem bitCollection_measurable (N : ℕ) :
    Measurable fun p : (Fin N → NonconstantLoop) × (Fin N → Bool) => bitCollection N p.2 p.1 := by
  have := P12.loop_secondCountable
  refine measurable_from_prod_countable_left fun b => ?_
  exact (P266.collection_continuous (fun (i : {i // b i = true}) (f : Fin N → NonconstantLoop) => f i.1)
    fun i => continuous_apply i.1).measurable

def cut (s : Bool) (N : ℕ) (p : LoopCollection × (ℕ → Bool)) : LoopCollection :=
  bitCollection N (fun i => slotBit p.1 p.2 s i) fun i => slotLoop p.1 i

theorem cut_measurable (s : Bool) (N : ℕ) : Measurable (cut s N) := by
  have h1 : Measurable fun p : LoopCollection × (ℕ → Bool) => fun i : Fin N => slotLoop p.1 i :=
    measurable_pi_iff.2 fun i => (slotLoop_measurable i).comp measurable_fst
  have h2 : Measurable fun p : LoopCollection × (ℕ → Bool) => fun i : Fin N => slotBit p.1 p.2 s i :=
    measurable_pi_iff.2 fun i => slotBit_measurable s i
  exact (bitCollection_measurable N).comp (h1.prodMk h2)

theorem thin_family (Γ : LoopCollection) (σ : ℕ → Bool) (s : Bool) :
    ∃ e : Occurrence (thin Γ σ s) ≃ {i : Occurrence Γ // σ (P493.occurrenceIndex i) = s}, ∀ i, occurrenceLoop i = occurrenceLoop (e i).1 := by
  refine occurrence_family (thin Γ σ s) (fun i : {i : Occurrence Γ // σ (P493.occurrenceIndex i) = s} => i.1.val.1) (fun a => ?_) fun a => ?_
  · let g : {i : {i : Occurrence Γ // σ (P493.occurrenceIndex i) = s} // i.1.val.1 = a} → Fin (Γ.multiplicity a) := fun i =>
      ⟨i.1.1.val.2, by have := i.1.1.2; rw [i.2] at this; exact this⟩
    refine Finite.of_injective g fun i j h => ?_
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (i.2.trans j.2.symm) (congrArg Fin.val h))))
  · refine Nat.card_congr ⟨fun i => ⟨⟨i.1, i.2.2⟩, i.2.1⟩, fun i => ⟨i.1.1, i.2, i.1.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem cut_tendsto (s : Bool) (p : LoopCollection × (ℕ → Bool)) :
    Tendsto (fun N => cut s N p) atTop (𝓝 (thin p.1 p.2 s)) := by
  obtain ⟨Γ, σ⟩ := p
  refine (collection_tendsto_iff _ _).2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := ((finite_large_occurrences Γ ε hε).image P493.occurrenceIndex).bddAbove
  filter_upwards [eventually_gt_atTop n₀] with N hN
  obtain ⟨e, he⟩ := P266.occurrence_equiv fun i : {i : Fin N // slotBit Γ σ s i = true} => slotLoop Γ i.1
  obtain ⟨e', he'⟩ := thin_family Γ σ s
  have hb (i : {i : Fin N // slotBit Γ σ s i = true}) : S07.loopEnumerator Γ i.1 ≠ none ∧ σ i.1 = s := of_decide_eq_true i.2
  refine family_matching e e' (fun i => ⟨P493.slotOccurrence Γ i.1 (hb i).1, by rw [P493.index_slotOccurrence]; exact (hb i).2⟩)
    (fun i j h => ?_) (fun i => ?_) hε.le fun k hk => ?_
  · have := congrArg (fun k => P493.occurrenceIndex k.1) h
    simp only [P493.index_slotOccurrence] at this
    exact Subtype.ext (Fin.ext this)
  · rw [he, he', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [slotLoop, P493.slotOccurrence_spec Γ i.1 (hb i).1, Option.elim_some]
    rfl
  · rw [he', Equiv.apply_symm_apply]
    by_contra hd
    have h1 : P493.occurrenceIndex k.1 < N := (hn₀ ⟨k.1, not_le.1 hd, rfl⟩).trans_lt hN
    have h2 : S07.loopEnumerator Γ (P493.occurrenceIndex k.1) ≠ none := by rw [P493.occurrenceIndex_spec]; simp
    refine hk ⟨⟨⟨_, h1⟩, decide_eq_true ⟨h2, k.2⟩⟩, Subtype.ext (P493.occurrenceIndex_injective Γ ?_)⟩
    exact P493.index_slotOccurrence Γ _ h2

theorem thin_measurable (s : Bool) : Measurable fun p : LoopCollection × (ℕ → Bool) => thin p.1 p.2 s :=
  measurable_of_tendsto_metrizable (cut_measurable s) (tendsto_pi_nhds.2 (cut_tendsto s))

end CriticalFK.P1841
