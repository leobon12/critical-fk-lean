import CriticalFK.P2243Law
import CriticalFK.P2243Coin
import CriticalFK.P206Coding
import CriticalFK.P1734Steps
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P2243, Way B: `HeadEven`. An event which is blind for `Swap` is, on the good maps, an event of (two disks, runs, coin, tapes): the images of the event and of its complement under this readout
are analytic and disjoint, so a Borel set separates them. The ring word is uniform given everything else, and every head 0, …, r occurs once for given runs (`P1920.head_onto`, `P1596.word_ext`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 S03 S48 P659 P1596

/-- Codes which differ in the ring word only have the same mass. -/
theorem word_mass (P : ℝ) (p : ℕ × ℕ) (w v : RingWord p.1 p.2) (D : Disk p.1 × Disk p.2) : mixedCode P {(⟨p, (w, D)⟩ : P191.CutCode)} = mixedCode P {(⟨p, (v, D)⟩ : P191.CutCode)} := by
  have e : mixedCode P = (codeIntensity P univ)⁻¹ • codeIntensity P := rfl
  rw [e, Measure.smul_apply, Measure.smul_apply]
  congr 1
  unfold codeIntensity
  rw [Measure.sum_apply _ .of_discrete, Measure.sum_apply _ .of_discrete]
  refine tsum_congr fun p' => ?_
  split_ifs
  swap
  · rfl
  rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete, Measure.map_apply .of_discrete .of_discrete]
  congr 1
  by_cases hp : p' = p
  · subst hp
    have h : ∀ u : RingWord p'.1 p'.2, Sigma.mk p' ⁻¹' {(⟨p', (u, D)⟩ : P191.CutCode)} = ({u} : Set _) ×ˢ ({D} : Set _) := by
      intro u; ext q
      simp only [mem_preimage, mem_singleton_iff, mem_prod, Prod.ext_iff, Sigma.mk.injEq, heq_eq_eq, true_and]
    have hr := P505.ring_law
    rw [h, h, ringFillings, Measure.prod_prod, Measure.prod_prod, P84.word_atom, P84.word_atom]
  · have h : ∀ u : RingWord p.1 p.2, Sigma.mk p' ⁻¹' {(⟨p, (u, D)⟩ : P191.CutCode)} = ∅ := by
      intro u; ext q
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hp (congrArg Sigma.fst h)
    rw [h, h]

/-- The two disks and the runs. -/
def rough (e : P191.CutCode) : S08.Filling × S08.Filling × List ℕ := (codeDisk e false, codeDisk e true, wordRuns e.2.1)

/-- The code with another head. -/
theorem turn (e : P191.CutCode) (hk : 0 < e.1.1) {a : ℕ} (ha : a ≤ (wordRuns e.2.1).headD 0) : ∃ e' : P191.CutCode, rough e' = rough e ∧ wordHead e'.2.1 = a ∧ e'.1 = e.1 ∧
    ∀ P, mixedCode P {e'} = mixedCode P {e} := by
  obtain ⟨p, w, D⟩ := e
  obtain ⟨v, h1, h2⟩ := P1920.head_onto hk w ha
  refine ⟨⟨p, v, D⟩, ?_, h2, rfl, fun P => word_mass P p v w D⟩
  unfold rough
  rw [h1]; rfl

theorem rough_ext {e e' : P191.CutCode} (hk : 0 < e.1.1) (h : rough e = rough e') (hh : wordHead e.2.1 = wordHead e'.2.1) : e = e' := by
  obtain ⟨⟨k, l⟩, w, D₁, D₂⟩ := e
  obtain ⟨⟨k', l'⟩, w', D₁', D₂'⟩ := e'
  simp only [rough, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : (⟨k, D₁⟩ : S08.Filling) = ⟨k', D₁'⟩ := h1
  have h2 : (⟨l, D₂⟩ : S08.Filling) = ⟨l', D₂'⟩ := h2
  cases h1; cases h2
  obtain rfl := word_ext hk h3 hh
  rfl

/-- Codes with first run r and head a. -/
def heads (r a : ℕ) : Set P191.CutCode := {e | 0 < e.1.1 ∧ (wordRuns e.2.1).headD 0 = r ∧ wordHead e.2.1 = a}

theorem even_le (P : ℝ) {r a a' : ℕ} (ha' : a' ≤ r) (F : S08.Filling × S08.Filling × List ℕ → ℝ≥0∞) :
    ∑' e, mixedCode P {e} * (if e ∈ heads r a then F (rough e) else 0) ≤ ∑' e, mixedCode P {e} * (if e ∈ heads r a' then F (rough e) else 0) := by
  have h : ∀ e : heads r a, ∃ e' : P191.CutCode, rough e' = rough e.1 ∧ wordHead e'.2.1 = a' ∧ e'.1 = e.1.1 ∧ ∀ P, mixedCode P {e'} = mixedCode P {e.1} := fun e =>
    turn e.1 e.2.1 (by rw [e.2.2.1]; exact ha')
  choose g h1 h2 h3 h4 using h
  have hinj : Function.Injective g := fun e e' h => Subtype.ext (rough_ext e.2.1 ((h1 e).symm.trans ((congrArg rough h).trans (h1 e'))) (e.2.2.2.trans e'.2.2.2.symm))
  have hs : Function.support (fun e => mixedCode P {e} * (if e ∈ heads r a then F (rough e) else 0)) ⊆ heads r a := by
    intro e he
    by_contra hn
    exact he (by simp [hn])
  rw [← tsum_subtype_eq_of_support_subset hs]
  refine le_trans (ENNReal.tsum_le_tsum fun e => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  have hg : g e ∈ heads r a' := by
    refine ⟨by rw [h3]; exact e.2.1, ?_, h2 e⟩
    have := congrArg (fun q => q.2.2) (h1 e)
    simp only [rough] at this
    rw [this]; exact e.2.2.1
  rw [ite_eq_left e.2, ite_eq_left hg, h1, h4]

/-- What a blind event may see. -/
def sees (ι : S08.Filling × S08.Filling × List ℕ → ℕ) (x : PalmSample) : ℕ × (Bool × (Bool → Seeds)) :=
  (ι (rough (readCode x)), (physicalDirection x.2.1 x.2.2, P1920.tapes P505.ring_law x))

theorem headEven_of : HeadEven := by
  intro P hP E hE hb r a a' ha ha'
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.le_zero.1 ha, Nat.le_zero.1 ha']
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat (S08.Filling × S08.Filling × List ℕ)
  have := P206.palm_standardBorel
  have hβ : Measurable (sees ι) :=
    ((measurable_of_countable (fun e : P191.CutCode => ι (rough e))).comp readCode_measurable).prodMk (side_coin_measurable.prodMk (P1920.tapes_measurable P505.ring_law))
  set Ω₀ : Set PalmSample := {x | x.2.2.2 = false ∧ ∀ s, 0 < (codeDisk (readCode x) s).1} with hΩ
  have mΩ : MeasurableSet Ω₀ := P1734.flag_measurable.inter (readCode_measurable (MeasurableSet.of_discrete (s := {e | ∀ s, 0 < (codeDisk e s).1})))
  have A1 := (hE.inter mΩ).analyticSet_image hβ
  have A2 := (hE.compl.inter mΩ).analyticSet_image hβ
  have hd : Disjoint (sees ι '' (E ∩ Ω₀)) (sees ι '' (Eᶜ ∩ Ω₀)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx, gx⟩, rfl⟩ ⟨y, ⟨hy, gy⟩, he⟩
    have e1 := hι (congrArg Prod.fst he)
    have e2 := congrArg Prod.snd he
    refine hy (hb x y ⟨⟨gx.1, gy.1⟩, fun s => ?_, congrArg (fun q => q.2.2) e1, congrArg Prod.snd e2, congrArg Prod.fst e2, gx.2⟩ hx)
    cases s
    · exact congrArg Prod.fst e1
    · exact congrArg (fun q => q.2.1) e1
  obtain ⟨C, hC1, hC2, mC⟩ := A1.measurablySeparable A2 hd
  have hEC : ∀ x ∈ Ω₀, x ∈ E ↔ sees ι x ∈ C := fun x hx =>
    ⟨fun h => hC1 ⟨x, ⟨h, hx⟩, rfl⟩, fun h => by_contra fun hn => Set.disjoint_left.1 hC2 ⟨x, ⟨hn, hx⟩, rfl⟩ h⟩
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability P505.ring_law hP
  set ρ := fairBit.prod (Measure.pi fun _ : Bool => seedsLaw) with hρ
  let F : S08.Filling × S08.Filling × List ℕ → ℝ≥0∞ := fun q => ρ (Prod.mk (ι q) ⁻¹' C)
  have key : ∀ a, pairLaw P (E ∩ {x | ringRun x = r ∧ panelHead x = a}) = ∑' e, mixedCode P {e} * (if e ∈ heads r a then F (rough e) else 0) := by
    intro a
    let W : Set (P191.CutCode × (Bool × (Bool → Seeds))) := {q | q.1 ∈ heads r a ∧ (ι (rough q.1), q.2) ∈ C}
    have mW : MeasurableSet W := (measurable_fst (MeasurableSet.of_discrete (s := heads r a))).inter
      ((((measurable_of_countable (fun e : P191.CutCode => ι (rough e))).comp measurable_fst).prodMk measurable_snd) mC)
    have e : (E ∩ {x | ringRun x = r ∧ panelHead x = a} : Set PalmSample) =ᵐ[pairLaw P]
        (fun x => (readCode x, (physicalDirection x.2.1 x.2.2, P1920.tapes P505.ring_law x))) ⁻¹' W := by
      filter_upwards [P1596.bit_ae P] with x hx
      refine propext ?_
      have hh := panel_head x hx
      have big : ringRun x = r → 0 < (readCode x).1.1 ∧ x ∈ Ω₀ := by
        intro h
        have hk : 0 < (readCode x).1.1 := by
          rcases Nat.eq_zero_or_pos (readCode x).1.1 with h0 | h0
          · have h1 := runs_length (readCode x).2.1
            unfold ringRun at h
            rw [List.eq_nil_of_length_eq_zero (h1.trans h0)] at h
            simp at h; omega
          · exact h0
        have hl : 0 < (readCode x).1.2 := by
          have h1 := runs_sum (readCode x).2.1 hk
          unfold ringRun at h
          cases h2 : wordRuns (readCode x).2.1 with
          | nil => rw [h2] at h; simp at h; omega
          | cons b l => rw [h2] at h h1; simp at h h1; omega
        refine ⟨hk, hx, fun s => ?_⟩
        cases s
        · exact hk
        · exact hl
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨g1, g2⟩ := big h2
        exact ⟨⟨g1, h2, hh.symm.trans h3⟩, (hEC x g2).1 h1⟩
      · rintro ⟨⟨g1, g2, g3⟩, g4⟩
        exact ⟨(hEC x (big g2).2).2 g4, g2, hh.trans g3⟩
    rw [measure_congr e, ← Measure.map_apply side_codes_measurable mW, side_coin_law hP, Measure.prod_apply mW, lintegral_countable']
    refine tsum_congr fun q => ?_
    rw [mul_comm]
    congr 1
    split_ifs with h
    · refine congrArg ρ ?_
      ext t; exact ⟨fun g => g.2, fun g => ⟨h, g⟩⟩
    · refine (congrArg ρ (?_ : _ = (∅ : Set _))).trans measure_empty
      ext t; exact ⟨fun g => h g.1, fun g => g.elim⟩
  rw [key, key]
  exact le_antisymm (even_le P ha' F) (even_le P ha F)

end CriticalFK.P2243
