import CriticalFK.K24Run
import CriticalFK.K24Mean
import CriticalFK.P1920Words
import CriticalFK.P1161Area
import CriticalFK.P800Padding

/-! K24: the unused tape of a block which shows the head of the central ring is dominated by a tape, for random size and for exactly n+1 edges. The code of the central cut and
the size read no seeds; given everything of the code but the ring word, and the runs, all heads 0, …, r have the same mass. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.K24
open I01 S03 S48 P659 P1596
open P2243 (shift showKey panelHead)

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

/-- The event does not see the ring word. -/
def NoWord (G : Set P191.CutCode) : Prop := ∀ (p : ℕ × ℕ) (w v : RingWord p.1 p.2) (D : Disk p.1 × Disk p.2), (⟨p, (w, D)⟩ : P191.CutCode) ∈ G → (⟨p, (v, D)⟩ : P191.CutCode) ∈ G

/-- Codes of G with first run r and head a. -/
def heads (G : Set P191.CutCode) (r a : ℕ) : Set P191.CutCode := {e | e ∈ G ∧ 0 < e.1.1 ∧ (wordRuns e.2.1).headD 0 = r ∧ wordHead e.2.1 = a}

theorem heads_le (P : ℝ) {G : Set P191.CutCode} (hG : NoWord G) {r a a' : ℕ} (ha' : a' ≤ r) : mixedCode P (heads G r a) ≤ mixedCode P (heads G r a') := by
  have h : ∀ e : heads G r a, ∃ v : RingWord e.1.1.1 e.1.1.2, wordRuns v = wordRuns e.1.2.1 ∧ wordHead v = a' := fun e =>
    P1920.head_onto e.2.2.1 e.1.2.1 (by rw [e.2.2.2.1]; exact ha')
  choose v h1 h2 using h
  let g : heads G r a → P191.CutCode := fun e => ⟨e.1.1, (v e, e.1.2.2)⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨p, w, D⟩, he⟩ ⟨⟨p', w', D'⟩, he'⟩ h
    obtain rfl : p = p' := congrArg Sigma.fst h
    have h3 := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    have h5 : D = D' := h5
    subst h5
    have h6 := (h1 ⟨⟨p, w, D⟩, he⟩).symm.trans ((congrArg wordRuns h4).trans (h1 ⟨⟨p, w', D⟩, he'⟩))
    obtain rfl : w = w' := word_ext he.2.1 h6 (he.2.2.2.trans he'.2.2.2.symm)
    rfl
  have hg : ∀ e, g e ∈ heads G r a' := fun e => ⟨hG e.1.1 e.1.2.1 _ e.1.2.2 e.2.1, e.2.2.1, by
    change (wordRuns (v e)).headD 0 = r
    rw [h1]; exact e.2.2.2.1, h2 e⟩
  have hs : ∀ T : Set P191.CutCode, mixedCode P T = ∑' e : T, mixedCode P {e.1} := fun T =>
    (Measure.tsum_indicator_apply_singleton _ T .of_discrete).symm.trans (tsum_subtype T fun e => mixedCode P {e}).symm
  rw [hs, hs]
  refine le_trans (ENNReal.tsum_le_tsum fun e => ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun e => (⟨g e, hg e⟩ : heads G r a')) (fun e e' h => hinj (congrArg Subtype.val h)) _)
  exact (word_mass P e.1.1 e.1.2.1 (v e) e.1.2.2).le

theorem bit_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => (weight_support hx).1

theorem exact_bit_ae (n : ℕ) (P : ℝ) : ∀ᵐ x ∂exactPalmLaw n P, x.2.2.2 = false := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => (weight_support hx).1

/-- **The tape which shows the head**, for an event of the code which does not see the ring word. -/
theorem core (P : ℝ) {G : Set P191.CutCode} (hG : NoWord G) (f : SeedKey → SeedKey) (hf : Function.Injective f) {S : Set Seeds} (hS : MeasurableSet S) :
    pairLaw P {x | readCode x ∈ G ∧ 0 < palmBlue x ∧ shown (panelHead x) (ringRun x) (fun k => P562.palmTape x (f k)) ∈ S} ≤ pairLaw P {x | readCode x ∈ G} * seedsLaw S := by
  have hmap : ∀ T : Set P191.CutCode, pairLaw P {x | readCode x ∈ T} = mixedCode P T := fun T => by
    rw [← pairLaw_readCode P505.ring_law, Measure.map_apply readCode_measurable .of_discrete]; rfl
  let E : ℕ → ℕ → Set PalmSample := fun r a => {x | x ∈ {x | readCode x ∈ heads G r a} ∧ (fun k => P562.palmTape x (f k)) ∈ {w | shown a r w ∈ S}}
  have hcov : pairLaw P {x | readCode x ∈ G ∧ 0 < palmBlue x ∧ shown (panelHead x) (ringRun x) (fun k => P562.palmTape x (f k)) ∈ S} ≤ pairLaw P (⋃ r, ⋃ a ∈ Finset.range (r + 1), E r a) := by
    refine measure_mono_ae ?_
    filter_upwards [bit_ae P] with x hx
    rintro ⟨h1, h2, h3⟩
    have hk : 0 < (readCode x).1.1 := by rw [(central_runs P505.ring_law x hx).2]; exact h2
    refine mem_iUnion.2 ⟨ringRun x, mem_iUnion₂.2 ⟨wordHead (readCode x).2.1, Finset.mem_range.2 (Nat.lt_succ_of_le (head_le _ hk)), ⟨h1, hk, rfl, rfl⟩, ?_⟩⟩
    rw [panel_head x hx] at h3
    exact h3
  have hone : ∀ r a, pairLaw P (E r a) ≤ mixedCode P (heads G r a) * seedsLaw {w | shown a r w ∈ S} := by
    intro r a
    refine (P1302.fresh f hf P {x | readCode x ∈ heads G r a} _ (shown_measurable a r hS)).trans ?_
    rw [← hmap]
    refine mul_le_mul_left (measure_mono ?_) _
    rintro x ⟨u, hu, -⟩
    exact hu
  have hrun : ∀ r, ∑ a ∈ Finset.range (r + 1), mixedCode P (heads G r a) * seedsLaw {w | shown a r w ∈ S} = (∑ a ∈ Finset.range (r + 1), mixedCode P (heads G r a)) * seedsLaw S := by
    intro r
    have e : ∀ a ∈ Finset.range (r + 1), mixedCode P (heads G r a) = mixedCode P (heads G r 0) := fun a ha =>
      le_antisymm (heads_le P hG (Nat.zero_le r)) (heads_le P hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))
    rw [Finset.sum_congr rfl fun a ha => by rw [e a ha], ← Finset.mul_sum, mean_seeds r hS, Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hdis : ∑' r, ∑ a ∈ Finset.range (r + 1), mixedCode P (heads G r a) ≤ mixedCode P G := by
    have h1 : ∀ r, ∑ a ∈ Finset.range (r + 1), mixedCode P (heads G r a) = mixedCode P (⋃ a ∈ Finset.range (r + 1), heads G r a) := fun r =>
      (measure_biUnion_finset (fun a _ b _ h => Set.disjoint_left.2 fun e h1 h2 => h (h1.2.2.2.symm.trans h2.2.2.2)) fun a _ => .of_discrete).symm
    simp only [h1]
    rw [← measure_iUnion (fun r r' h => Set.disjoint_left.2 fun e h1 h2 => ?_) fun r => .of_discrete]
    · refine measure_mono fun e he => ?_
      obtain ⟨r, he⟩ := mem_iUnion.1 he
      obtain ⟨a, -, he⟩ := mem_iUnion₂.1 he
      exact he.1
    · obtain ⟨a, -, h1⟩ := mem_iUnion₂.1 h1
      obtain ⟨a', -, h2⟩ := mem_iUnion₂.1 h2
      exact h (h1.2.2.1.symm.trans h2.2.2.1)
  refine hcov.trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun r => (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun a _ => hone r a).trans (hrun r).le)).trans ?_))
  rw [ENNReal.tsum_mul_right, hmap]
  exact mul_le_mul_left hdis _

/-- The keys of an unused tape. -/
def slotKey (e n i : ℕ) : SeedKey → SeedKey := fun k => (5,[e,n,i,k.1.val,Encodable.encode k.2.1],k.2.2)

theorem slotKey_injective (e n i : ℕ) : Function.Injective (slotKey e n i) := by
  rintro ⟨a, l, j⟩ ⟨a', l', j'⟩ h
  simp only [slotKey, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Encodable.encode_inj] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Fin.ext h1, h2, h3]

/-- The unused tape of the slot (e, n, i) which shows the head of the ring. -/
def shownTape (e n i : ℕ) (x : PalmSample) : Seeds := fun k =>
  if k = showKey then shift (panelHead x) (ringRun x) (augmentationSeed x.2.1.2 [e,n,i,k.1.val,Encodable.encode k.2.1] k.2.2)
  else augmentationSeed x.2.1.2 [e,n,i,k.1.val,Encodable.encode k.2.1] k.2.2

theorem fan_zero {A : Set FanInput} (hA : MeasurableSet A) : fanLaw 0 A = seedsLaw {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A} := by
  rw [show fanLaw 0 = (P480.crit 0).prod seedsLaw from rfl, Measure.prod_apply hA, P800.crit_zero_eq, lintegral_dirac]
  rfl

/-- **2.** Random size. -/
theorem shown_fallback {P : ℝ} [IsProbabilityMeasure (pairLaw P)] (e n i : ℕ) {A : Set FanInput} (hA : MeasurableSet A) :
    pairLaw P {x | 0 < palmBlue x ∧ ((P480.ptF,shownTape e n i x) : FanInput) ∈ A} ≤ fanLaw 0 A := by
  have key := core P (G := univ) (fun _ _ _ _ _ => mem_univ _) (slotKey e n i) (slotKey_injective e n i) (measurable_prodMk_left (x := P480.ptF) hA)
  rw [fan_zero hA]
  refine le_trans (measure_mono fun x hx => ?_) (key.trans (mul_le_of_le_one_left' prob_le_one))
  exact ⟨mem_univ _, hx.1, hx.2⟩

/-- Codes of the spheres with n+1 edges. -/
def sizeCodes (n : ℕ) : Set P191.CutCode := {c | c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2}

theorem size_ae (P : ℝ) (n : ℕ) : ∀ᵐ x ∂pairLaw P, x ∈ P594.sizeSet n ↔ readCode x ∈ sizeCodes n := by
  filter_upwards [P1161.code_volume P] with x hx
  constructor
  · intro h
    have h : x.1 = n := h
    rw [← h]; exact hx
  · intro h
    have h1 : _ = _ := hx
    have h2 : _ = _ := h
    have h3 := h1.symm.trans h2
    simp only [remainingVolume] at h3
    change x.1 = n
    push_cast at h3
    omega

/-- **3.** Exactly n+1 edges. -/
theorem exact_shown_fallback {n : ℕ} {P : ℝ} (hz : pairLaw P (P594.sizeSet n) ≠ 0) (ht : pairLaw P (P594.sizeSet n) ≠ ⊤) (e k i : ℕ) {A : Set FanInput} (hA : MeasurableSet A) :
    exactPalmLaw n P {x | 0 < palmBlue x ∧ ((P480.ptF,shownTape e k i x) : FanInput) ∈ A} ≤ fanLaw 0 A := by
  have key := core P (G := sizeCodes n) (fun _ _ _ _ h => h) (slotKey e k i) (slotKey_injective e k i) (measurable_prodMk_left (x := P480.ptF) hA)
  have hs : pairLaw P {x | readCode x ∈ sizeCodes n} = pairLaw P (P594.sizeSet n) :=
    measure_congr ((size_ae P n).mono fun x hx => propext hx.symm)
  rw [hs] at key
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n), fan_zero hA]
  calc _ ≤ (pairLaw P (P594.sizeSet n))⁻¹ * (pairLaw P (P594.sizeSet n) * seedsLaw {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A}) := by
        refine mul_le_mul_right (le_trans (measure_mono_ae ?_) key) _
        filter_upwards [size_ae P n] with x hx
        exact fun h => ⟨hx.1 h.2, h.1.1, h.1.2⟩
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul]

end CriticalFK.K24
