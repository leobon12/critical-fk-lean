import CriticalFK.P956Resample
import CriticalFK.P956Slot

/-! P956: the sublists of one independent list which hit disjoint classes are independent
lists, and independent of everything which is read from the classes only. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 P842 P657

theorem class_law (hl : SharedListLaw) {n : ℕ} (μ : Measure (Fin (n+1))) [IsProbabilityMeasure μ]
    (hμ : ∀ a, μ {a} ≠ 0) {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (g : Fin (n+1) → α) (I : Set ℕ) (Q : ℕ → Set (Fin (n+1)))
    (hQ : ∀ i ∈ I, (Q i).Nonempty)
    (hg : ∀ i ∈ I, ∀ a ∈ Q i, ∀ b, b ∈ Q i ↔ g b = g a)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) (c : ℕ → Fin (n+1))
    {B : Set (ℕ → α)} (hB : MeasurableSet B) {C : Set (ℕ → ℕ → Fin (n+1))} (hC : MeasurableSet C) :
    MeasurableSet {v : ℕ → Fin (n+1) | (fun j => g (v j)) ∈ B ∧
        (fun i => if i ∈ I then fun m => v (Nat.nth (fun j => v j ∈ Q i) m) else c) ∈ C} ∧
    MeasurableSet {v : ℕ → Fin (n+1) | (fun j => g (v j)) ∈ B} ∧
    (Measure.infinitePi fun _ : ℕ => μ) {v | (fun j => g (v j)) ∈ B ∧
        (fun i => if i ∈ I then fun m => v (Nat.nth (fun j => v j ∈ Q i) m) else c) ∈ C} =
      (Measure.infinitePi fun _ : ℕ => μ) {v | (fun j => g (v j)) ∈ B} *
        (Measure.infinitePi fun i => if i ∈ I then
          Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond μ (Q i)) else Measure.dirac c) C := by
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card (range g) = r + 1 :=
    ⟨Fintype.card (range g) - 1, by
      have : 0 < Fintype.card (range g) := Fintype.card_pos_iff.2 ⟨⟨g 0, 0, rfl⟩⟩
      omega⟩
  let enc : range g ≃ Fin (r+1) := Fintype.equivFinOfCardEq hr
  let tag : Fin (n+1) → Fin (r+1) := fun a => enc ⟨g a, a, rfl⟩
  let dec : Fin (r+1) → α := fun b => (enc.symm b).1
  have hdt : ∀ a, dec (tag a) = g a := fun a => by simp [dec, tag]
  have htag : ∀ a b, tag a = tag b ↔ g a = g b := fun a b => by simp [tag, Subtype.ext_iff]
  have hne : ∀ b, μ {a | tag a = b} ≠ 0 := by
    intro b
    obtain ⟨⟨_, a, rfl⟩, rfl⟩ := enc.surjective b
    exact fun h => hμ a (measure_mono_null (by rintro _ rfl; rfl) h)
  let β : ℕ → Fin (r+1) := fun i => if h : i ∈ I then tag (hQ i h).some else 0
  have hβ : ∀ i ∈ I, ∀ a, a ∈ Q i ↔ tag a = β i := by
    intro i hi a
    simp only [β, dite_eq_left hi]
    rw [htag]
    exact hg i hi _ (hQ i hi).some_mem a
  have hinj : InjOn β I := by
    intro i hi j hj hij
    by_contra hne
    have h1 : tag (hQ i hi).some = β i := (hβ i hi _).1 (hQ i hi).some_mem
    exact Set.disjoint_left.1 (hd i hi j hj hne) (hQ i hi).some_mem
      ((hβ j hj _).2 (h1.trans hij))
  have hcp : ∀ b, IsProbabilityMeasure (ProbabilityTheory.cond μ {a | tag a = b}) := fun b =>
    ProbabilityTheory.cond_isProbabilityMeasure (hne b)
  obtain ⟨hthin, hlaw⟩ := hl n r μ tag inferInstance hne
  let P : Fin (r+1) → Measure (ℕ → Fin (n+1)) := fun b =>
    Measure.infinitePi fun _ : ℕ => ProbabilityTheory.cond μ {a | tag a = b}
  let pick : (Fin (r+1) → ℕ → Fin (n+1)) → ℕ → ℕ → Fin (n+1) :=
    fun y i => if i ∈ I then y (β i) else c
  have hpick : Measurable pick := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ I
    · simpa only [pick, ite_eq_left hi] using measurable_pi_apply (β i)
    · simp only [pick, ite_eq_right hi]; exact measurable_const
  have hdec : Measurable fun (T : ℕ → Fin (r+1)) j => dec (T j) :=
    measurable_pi_iff.2 fun j => (Measurable.of_discrete (f := dec)).comp (measurable_pi_apply j)
  have hts : Measurable fun (v : ℕ → Fin (n+1)) j => tag (v j) :=
    measurable_pi_iff.2 fun j => (Measurable.of_discrete (f := tag)).comp (measurable_pi_apply j)
  let B' : Set (ℕ → Fin (r+1)) := (fun T j => dec (T j)) ⁻¹' B
  have hB' : MeasurableSet B' := hdec hB
  have hset : {v : ℕ → Fin (n+1) | (fun j => g (v j)) ∈ B ∧
        (fun i => if i ∈ I then fun m => v (Nat.nth (fun j => v j ∈ Q i) m) else c) ∈ C} =
      (fun v => ((fun j => tag (v j)), thin tag v)) ⁻¹' (B' ×ˢ (pick ⁻¹' C)) := by
    ext v
    have h1 : (fun i => if i ∈ I then fun m => v (Nat.nth (fun j => v j ∈ Q i) m) else c) =
        pick (thin tag v) := by
      funext i
      by_cases hi : i ∈ I
      · simp only [pick, ite_eq_left hi, hβ i hi]; rfl
      · simp only [pick, ite_eq_right hi]
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, B', hdt, h1]
  have hBs : {v : ℕ → Fin (n+1) | (fun j => g (v j)) ∈ B} = (fun v j => tag (v j)) ⁻¹' B' := by
    ext v; simp only [mem_ofPred_eq, mem_preimage, B', hdt]
  have hr2 := partial_reindex P β I hinj c
  refine ⟨hset ▸ (hts.prodMk hthin) (hB'.prod (hpick hC)), hBs ▸ hts hB', ?_⟩
  rw [hset, ← Measure.map_apply (hts.prodMk hthin) (hB'.prod (hpick hC)), hlaw,
    Measure.prod_prod, Measure.map_apply hts hB', ← hBs]
  congr 1
  rw [← Measure.map_apply hpick hC]
  refine congrArg (fun m : Measure (ℕ → ℕ → Fin (n+1)) => m C) (hr2.trans ?_)
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp only [ite_eq_left hi, P]
    have : {a | tag a = β i} = Q i := by ext a; exact (hβ i hi a).symm
    rw [this]
  · simp only [ite_eq_right hi]

/-- The law of one slot. -/
def slotLaw (n : ℕ) : Measure (Fin (n+1)) :=
  seedLaw.map fun r => (⟨slot (n+1) r, slot_lt n.succ_pos r⟩ : Fin (n+1))

theorem slotFin_measurable (n : ℕ) :
    Measurable fun r => (⟨slot (n+1) r, slot_lt n.succ_pos r⟩ : Fin (n+1)) := by
  refine measurable_to_countable' fun a => ?_
  have he : (fun r => (⟨slot (n+1) r, slot_lt n.succ_pos r⟩ : Fin (n+1))) ⁻¹' {a} =
      slot (n+1) ⁻¹' {a.val} := by
    ext r; simp [Fin.ext_iff]
  rw [he]
  exact slot_measurable (n+1) (measurableSet_singleton _)

theorem slotLaw_prob (n : ℕ) : IsProbabilityMeasure (slotLaw n) := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  exact (Measure.isProbabilityMeasure_map_iff (slotFin_measurable n).aemeasurable).2 inferInstance

theorem slotLaw_singleton (n : ℕ) (a : Fin (n+1)) : slotLaw n {a} = ((n+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  have hm : MeasurableSet {r | slot (n+1) r = a.val} := slot_measurable _ (measurableSet_singleton _)
  have he : (fun r => (⟨slot (n+1) r, slot_lt n.succ_pos r⟩ : Fin (n+1))) ⁻¹' {a} =
      {r | slot (n+1) r = a.val} := by
    ext r; simp [Fin.ext_iff]
  rw [slotLaw, Measure.map_apply (slotFin_measurable n) (measurableSet_singleton _), he,
    ← lintegral_indicator_one hm, seed_cells n.succ_pos _ (measurable_one.indicator hm),
    Finset.sum_eq_single a.val]
  · rw [lintegral_congr_ae (g := fun _ => 1) (ae_seed.mono fun x hx => by
      have := slot_cell a.2 hx
      simp only [indicator, mem_ofPred_eq, this, ite_true, Pi.one_apply])]
    simp
  · intro i hi hia
    rw [lintegral_congr_ae (g := fun _ => 0) (ae_seed.mono fun x hx => by
      have := slot_cell (Finset.mem_range.1 hi) hx
      simp only [indicator, mem_ofPred_eq, this, hia, ite_false])]
    simp
  · intro h; exact absurd (Finset.mem_range.2 a.2) h

/-- The index of a uniform slot of `Q` in another numbering of `Q`. -/
theorem cond_map (n : ℕ) (Q : Set (Fin (n+1))) (hQ : Q.Nonempty) (f : Fin (n+1) → ℕ)
    (hf : InjOn f Q) (E : Finset ℕ) (hE : ∀ e, e ∈ E ↔ ∃ a ∈ Q, f a = e) :
    (ProbabilityTheory.cond (slotLaw n) Q).map f = uniformOn E := by
  have := slotLaw_prob n
  have hs : ∀ F : Finset (Fin (n+1)), slotLaw n F = F.card * ((n+1 : ℕ) : ℝ≥0∞)⁻¹ := fun F => by
    rw [← sum_measure_singleton]; simp only [slotLaw_singleton, Finset.sum_const, nsmul_eq_mul]
  have h0 : ((n+1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have ht : ((n+1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hEQ : E = Q.toFinset.image f := by
    ext e; simp [hE]
  have hcard : E.card = Q.toFinset.card := by
    rw [hEQ, Finset.card_image_of_injOn (by simpa using hf)]
  have hQc : (Q.toFinset.card : ℝ≥0∞) ≠ 0 := by
    have : 0 < Q.toFinset.card := Finset.card_pos.2 (by simpa using hQ)
    exact_mod_cast this.ne'
  refine Measure.ext_of_singleton fun e => ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _),
    ProbabilityTheory.cond_apply .of_discrete, uniformOn, Measure.finsetSum_apply]
  have hQm : slotLaw n Q = Q.toFinset.card * ((n+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← hs]; simp
  by_cases he : e ∈ E
  · obtain ⟨a, ha, rfl⟩ := (hE e).1 he
    have h1 : Q ∩ f ⁻¹' {f a} = {a} := by
      ext b
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => hf h.1 ha h.2, by rintro rfl; exact ⟨ha, rfl⟩⟩
    rw [h1, slotLaw_singleton, hQm, Finset.sum_eq_single (f a)]
    · rw [ENNReal.mul_inv (.inl hQc) (.inl (by simp)), mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.inv_ne_zero.2 (by simp)) (by simp), hcard]
      simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd he h
  · have h1 : Q ∩ f ⁻¹' {e} = ∅ := by
      ext b
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h => he ((hE e).2 ⟨b, h.1, h.2⟩)
    rw [h1, measure_empty, mul_zero, Finset.sum_eq_zero]
    intro b hb
    have : b ≠ e := fun h => he (h ▸ hb)
    simp [this]

end CriticalFK.P956

#print axioms CriticalFK.P956.class_law
#print axioms CriticalFK.P956.cond_map
