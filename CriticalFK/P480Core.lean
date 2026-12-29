import CriticalFK.P480Stop

/-! P480: the law of word and pieces of the exploration, for given side lengths. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

def ptF : S08.Filling := ⟨0, S03.pointDisk⟩
def seqOf (l : List S08.Filling) (i : ℕ) : S08.Filling := (l[i]?).getD ptF

/-- The law of the piece number `i` without its tape. -/
def fillLaw (b : S08.SideLengths) (w : List Step) (i : ℕ) : Measure S08.Filling :=
  if i = w.length then haltLaw ((S08.runLengths b w).getD ⟨0, 0⟩)
  else crit ((S08.childPerimeters b w)[i]?.getD 0)

instance (b w i) : IsProbabilityMeasure (fillLaw b w i) := by unfold fillLaw; split_ifs <;> infer_instance

theorem pieceLaw_eq (b w i) : pieceLaw (b, w) i = (fillLaw b w i).prod tapeLaw := by
  unfold pieceLaw fillLaw
  dsimp only
  split_ifs
  · rfl
  · rfl

theorem crit_zero : crit 0 {ptF} = 1 := by
  rw [crit_atom (p := 0) (D := ptF) rfl, P71.partition_zero, div_one]
  simp [fWeight, S03.diskWeight, S03.diskLoops, S03.diskVolume, S03.pointDisk, ptF]

theorem childPerimeters_length (w : List Step) : ∀ b, (S08.childPerimeters b w).length ≤ w.length + 1 := by
  induction w with
  | nil => intro b; simp [S08.childPerimeters]
  | cons a w ih =>
    intro b
    rw [S08.childPerimeters]
    cases S08.lengthStep b a with
    | none => simp
    | some c => simpa using ih c

/-- The probability of the pieces under the product law. -/
def fillProd (b : S08.SideLengths) (w : List Step) (l : List S08.Filling) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range (w.length + 1), fillLaw b w i {seqOf l i}

theorem fillProd_eq (b w l) (hl : l.length = w.length + 1) :
    Measure.infinitePi (fillLaw b w) {seqOf l} = fillProd b w l := by
  rw [Measure.infinitePi_singleton, fillProd]
  refine tprod_eq_prod fun i hi => ?_
  have hi : w.length + 1 ≤ i := by simpa using hi
  have h1 : seqOf l i = ptF := by
    rw [seqOf, List.getElem?_eq_none (by omega)]; rfl
  rw [h1, fillLaw, ite_eq_right (by omega), List.getElem?_eq_none ((childPerimeters_length w b).trans hi)]
  exact crit_zero

theorem fillProd_cons {b c : S08.SideLengths} {a : Step} (hc : S08.lengthStep b a = some c) (w C l) :
    fillProd b (a :: w) (C :: l) = crit a.child {C} * fillProd c w l := by
  have h0 : fillLaw b (a :: w) 0 = crit a.child := by
    simp [fillLaw, S08.childPerimeters]
  have h1 : ∀ i, fillLaw b (a :: w) (i + 1) = fillLaw c w i := fun i => by
    simp only [fillLaw, List.length_cons, Nat.add_right_cancel_iff, S08.runLengths, hc, Option.bind_some,
      S08.childPerimeters, List.getElem?_cons_succ]
  unfold fillProd
  rw [List.length_cons, Finset.prod_range_succ', h0]
  simp only [h1]
  exact mul_comm _ _

theorem bound_le (w : List Step) : ∀ (b : S08.SideLengths) (l : List S08.Filling), bound b w l ≤
    S08.peelWordMass b w * (1 - S08.peelStepLaw ((S08.runLengths b w).getD ⟨0, 0⟩) univ) * fillProd b w l := by
  induction w with
  | nil =>
    intro b l
    rcases l with _ | ⟨E, _ | ⟨C, l⟩⟩
    · exact bot_le
    · have : fillProd b [] [E] = haltLaw b {E} := by simp [fillProd, fillLaw, S08.runLengths, seqOf]
      rw [this, S08.peelWordMass, one_mul]
      exact haltMass_le b E
    · exact bot_le
  | cons a w ih =>
    intro b l
    rcases l with _ | ⟨C, l⟩
    · exact bot_le
    · cases hc : S08.lengthStep b a with
      | none => rw [bound, hc]; exact bot_le
      | some c =>
        rw [fillProd_cons hc, bound, S08.peelWordMass, S08.runLengths, hc]
        simp only [Option.bind_some]
        exact (mul_le_mul_right (mul_le_mul_right (ih c l) _) _).trans (le_of_eq (by ring))

/-- The law of word and pieces. -/
def runLaw (b : S08.SideLengths) : Measure (List Step × (ℕ → S08.Filling)) :=
  (stopLaw b).bind fun w => (Measure.infinitePi (fillLaw b w)).map (Prod.mk w)

instance (b w) : IsProbabilityMeasure ((Measure.infinitePi (fillLaw b w)).map (Prod.mk w)) := ⟨by
  rw [Measure.map_apply measurable_prodMk_left .univ, preimage_univ]; exact measure_univ⟩

instance (b) : IsProbabilityMeasure (runLaw b) := ⟨by
  rw [runLaw, Measure.bind_apply .univ (measurable_of_countable _).aemeasurable]; simp⟩

theorem runLaw_atom (b w l) (hl : l.length = w.length + 1) : bound b w l ≤ runLaw b {(w, seqOf l)} := by
  rw [runLaw, Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  refine le_trans ?_ (ENNReal.le_tsum w)
  rw [Measure.map_apply measurable_prodMk_left (measurableSet_singleton _),
    show Prod.mk w ⁻¹' {(w, seqOf l)} = {seqOf l} by ext; simp, fillProd_eq b w l hl, mul_comm]
  exact (bound_le w b l).trans (mul_le_mul_left (stop_atom b w) _)

/-- Word and pieces of the finished exploration. -/
def ex (b : S08.SideLengths) (x : Sample) : List Step × List S08.Filling :=
  if h : ∃ z : List Step × List S08.Filling, Full (coinsOf x.2) x.1 b z.1 z.2 then h.choose else ([], [])

theorem ex_eq {b x w l} (h : Full (coinsOf x.2) x.1 b w l) : ex b x = (w, l) := by
  have hx : ∃ z : List Step × List S08.Filling, Full (coinsOf x.2) x.1 b z.1 z.2 := ⟨(w, l), h⟩
  rw [ex, dite_eq_left hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec.unique h
  exact Prod.ext h1 h2

theorem ex_full {b : S08.SideLengths} {x : Sample} (h : x.1.1 = b.perimeter) :
    Full (coinsOf x.2) x.1 b (ex b x).1 (ex b x).2 := by
  obtain ⟨w, l, hF⟩ := full_exists _ (coinsOf x.2) x.1 b le_rfl h
  rw [ex_eq hF]; exact hF

theorem Full.per {κ D b w l} (h : Full κ D b w l) : D.1 = b.perimeter := by
  cases w with
  | nil => exact h.1
  | cons a w => obtain ⟨_, _, _, _, _, h, -⟩ := h; exact h

theorem Full.length {κ D b w l} (h : Full κ D b w l) : l.length = w.length + 1 := by
  induction w generalizing κ D b l with
  | nil => rw [h.2.1]; rfl
  | cons a w ih => obtain ⟨_, _, _, _, rfl, _, _, _, _, h⟩ := h; simp [ih h]

theorem ex_measurable (b) : Measurable (ex b) := by
  refine measurable_to_countable' fun z => ?_
  have : ex b ⁻¹' {z} = fullSet b z.1 z.2 ∪ ({x | x.1.1 ≠ b.perimeter} ∩ {_x | ([], []) = z}) := by
    ext x
    by_cases h : x.1.1 = b.perimeter
    · constructor
      · rintro rfl; exact .inl (ex_full h)
      · rintro (h' | ⟨h', -⟩)
        · exact ex_eq h'
        · exact (h' h).elim
    · have h1 : ex b x = ([], []) := by
        rw [ex, dite_eq_right]; rintro ⟨z, hz⟩; exact h hz.per
      constructor
      · intro hx; exact .inr ⟨h, h1.symm.trans hx⟩
      · rintro (h' | ⟨-, h'⟩)
        · exact (h h'.per).elim
        · exact h1.trans h'
  rw [this]
  exact (fullSet_measurable _ _ _).union
    ((measurable_fst (t := {D : S08.Filling | D.1 ≠ b.perimeter}) .of_discrete).inter (.const _))

theorem crit_per (p : ℕ) : ∀ᵐ D ∂crit p, D.1 = p := by
  rw [crit, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
  exact .of_forall fun _ => rfl

theorem sample_per (p : ℕ) : ∀ᵐ x ∂sampleLaw p, x.1.1 = p :=
  Measure.quasiMeasurePreserving_fst.ae (crit_per p)

/-- Pieces as a sequence. -/
def asSeq (z : List Step × List S08.Filling) : List Step × (ℕ → S08.Filling) := (z.1, seqOf z.2)

theorem asSeq_inj : InjOn asSeq {z | z.2.length = z.1.length + 1} := by
  rintro ⟨w, l⟩ h ⟨w', l'⟩ h' he
  obtain ⟨rfl, h2⟩ := Prod.mk.inj he
  have h : l.length = w.length + 1 := h
  have h' : l'.length = w.length + 1 := h'
  refine Prod.ext rfl (List.ext_getElem (h.trans h'.symm) fun i hi hi' => ?_)
  have := congrFun h2 i
  simpa [seqOf, hi, hi'] using this

/-- **The core.** Word and pieces of the exploration have the law of the stopped peeling word and of independent
disks. -/
theorem core (b : S08.SideLengths) : ((sampleLaw b.perimeter).map (ex b)).map asSeq = runLaw b := by
  have hj : Measurable asSeq := measurable_of_countable _
  set ν := (sampleLaw b.perimeter).map (ex b) with hν
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.map_apply (ex_measurable b) .univ, preimage_univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (ν.map asSeq) := ⟨by
    rw [Measure.map_apply hj .univ, preimage_univ]; exact measure_univ⟩
  let V : Set (List Step × List S08.Filling) := {z | z.2.length = z.1.length + 1}
  have hV : ν Vᶜ = 0 := by
    rw [hν, Measure.map_apply (ex_measurable b) .of_discrete]
    refine measure_mono_null (t := {x | ¬ x.1.1 = b.perimeter}) (fun x hx h => hx ?_) (ae_iff.mp (sample_per b.perimeter))
    exact (ex_full h).length
  have ha : ∀ z ∈ V, ν {z} ≤ runLaw b {asSeq z} := by
    rintro ⟨w, l⟩ hz
    refine le_trans ?_ (runLaw_atom b w l hz)
    refine le_trans ?_ (fullSet_le w b l)
    rw [hν, Measure.map_apply (ex_measurable b) (measurableSet_singleton _)]
    refine measure_mono_ae ?_
    filter_upwards [sample_per b.perimeter] with x hx h
    have := ex_full hx
    rw [show ex b x = (w, l) from h] at this
    exact this
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun S hS => ?_)
  rw [Measure.map_apply hj hS]
  have hA : (asSeq ⁻¹' S ∩ V).Countable := to_countable _
  calc ν (asSeq ⁻¹' S) ≤ ν (asSeq ⁻¹' S ∩ V) + ν Vᶜ := by
        refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
        by_cases h : z ∈ V
        · exact .inl ⟨hz, h⟩
        · exact .inr h
    _ = ν (⋃ z ∈ asSeq ⁻¹' S ∩ V, {z}) := by rw [hV, add_zero, biUnion_of_singleton]
    _ = ∑' z : ↥(asSeq ⁻¹' S ∩ V), ν {z.1} :=
        measure_biUnion hA (fun x _ y _ h => disjoint_singleton.mpr h) fun _ _ => measurableSet_singleton _
    _ ≤ ∑' z : ↥(asSeq ⁻¹' S ∩ V), runLaw b {asSeq z.1} := ENNReal.tsum_le_tsum fun z => ha z.1 z.2.2
    _ = runLaw b (⋃ z ∈ asSeq ⁻¹' S ∩ V, {asSeq z}) :=
        (measure_biUnion hA (fun x hx y hy h => disjoint_singleton.mpr fun he => h (asSeq_inj hx.2 hy.2 he))
          fun _ _ => measurableSet_singleton _).symm
    _ ≤ runLaw b S := measure_mono (iUnion₂_subset fun z hz => singleton_subset_iff.mpr hz.1)

end CriticalFK.P480
