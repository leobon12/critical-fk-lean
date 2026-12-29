import CriticalFK.P1920Tree

/-! P1920: `fullMass` is the mass of the ring word times the masses of the callers, each with its whole shown list: the recorded
targets of a chart are different entries, and `hiddenMass` counts the other ones. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode stopStep targetIndex callerMass chartCode)
open P1596 (sideOf stepAddr sideCallers theCode codeAt code_some mem_side)
open P1595 (aimCost bodyMass callerMass_eq)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

abbrev srcOf (c : FiniteChartCode) (a : S12.Address) : Bool := decide ((a,0) ∈ c.key.marks)

/-- Perimeter of a caller. -/
def rim (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) : ℝ≥0∞ := (theCode c x P m a).size

theorem source_some (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) :
    (theCode c x P m a).source.isSome = true ↔ srcOf c a = true ∧ freshAt x a = true := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  rw [code_some hd, freshAt_eq hd]
  unfold codeOf
  dsimp only
  split_ifs with h <;> simpa using h

/-- The recorded targets. -/
def readers (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : Finset S12.Address :=
  (callers c).toFinset.filter fun a => readsTarget c a ∧ poolBirth x a = b

theorem aim_eq (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) :
    aimCost (theCode c x P m a) = if readsTarget c a then (rim c P m x (poolBirth x a))⁻¹ else 1 := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  by_cases hr : readsTarget c a
  · obtain ⟨j, hj⟩ := index_some hx.1 hr
    obtain ⟨-, D, e, g1, g2, g3⟩ := P1598.birth_data hx.1 ha hd
    have h1 : rim c P m x (poolBirth x a) = (d.originalRim.length : ℝ≥0∞) := by
      rw [rim, code_some g1, g3, P1598.rim_length]; rfl
    rw [ite_eq_left hr, h1, code_some hd, aimCost]
    simp [codeOf, hr, P1598.index_eq hd, hj]
  · rw [ite_eq_right hr, code_some hd, aimCost]
    simp [codeOf, hr]

theorem recorded_eq (hx : H22.Whole c P m x) (hb : x.2.2.2 = false) (h0 : [0] ∈ callers c) (b : S12.Address) :
    P1751.recorded c b = (readers c x b).card ∧ (readers c x b).card ≤ H22.poolLen c x b := by
  choose! f hf using fun a (h : readsTarget c a) => index_some hx.1 h
  have hinj : ∀ a ∈ readers c x b, ∀ a' ∈ readers c x b, f a = f a' → a = a' := by
    intro a ha a' ha' h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
    obtain ⟨h1', h2', h3'⟩ := Finset.mem_filter.1 ha'
    exact index_injective hx hb h0 (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h1') (h3.trans h3'.symm) (hf a h2) (by rw [h]; exact hf a' h2')
  constructor
  · have hn : c.key.marks.Nodup := by rw [P1598.marks_eq hx.1]; exact List.nodup_dedup _
    unfold P1751.recorded
    rw [← List.toFinset_card_of_nodup (hn.filter _)]
    symm
    refine Finset.card_bij (fun a _ => (b, f a + 1)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
      have := P1598.read_mark hx.1 h2 (hf a h2)
      rw [h3] at this
      simp [this]
    · intro a ha a' ha' h
      exact hinj a ha a' ha' (by simpa using h)
    · rintro ⟨b', n⟩ hq
      obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hq)
      simp only [decide_eq_true_eq] at h2
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨a, h3, h4, h5, h6⟩ := P1598.mark_source hx.1 h1
      dsimp only at h5 h6
      rcases h6 with h6 | ⟨j, h6, h7⟩
      · omega
      · refine ⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 h3, h4, h5.symm⟩, ?_⟩
        have := Option.some.inj ((hf a h4).symm.trans h6)
        rw [this, h7]
  · have h1 : (readers c x b).card ≤ (Finset.range (H22.poolLen c x b)).card := by
      refine Finset.card_le_card_of_injOn f ?_ hinj
      intro a ha
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
      have := index_lt h2 (hf a h2)
      rw [h3] at this
      exact Finset.mem_coe.2 (Finset.mem_range.2 this)
    simpa using h1

theorem hidden_eq (hx : H22.Whole c P m x) : P1751.hiddenMass c (H22.hidden c P m x) =
    ∏ a ∈ (callers c).toFinset, if freshAt x a = true then
      (rim c P m x a)⁻¹ ^ (H22.poolLen c x a - P1751.recorded c a) else 1 := by
  have hn : (callers c).Nodup := List.nodup_dedup _
  have hz : ∀ (l : List S12.Address) (g : S12.Address → Option (ℕ × List ℕ)), l.zip (l.map g) = l.map fun a => (a, g a) := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  unfold P1751.hiddenMass H22.hidden
  dsimp only
  rw [hz, List.map_map, ← List.prod_toFinset _ hn]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha := List.mem_toFinset.1 ha
  obtain ⟨d, hd⟩ := caller_some hx ha
  simp only [Function.comp]
  by_cases hf : freshAt x a = true
  · rw [pool_some hd ((birth_iff hx ha).1 hf), ite_eq_left hf]
    have h1 : (P1751.rimLen x a : ℝ≥0∞) = rim c P m x a := by
      have hf' := hf
      rw [freshAt_eq hd] at hf'
      obtain ⟨D, b, rfl⟩ := fresh_form hd hf'
      rw [P1751.rimLen, hd, rim, code_some hd]
      simp only [Option.map_some, Option.getD_some, P1598.rim_length]; rfl
    simp only [Option.map_some, Option.getD_some, h1, poolOf_length hd]
  · have : H22.pool c x a = none := by
      unfold H22.pool; exact ite_eq_right fun h => hf ((birth_iff hx ha).2 h)
    rw [this, ite_eq_right hf]; rfl

/-- The recorded and the other entries together. -/
theorem lists_mass (hx : H22.Whole c P m x) (hb : x.2.2.2 = false) (h0 : [0] ∈ callers c) :
    (∏ a ∈ (callers c).toFinset, aimCost (theCode c x P m a)) * P1751.hiddenMass c (H22.hidden c P m x) =
      ∏ a ∈ (callers c).toFinset, if freshAt x a = true then (rim c P m x a)⁻¹ ^ (poolOf c x a).length else 1 := by
  have h1 : ∏ a ∈ (callers c).toFinset, aimCost (theCode c x P m a) =
      ∏ b ∈ (callers c).toFinset, (rim c P m x b)⁻¹ ^ (readers c x b).card := by
    rw [Finset.prod_congr rfl fun a ha => aim_eq hx (List.mem_toFinset.1 ha), ← Finset.prod_filter,
      ← Finset.prod_fiberwise_of_maps_to (t := (callers c).toFinset) (g := poolBirth x)
        fun a ha => List.mem_toFinset.2 (birth_mem hx (List.mem_toFinset.1 (Finset.mem_filter.1 ha).1))]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.filter_filter]
    exact Finset.prod_eq_pow_card fun a ha => by rw [(Finset.mem_filter.1 ha).2.2]
  rw [h1, hidden_eq hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha := List.mem_toFinset.1 ha
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨h2, h3⟩ := recorded_eq hx hb h0 a
  by_cases hf : freshAt x a = true
  · rw [ite_eq_left hf, ite_eq_left hf, ← pow_add, h2, poolOf_length hd]
    congr 1; omega
  · rw [ite_eq_right hf, ite_eq_right hf, mul_one]
    have : readers c x a = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun b hb => hf ?_
      obtain ⟨h4, -, h5⟩ := Finset.mem_filter.1 hb
      rw [← h5]; exact birth_fresh hx (List.mem_toFinset.1 h4)
    rw [this]; simp

theorem full_mass (hx : H22.Whole c P m x) (hb : x.2.2.2 = false) (h0 : [0] ∈ callers c) :
    H22.fullMass c P m x = P1302.ringMass P (P1302.centralRuns x) *
      ∏ s : Bool, ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c x a) := by
  have hn : (callers c).Nodup := List.nodup_dedup _
  have h1 : ((chartCode c x P m).2.map fun q => (q.map callerMass).getD 1).prod =
      ∏ a ∈ (callers c).toFinset, callerMass (theCode c x P m a) := by
    have h : (chartCode c x P m).2 = (callers c).map (codeAt c x P m) := rfl
    rw [h, List.map_map, ← List.prod_toFinset _ hn]
    refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨d, hd⟩ := caller_some hx (List.mem_toFinset.1 ha)
    simp only [Function.comp, theCode, codeAt, hd, Option.map_some, Option.getD_some]
  have h2 : ∏ s : Bool, ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c x a) =
      ∏ a ∈ (callers c).toFinset, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c x a) :=
    Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := sideOf) (fun _ _ => Finset.mem_univ _) _
  have h3 : ∀ a ∈ (callers c).toFinset, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c x a) =
      ((if (theCode c x P m a).source.isSome then ((theCode c x P m a).size : ℝ≥0∞)⁻¹ else 1) * bodyMass (theCode c x P m a)) *
        if freshAt x a = true then (rim c P m x a)⁻¹ ^ (poolOf c x a).length else 1 := by
    intro a ha
    have := source_some hx (List.mem_toFinset.1 ha)
    unfold nodeMass rim
    simp only [this]
  rw [h2, Finset.prod_congr rfl h3, Finset.prod_mul_distrib, ← lists_mass hx hb h0, H22.fullMass, P1302.chartMass, h1,
    Finset.prod_congr rfl fun a _ => callerMass_eq (theCode c x P m a)]
  simp only [Finset.prod_mul_distrib]
  change P1302.ringMass P (P1302.centralRuns x) * _ * _ = _
  ring

end CriticalFK.P1920
