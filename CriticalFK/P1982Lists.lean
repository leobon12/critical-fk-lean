import CriticalFK.P1982Tape

/-! P1982: the tape with the prescribed lists. The new entries stand in front of the old ones, so every caller which found a target finds one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1982
open I01 S03 S08 P656 P873 P1920 P1893
open H22 (Shows TakenBy)
open P1302 (callers entered readsTarget setTape childStep targetIndex)
open P1751 (rimLen)

/-- The list which belongs to the key K. -/
def listAt (c : FiniteChartCode) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) (K : List ℕ) : Option (ℕ × List ℕ) :=
  if h : ∃ b ∈ callers c, poolBirth x b = b ∧ ∃ d, mosaicCaller x b = some d ∧ d.poolKey = K then G h.choose else none

/-- The middles of the cells of the entries. -/
def vals (o : Option (ℕ × List ℕ)) : List ℝ := (o.map fun q => q.2.map fun v : ℕ => ((v : ℝ) + 1/2) / q.1).getD []

def newTape (c : FiniteChartCode) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Seeds := fun q =>
  if q.1 = 2 then ((vals (listAt c x G q.2.1))[q.2.2]?).getD (x.2.1.2 (2, q.2.1, q.2.2 - (vals (listAt c x G q.2.1)).length)) else x.2.1.2 q

theorem slot_mid {p v : ℕ} (h : v < p) : cyclicSlot p (((v : ℝ) + 1/2) / p) = some ⟨v, h⟩ := by
  have hp : 0 < p := by omega
  have hR : (0 : ℝ) < p := by exact_mod_cast hp
  unfold cyclicSlot
  rw [dite_eq_left hp]
  congr 2
  rw [div_mul_cancel₀ _ hR.ne', show ⌊(v : ℝ) + 1/2⌋₊ = v from (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩]
  exact Nat.mod_eq_of_lt h

theorem mid_inside {p v : ℕ} (h : v < p) : 0 < ((v : ℝ) + 1/2) / p ∧ ((v : ℝ) + 1/2) / p < 1 := by
  have hR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : (v : ℝ) + 1 ≤ p := by exact_mod_cast h
  exact ⟨by positivity, by rw [div_lt_one hR]; linarith⟩

theorem at_mem {k : ℕ} {z : FiniteSample k} {d : FanCaller (ST1.representative z.1.1)} {j t : ℕ} (h : d.targetAt z j = some t) :
    t ∈ d.originalRim := by
  obtain ⟨i, -, h2⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_of_getElem? h2

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {G : S12.Address → Option (ℕ × List ℕ)}

section
variable (W : H22.Whole c P m x)
include W

theorem list_of {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : listAt c x G d.poolKey = G (poolBirth x a) := by
  obtain ⟨h1, D, e, h2, h3, -⟩ := P1598.birth_data W.1 ha hd
  have hb : poolBirth x (poolBirth x a) = poolBirth x a := (birth_iff W h1).1 (freshAt_eq h2)
  have h : ∃ b ∈ callers c, poolBirth x b = b ∧ ∃ d', mosaicCaller x b = some d' ∧ d'.poolKey = d.poolKey := ⟨_, h1, hb, _, h2, h3.symm⟩
  unfold listAt
  rw [dite_eq_left h]
  obtain ⟨g1, g2, d', g3, g4⟩ := h.choose_spec
  obtain ⟨E, b', h5⟩ := fresh_form g3 ((freshAt_eq g3).symm.trans ((birth_iff W g1).2 g2))
  refine congrArg G (P1598.caller_unique W.1 g1 h1 g3 h2 ?_)
  rw [h5] at g4 ⊢
  exact g4.trans h3

theorem rim_of {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : ∃ d', mosaicCaller x (poolBirth x a) = some d' ∧
    d'.originalRim = d.originalRim ∧ rimLen x (poolBirth x a) = d.originalRim.length := by
  obtain ⟨-, D, e, h2, -, h4⟩ := P1598.birth_data W.1 ha hd
  exact ⟨_, h2, h4.symm, by rw [rimLen, h2, h4]; rfl⟩

section entries
variable {a : S12.Address} (ha : a ∈ callers c) {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x a = some d) {l : List ℕ}
  (hG : G (poolBirth x a) = some (rimLen x (poolBirth x a), l)) (hl : ∀ v ∈ l, v < rimLen x (poolBirth x a))
include ha hd hG

theorem vals_of : vals (listAt c x G d.poolKey) = l.map fun v : ℕ => ((v : ℝ) + 1/2) / d.originalRim.length := by
  obtain ⟨_, -, -, h⟩ := rim_of W ha hd
  rw [list_of W ha hd, hG, h]; rfl

theorem at_late (j : ℕ) : d.targetAt (setTape x (newTape c x G)).2.1 (l.length + j) = d.targetAt x.2.1 j := by
  have h : targetSeed (newTape c x G) d.poolKey (l.length + j) = targetSeed x.2.1.2 d.poolKey j := by
    unfold targetSeed newTape
    rw [ite_eq_left rfl]
    dsimp only
    rw [vals_of W ha hd hG, List.length_map, List.getElem?_eq_none (by simp), Nat.add_sub_cancel_left]; rfl
  exact congrArg (fun r : ℝ => (cyclicSlot d.originalRim.length r).bind fun i => d.originalRim[i.val]?) h

include hl
theorem at_new {j v : ℕ} (hj : l[j]? = some v) : d.targetAt (setTape x (newTape c x G)).2.1 j = d.originalRim[v]? := by
  obtain ⟨_, -, -, h⟩ := rim_of W ha hd
  have hv : v < d.originalRim.length := h ▸ hl v (List.mem_of_getElem? hj)
  have h : targetSeed (newTape c x G) d.poolKey j = ((v : ℝ) + 1/2) / d.originalRim.length := by
    unfold targetSeed newTape
    rw [ite_eq_left rfl]
    dsimp only
    rw [vals_of W ha hd hG, List.getElem?_map, hj]; rfl
  refine (congrArg (fun r : ℝ => (cyclicSlot d.originalRim.length r).bind fun i => d.originalRim[i.val]?) h).trans ?_
  rw [slot_mid hv]; rfl

/-- The first allowed entry of the new list. -/
theorem first_new {i : ℕ} (hi : TakenBy x (poolBirth x a) a l i) : targetIndex (setTape x (newTape c x G)).2.1 d = some i ∧
    ∃ v, l[i]? = some v ∧ d.target (setTape x (newTape c x G)).2.1 = d.originalRim[v]? := by
  obtain ⟨d', h1, h2, -⟩ := rim_of W ha hd
  obtain ⟨⟨v, hv, d1, e1, t, g1, g2, g3, g4, g5⟩, hmin⟩ := hi
  obtain rfl := Option.some.inj (h1.symm.trans g1)
  obtain rfl := Option.some.inj (hd.symm.trans g2)
  rw [h2] at g3
  have k1 := at_new W ha hd hG hl hv
  have hex : ∃ j, ∃ t, d.targetAt (setTape x (newTape c x G)).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨i, t, k1.trans g3, g4, g5⟩
  have hf : Nat.find hex = i := by
    refine (Nat.find_eq_iff hex).2 ⟨⟨t, k1.trans g3, g4, g5⟩, fun j hj => ?_⟩
    rintro ⟨s, h3, h4, h5⟩
    have hjl : j < l.length := hj.trans (List.getElem?_eq_some_iff.1 hv).1
    have h6 := List.getElem?_eq_getElem hjl
    refine hmin j hj _ h6 ⟨d', d, s, h1, hd, ?_, h4, h5⟩
    rw [h2]
    exact (at_new W ha hd hG hl h6).symm.trans h3
  have e1 : targetIndex (setTape x (newTape c x G)).2.1 d = some (Nat.find hex) := dite_eq_left hex
  have e2 : d.target (setTape x (newTape c x G)).2.1 = d.targetAt (setTape x (newTape c x G)).2.1 (Nat.find hex) := dite_eq_left hex
  rw [hf] at e1 e2
  exact ⟨e1, v, hv, e2.trans k1⟩
end entries

variable (L : ListsOk c x G)
include L

theorem lists_get {a : S12.Address} (ha : a ∈ callers c) : ∃ l, G (poolBirth x a) = some (rimLen x (poolBirth x a), l) ∧
    (∀ v ∈ l, v < rimLen x (poolBirth x a)) ∧ (Shows c a (poolBirth x a) → ∃ i, TakenBy x (poolBirth x a) a l i ∧
      (readsTarget c a → targetPoolIndex x a = some i ∧ ∀ q, H22.pool c x (poolBirth x a) = some q → l[i]? = q.2[i]?)) := by
  obtain ⟨d, hd⟩ := caller_some W ha
  obtain ⟨h1, D, e, h2, -⟩ := P1598.birth_data W.1 ha hd
  obtain ⟨l, g1, g2, g3, -⟩ := (L _ h1).2 ((birth_iff W h1).1 (freshAt_eq h2))
  exact ⟨l, g1, g2, g3 a ha rfl⟩

/-- A reader finds its old target at its old place. -/
theorem retape : Retape c P m x (newTape c x G) := by
  refine ⟨W, fun q hq => ite_eq_right hq, fun a hr d hd => ?_⟩
  have ha := reads_mem hr
  obtain ⟨l, h1, h2, h3⟩ := lists_get W L ha
  obtain ⟨i, h4, h5⟩ := h3 (.inl hr)
  obtain ⟨h6, h7⟩ := h5 hr
  obtain ⟨k1, v, k2, k3⟩ := first_new W ha hd h1 h2 h4
  have k4 : targetIndex x.2.1 d = some i := (P1598.index_eq hd).trans h6
  refine ⟨k1.trans k4.symm, k3.trans ?_⟩
  obtain ⟨t, g1, g2⟩ := P1595.target_eq _ k4
  obtain ⟨g3, D, e, g4, g5, g6⟩ := P1598.birth_data W.1 ha hd
  have hb := (birth_iff W g3).1 (freshAt_eq g4)
  have h8 := h7 _ (ite_eq_left hb)
  rw [k2, List.getElem?_map, List.getElem?_range (index_lt hr h6), g4] at h8
  have g7 : (freshCaller x.2.1 D e).targetAt x.2.1 i = some t := by
    rw [← g1]; unfold FanCaller.targetAt; rw [g6, g5]; rfl
  simp only [Option.map_some, Option.bind_some, g7, Option.getD_some, Option.some.injEq] at h8
  rw [g2, h8, ← g6]
  exact List.getElem?_idxOf (at_mem g1)

theorem inside_new (h : ∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1) (q : SeedKey) : 0 < newTape c x G q ∧ newTape c x G q < 1 := by
  unfold newTape
  split_ifs with hq
  · cases hv : (vals (listAt c x G q.2.1))[q.2.2]? with
    | none => exact h _
    | some r =>
      have hr := List.mem_of_getElem? hv
      unfold listAt at hr
      split_ifs at hr with hb
      · obtain ⟨g1, g2, -⟩ := hb.choose_spec
        obtain ⟨l, g3, g4, -⟩ := (L _ g1).2 g2
        rw [g3] at hr
        obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hr
        exact mid_inside (g4 v hv')
      · simp [vals] at hr
  · exact h _

theorem aimed_new (h : Aimed c x) : Aimed c (setTape x (newTape c x G)) := by
  intro a ha d hd hex
  have S := retape W L
  have hd' : mosaicCaller x a = some d := (caller_eq S ha).symm.trans hd
  obtain ⟨l, h1, -, -⟩ := lists_get W L ha
  have h3 := h a ha d hd' hex
  rw [← P1598.index_eq hd'] at h3
  rw [← P1598.index_eq hd]
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h3
  have h4 : ∃ j, ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
    by_contra hno
    rw [show targetIndex x.2.1 d = none from dite_eq_right hno] at hj; cases hj
  obtain ⟨j, t, h5, h6⟩ := h4
  have h7 : ∃ j, ∃ t, d.targetAt (setTape x (newTape c x G)).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active :=
    ⟨l.length + j, t, (at_late W ha hd' h1 j).trans h5, h6⟩
  exact Option.isSome_iff_exists.2 ⟨_, dite_eq_left h7⟩

theorem loose_target {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) {T : ℕ}
    (hT : ∀ q, G (poolBirth x a) = some q → Finds x (poolBirth x a) a q.2 T) : d.target (setTape x (newTape c x G)).2.1 = some T := by
  obtain ⟨l, h1, h2, -⟩ := lists_get W L ha
  obtain ⟨i, v, d', h3, h4, h5, h6⟩ := hT _ h1
  obtain ⟨-, v', k2, k3⟩ := first_new W ha hd h1 h2 h3
  obtain rfl := Option.some.inj (h4.symm.trans k2)
  obtain ⟨d1, g1, g2, -⟩ := rim_of W ha hd
  obtain rfl := Option.some.inj (h5.symm.trans g1)
  rw [k3, ← g2]; exact h6

theorem pool_new (hbit : x.2.2.2 = false) {b : S12.Address} (hb : b ∈ callers c) : H22.pool c (setTape x (newTape c x G)) b = G b := by
  have S := retape W L
  unfold H22.pool
  rw [birth_eq S hb]
  split_ifs with h
  swap
  · exact ((L b hb).1 h).symm
  obtain ⟨l, h1, h2, h3, h4⟩ := (L b hb).2 h
  obtain ⟨d, hd⟩ := caller_some W hb
  have hd' : mosaicCaller (setTape x (newTape c x G)) b = some d := (caller_eq S hb).trans hd
  have h1' : G (poolBirth x b) = some (rimLen x (poolBirth x b), l) := by rw [h]; exact h1
  have h2' : ∀ v ∈ l, v < rimLen x (poolBirth x b) := by rw [h]; exact h2
  have hidx : ∀ a ∈ callers c, poolBirth x a = b → ∀ i, TakenBy x b a l i → targetPoolIndex (setTape x (newTape c x G)) a = some i := by
    rintro a ha rfl i hi
    obtain ⟨e, he⟩ := caller_some W ha
    rw [← P1598.index_eq (x := setTape x (newTape c x G)) ((caller_eq S ha).trans he)]
    exact (first_new W ha he h1 h2 hi).1
  have hlen : H22.poolLen c (setTape x (newTape c x G)) b = l.length := by
    unfold H22.poolLen
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.1 (P1596.foldr_mem _ ((Nat.zero_le _).trans_lt hlt))
      split_ifs at he with hs
      rw [birth_eq S ha] at hs
      obtain ⟨i, hi, -⟩ := h3 a ha hs.1 hs.2
      rw [hidx a ha hs.1 i hi] at he
      obtain ⟨v, hv, -⟩ := hi.1
      have := (List.getElem?_eq_some_iff.1 hv).1
      simp only [Option.map_some, Option.some.injEq] at he
      omega
    · by_cases hl : l = []
      · rw [hl]; exact Nat.zero_le _
      · obtain ⟨a, ha, g1, g2, g3⟩ := h4 hl
        refine P1302.le_foldr_max (n := l.length) (List.mem_filterMap.2 ⟨a, ha, ?_⟩)
        rw [birth_eq S ha, ite_eq_left ⟨g1, g2⟩, hidx a ha g1 _ g3]
        have := List.length_pos_of_ne_nil hl
        exact congrArg some (show l.length - 1 + 1 = l.length by omega)
  have hnd : d.originalRim.Nodup := by
    obtain ⟨D, e, rfl⟩ := fresh_form hd ((freshAt_eq hd).symm.trans ((birth_iff W hb).2 h))
    exact List.nodup_rotate.2 (boundary_nodup _ (P1291.mosaic_good hbit hd).1.1)
  obtain ⟨_, -, -, hrim⟩ := rim_of W hb hd
  rw [h] at hrim
  rw [h1, hlen, hd']
  refine congrArg some (Prod.ext ?_ ?_)
  · change rimLen (setTape x (newTape c x G)) b = rimLen x b
    unfold P1751.rimLen
    rw [hd', hd]; rfl
  · refine List.ext_getElem? fun j => ?_
    dsimp only
    by_cases hj : j < l.length
    · have h6 := List.getElem?_eq_getElem hj
      have hv := h2 _ (List.getElem_mem hj)
      rw [hrim] at hv
      have h7 := (at_new W hb hd h1' h2' h6).trans (List.getElem?_eq_getElem hv)
      rw [List.getElem?_map, List.getElem?_range hj, h6]
      refine congrArg some ?_
      refine (congrArg (fun o : Option ℕ => (o.map fun t => d.originalRim.idxOf t).getD 0) h7).trans ?_
      exact hnd.idxOf_getElem _ _
    · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]

end
end CriticalFK.P1982
