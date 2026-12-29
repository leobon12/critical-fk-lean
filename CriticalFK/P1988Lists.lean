import CriticalFK.P1988Tape

/-! P1988: the lists of the new tape. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P1893 P1920 P1982 P564
open H22 (TakenBy)
open P1302 (callers childStep readsTarget setTape targetIndex)
open P1751 (rimLen)

variable (c : FiniteChartCode) (x : PalmSample) (A : List S12.Address) (T : S12.Address → ℕ)

/-- Beyond all numbers of targets. -/
def bound : ℕ := ((callers c).map fun a => (targetPoolIndex x a).getD 0 + 1).sum
def rimOf (b : S12.Address) : List ℕ := ((mosaicCaller x b).map (·.originalRim)).getD []
def kept (b : S12.Address) (i : ℕ) : ℕ :=
  if ∃ r, readsTarget c r ∧ poolBirth x r = b ∧ targetPoolIndex x r = some i then
    (rimOf x b).idxOf (((mosaicCaller x b).bind fun d => d.targetAt x.2.1 i).getD 0) else 0
def mine (b : S12.Address) : List S12.Address := A.filter fun a => poolBirth x a = b
def newList (b : S12.Address) : List ℕ := (List.range (bound c x)).map (kept c x b) ++ (mine x A b).map fun a => (rimOf x b).idxOf (T a)
def newLists (b : S12.Address) : Option (ℕ × List ℕ) := some (rimLen x b, newList c x A T b)

variable {c x A T}

theorem index_bound {a : S12.Address} (ha : a ∈ callers c) {i : ℕ} (h : targetPoolIndex x a = some i) : i < bound c x := by
  have := List.single_le_sum (l := (callers c).map fun a => (targetPoolIndex x a).getD 0 + 1) (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨a, ha, rfl⟩)
  rw [h] at this
  exact this

section draft
variable {P : ℝ} {m : MosaicMarks} (hx : Draft c P m x)
include hx

/-- The birth of a caller: same rim, same list. -/
theorem birth_of {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : ∃ D, mosaicCaller x (poolBirth x a) = some D ∧
    D.originalRim = d.originalRim ∧ (∀ i, D.targetAt x.2.1 i = d.targetAt x.2.1 i) := by
  obtain ⟨c', k1, k2⟩ := whole_code hx
  rw [← callers_congr k1] at ha
  obtain ⟨g1, D, u, g2, g3, g4⟩ := P1598.birth_data k2.1 ha hd
  refine ⟨_, g2, g4.symm, fun i => ?_⟩
  unfold FanCaller.targetAt
  rw [g4, g3]; rfl

theorem taken_iff {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (l : List ℕ) (i : ℕ) :
    TakenBy x (poolBirth x a) a l i ↔ (∃ v, l[i]? = some v ∧ ∃ t, d.originalRim[v]? = some t ∧ May x a t) ∧
      ∀ i' < i, ∀ v, l[i']? = some v → ¬ ∃ t, d.originalRim[v]? = some t ∧ May x a t := by
  obtain ⟨D, h1, h2, -⟩ := birth_of hx ha hd
  have : ∀ v : ℕ, (∃ d e t, mosaicCaller x (poolBirth x a) = some d ∧ mosaicCaller x a = some e ∧ d.originalRim[v]? = some t ∧
      t ∈ e.eligible ∧ t ≠ e.active) ↔ ∃ t, d.originalRim[v]? = some t ∧ May x a t := by
    intro v
    constructor
    · rintro ⟨D', e, t, g1, g2, g3, g4⟩
      cases h1.symm.trans g1
      exact ⟨t, h2 ▸ g3, e, g2, g4⟩
    · rintro ⟨t, g3, e, g2, g4⟩
      exact ⟨D, e, t, h1, g2, h2.symm ▸ g3, g4⟩
  unfold TakenBy
  simp only [this]

/-- Entries in front: a target of a reader of the same list, or the slot 0. -/
theorem kept_val {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (i : ℕ) {t : ℕ}
    (h : d.originalRim[kept c x (poolBirth x a) i]? = some t) : d.originalRim[0]? = some t ∨
      ∃ r, readsTarget c r ∧ poolBirth x r = poolBirth x a ∧ targetPoolIndex x r = some i ∧ d.targetAt x.2.1 i = some t := by
  unfold kept at h
  split_ifs at h with hr
  swap; · exact .inl h
  obtain ⟨r, h1, h2, h3⟩ := hr
  obtain ⟨D, g1, g2, g3⟩ := birth_of hx ha hd
  refine .inr ⟨r, h1, h2, h3, ?_⟩
  obtain ⟨e, he⟩ := caller_ex hx (reads_mem h1)
  obtain ⟨D', g1', g2', g3'⟩ := birth_of hx (reads_mem h1) he
  rw [h2] at g1'
  cases g1.symm.trans g1'
  obtain ⟨t', k1, k2⟩ := P1595.target_eq _ ((P1598.index_eq he).trans h3)
  rw [← g3', g3] at k1
  rw [rimOf, g1] at h
  simp only [Option.map_some, Option.getD_some, Option.bind_some, g3, k1, g2] at h
  rw [k1, ← h]
  exact (List.getElem?_idxOf (at_mem k1)).symm

theorem reader_kept {a : S12.Address} (ha : readsTarget c a) {d} (hd : mosaicCaller x a = some d) {i : ℕ} (hi : targetPoolIndex x a = some i) :
    d.originalRim[kept c x (poolBirth x a) i]? = d.target x.2.1 ∧ ∃ t, d.target x.2.1 = some t ∧ May x a t := by
  obtain ⟨D, g1, g2, g3⟩ := birth_of hx (reads_mem ha) hd
  obtain ⟨t', k1, k2⟩ := P1595.target_eq _ ((P1598.index_eq hd).trans hi)
  refine ⟨?_, t', k2, d, hd, P656.target_spec k2⟩
  unfold kept
  rw [ite_eq_left ⟨a, ha, rfl, hi⟩, rimOf, g1]
  simp only [Option.map_some, Option.getD_some, Option.bind_some, g3, k1, g2, k2]
  exact List.getElem?_idxOf (at_mem k1)

variable (hA : ∀ a ∈ A, a ∈ callers c ∧ ¬ readsTarget c a ∧ May x a (T a))

omit hx in
theorem may_rim {a : S12.Address} {d} (hd : mosaicCaller x a = some d) {t : ℕ} (h : May x a t) : t ∈ d.originalRim := by
  obtain ⟨d', h1, h2, -⟩ := h
  cases hd.symm.trans h1
  exact P1920.eligible_rim _ a rfl hd t h2

omit hx in
theorem get_front (b : S12.Address) {i : ℕ} (hi : i < bound c x) : (newList c x A T b)[i]? = some (kept c x b i) := by
  unfold newList
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_range hi]; rfl

omit hx in
theorem get_back (b : S12.Address) (i : ℕ) : (newList c x A T b)[bound c x + i]? = ((mine x A b)[i]?).map fun a => (rimOf x b).idxOf (T a) := by
  unfold newList
  rw [List.getElem?_append_right (by simp), List.getElem?_map]; simp

include hA

theorem new_fit : Fit c x (newLists c x A T) := by
  intro b hb hbb
  refine ⟨_, rfl, fun v hv => ?_, fun r hr hrb => ?_⟩
  · obtain ⟨d, hd⟩ := caller_ex hx hb
    have hlen : rimLen x b = d.originalRim.length := by rw [rimLen, hd]; rfl
    have hrim : rimOf x b = d.originalRim := by rw [rimOf, hd]; rfl
    have h0 : 0 < d.originalRim.length := by
      obtain ⟨c', k1, k2⟩ := whole_code hx
      have hb' := hb
      rw [← callers_congr k1] at hb'
      obtain ⟨-, D, u, g2, -, g4⟩ := P1598.birth_data k2.1 hb' hd
      have := rim_pos hx (by rwa [hbb]) g2
      rw [g4]
      change 0 < (D.boundary.rotate _).length
      rw [List.length_rotate, P656.boundary_length]; exact this
    rw [hlen]
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      by_cases hr : ∃ r, readsTarget c r ∧ poolBirth x r = b ∧ targetPoolIndex x r = some i
      · obtain ⟨r, h1, rfl, h3⟩ := hr
        obtain ⟨e, he⟩ := caller_ex hx (reads_mem h1)
        obtain ⟨h4, t, h5, -⟩ := reader_kept hx h1 he h3
        obtain ⟨D, g1, g2, -⟩ := birth_of hx (reads_mem h1) he
        cases hd.symm.trans g1
        rw [g2]
        exact (List.getElem?_eq_some_iff.1 (h4.trans h5)).1
      · rw [kept, ite_eq_right hr]; exact h0
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      obtain ⟨haA, hab⟩ := List.mem_filter.1 ha
      obtain rfl : poolBirth x a = b := by simpa using hab
      obtain ⟨h1, -, h3⟩ := hA a haA
      obtain ⟨e, he⟩ := caller_ex hx h1
      obtain ⟨D, g1, g2, -⟩ := birth_of hx h1 he
      cases hd.symm.trans g1
      rw [hrim]
      exact List.idxOf_lt_length_iff.2 (g2 ▸ may_rim he h3)
  · obtain ⟨d, hd⟩ := caller_ex hx (reads_mem hr)
    obtain ⟨i, hi⟩ := reader_index hx hr
    obtain ⟨h4, t, h5, h6⟩ := reader_kept hx hr hd hi
    subst hrb
    have hN := index_bound (reads_mem hr) hi
    refine ⟨i, (taken_iff hx (reads_mem hr) hd _ _).2 ⟨⟨_, get_front _ hN, t, h4.trans h5, h6⟩, fun i' hi' v hv => ?_⟩, hi, fun v hv d' hd' => ?_⟩
    · rw [get_front _ (hi'.trans hN)] at hv
      cases hv
      rintro ⟨t, k1, k2⟩
      rcases kept_val hx (reads_mem hr) hd i' k1 with k3 | ⟨-, -, -, -, k3⟩
      · exact source_not hx (reads_mem hr) hd k3 k2
      · rw [← P1598.index_eq hd] at hi
        unfold targetIndex at hi
        split_ifs at hi with hex
        obtain ⟨d', k4, k5⟩ := k2
        cases hd.symm.trans k4
        exact Nat.find_min hex (Option.some.inj hi ▸ hi') ⟨t, k3, k5⟩
    · rw [get_front _ hN] at hv
      cases hv
      cases hd.symm.trans hd'
      exact h4

theorem new_taken {a : S12.Address} (ha : a ∈ A) {d} (hd : mosaicCaller x a = some d) : ∃ i, TakenBy x (poolBirth x a) a (newList c x A T (poolBirth x a)) i ∧
    ∀ v, (newList c x A T (poolBirth x a))[i]? = some v → d.originalRim[v]? = some (T a) := by
  obtain ⟨h1, h2, h3⟩ := hA a ha
  have hm : a ∈ mine x A (poolBirth x a) := List.mem_filter.2 ⟨ha, by simp⟩
  have hk : (mine x A (poolBirth x a))[(mine x A (poolBirth x a)).idxOf a]? = some a := List.getElem?_idxOf hm
  obtain ⟨D, g1, g2, -⟩ := birth_of hx h1 hd
  have hrim : rimOf x (poolBirth x a) = d.originalRim := by rw [rimOf, g1]; exact g2
  have hv : (newList c x A T (poolBirth x a))[bound c x + (mine x A (poolBirth x a)).idxOf a]? = some (d.originalRim.idxOf (T a)) := by
    rw [get_back, hk, hrim]; rfl
  have hT : d.originalRim[d.originalRim.idxOf (T a)]? = some (T a) := List.getElem?_idxOf (may_rim hd h3)
  refine ⟨_, (taken_iff hx h1 hd _ _).2 ⟨⟨_, hv, _, hT, h3⟩, fun i' hi' v hv' => ?_⟩, fun v hv' => ?_⟩
  · rintro ⟨t, k1, k2⟩
    rcases Nat.lt_or_ge i' (bound c x) with hi | hi
    · rw [get_front _ hi] at hv'
      cases hv'
      rcases kept_val hx h1 hd i' k1 with k3 | ⟨r, r1, r2, r3, k3⟩
      · exact source_not hx h1 hd k3 k2
      · obtain ⟨e, he⟩ := caller_ex hx (reads_mem r1)
        obtain ⟨D', g1', g2', g3'⟩ := birth_of hx (reads_mem r1) he
        obtain ⟨D'', g1'', g2'', g3''⟩ := birth_of hx h1 hd
        rw [r2] at g1'
        cases g1''.symm.trans g1'
        obtain ⟨t', q1, q2⟩ := P1595.target_eq _ ((P1598.index_eq he).trans r3)
        rw [← g3', g3'', k3] at q1
        cases q1
        exact reader_not_loose hx h1 h2 r1 he q2 k2.elig
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hj : j < (mine x A (poolBirth x a)).idxOf a := by omega
      rw [get_back] at hv'
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hv'
      obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getElem? ha')
      have m2 : poolBirth x a' = poolBirth x a := by simpa using m2
      have hne : a' ≠ a := by
        rintro rfl
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 ha'
        have := List.not_of_lt_findIdx (p := (· == a')) (xs := mine x A (poolBirth x a')) hj
        simp [he] at this
      obtain ⟨q1, q2, q3⟩ := hA a' m1
      obtain ⟨e, he⟩ := caller_ex hx q1
      obtain ⟨D', g1', g2', -⟩ := birth_of hx q1 he
      rw [m2] at g1'
      cases g1.symm.trans g1'
      have h5 : d.originalRim[d.originalRim.idxOf (T a')]? = some (T a') := List.getElem?_idxOf (by rw [← g2, g2']; exact may_rim he q3)
      rw [hrim, h5] at k1
      cases k1
      exact loose_apart hx q1 q2 h1 h2 hne q3.elig k2.elig
  · rw [hv] at hv'
    cases hv'
    exact hT
end draft

/-- **The targets of some disks which are kept whole can be prescribed.** -/
theorem tape_ex {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (hx : Draft c P m x) {A : List S12.Address} {T : S12.Address → ℕ}
    (hA : ∀ a ∈ A, a ∈ callers c ∧ ¬ readsTarget c a ∧ May x a (T a)) :
    ∃ u, Retaped c P m x u ∧ ∀ a ∈ A, ∀ d, mosaicCaller x a = some d → P965.targetAt (setTape x u) a = d.disk.boundary.idxOf (T a) := by
  obtain ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ := x
  change Draft c P m (tapeAt M t (a, w)) at hx
  have F := new_fit hx hA
  have hkey : chartKey (tapeAt M t (a, w)) c.key.requests = c.key := by
    have := hx.2.1; rw [chartKey, ← this]
  have W : H22.Whole (codeAt c P m (tapeAt M t (a, w))) P m (tapeAt M t (a, w)) := ⟨⟨hx.1, rfl⟩, hx.2.2.1⟩
  have F' : Fit (codeAt c P m (tapeAt M t (a, w))) (tapeAt M t (a, w)) (newLists c (tapeAt M t (a, w)) A T) := F
  have S := fit_retape W F'
  refine ⟨_, retaped_of (c' := codeAt c P m (tapeAt M t (a, w))) hkey.symm S hx (fit_aimed W F' hx.2.2.2.2.2.2.1) (fit_inside F' hx.2.2.2.2.2.2.2), fun b hb d hd => ?_⟩
  obtain ⟨h1, -, h3⟩ := hA b hb
  obtain ⟨i, h4, h5⟩ := new_taken hx hA hb hd
  obtain ⟨l, h6, h7, -⟩ := fit_get W F' h1
  cases h6
  obtain ⟨-, v, h8, h9⟩ := first_new W h1 hd (G := newLists c (tapeAt M t (a, w)) A T) rfl h7 h4
  unfold P965.targetAt
  rw [show mosaicCaller (setTape (tapeAt M t (a, w)) _) b = _ from caller_eq S h1, hd]
  exact congrArg (fun o : Option ℕ => ((d.disk.boundary.idxOf (o.getD d.active) : ℕ) : ℤ)) (h9.trans (h5 v h8))

end CriticalFK.P1988
