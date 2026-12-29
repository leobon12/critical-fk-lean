import CriticalFK.P1921Marks
import CriticalFK.P1598Birth

/-! P1921: two whole charts with equal moves and equal shown entries of the lists choose the same entries. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1921
open I01 P1302 P1598 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Moves of a caller. -/
def moves (x : PalmSample) (a : S12.Address) (n : ℕ) : List S08.RawMove :=
  ((mosaicTrace x a).take n).map fun e => S08.forgetStep e.step

/-- A child which is cut off by a bridge. -/
def Kid (x : PalmSample) (b : S12.Address) : Prop := b ≠ [] ∧ b ≠ [0] ∧ ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1))
  (sd : F14.Side) (j : ℕ), childStep x b = some l ∧ (mosaicTrace x b.dropLast)[l]? = some e ∧ e.step = .bridge sd j

/-- Equal data of two charts. The step at which a FACE child is born is not among them: ring sums in free sweeps are not
in the key, so two face children of one caller could be exchanged. -/
structure Twin (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) : Prop where
  left : St c P m x
  right : St c P m y
  stop : ∀ a ∈ callers c, stopStep c x P m a = stopStep c y P m a
  moves : ∀ a ∈ callers c, moves x a (stopStep c x P m a) = moves y a (stopStep c y P m a)
  born : ∀ b ∈ callers c, Kid x b ∨ Kid y b → childStep x b = childStep y b
  pools : ∀ b ∈ callers c, H22.pool c x b = H22.pool c y b

theorem Twin.symm (T : Twin c P m x y) : Twin c P m y x :=
  ⟨T.right, T.left, fun a h => (T.stop a h).symm, fun a h => (T.moves a h).symm, fun b h h1 => (T.born b h h1.symm).symm,
    fun b h => (T.pools b h).symm⟩

theorem trace_eq {a : S12.Address} {d} (h : mosaicCaller x a = some d) : mosaicTrace x a = callerTrace x.2.1 d := by
  rw [mosaicTrace, h]; rfl

theorem birth_self (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {D b}
    (hd : mosaicCaller x a = some (freshCaller x.2.1 D b)) : poolBirth x a = a := by
  obtain ⟨h1, D', e, h2, h3, -⟩ := birth_data G.real ha hd
  exact (caller_unique G.real ha h1 hd h2 h3).symm

theorem birth_parent (G : St c P m x) {a a' : S12.Address} (ha : a ∈ callers c) (ha' : a' ∈ callers c) {d d'}
    (hd : mosaicCaller x a = some d) (hd' : mosaicCaller x a' = some d') (h : d.poolKey = d'.poolKey) : poolBirth x a = poolBirth x a' := by
  obtain ⟨h1, D, e, h2, h3, -⟩ := birth_data G.real ha hd
  obtain ⟨h1', D', e', h2', h3', -⟩ := birth_data G.real ha' hd'
  exact caller_unique G.real h1 h1' h2 h2' (h3.symm.trans (h.trans h3'))

/-- What a caller is: a birth, or a bridge child which keeps the list. -/
theorem kind (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    (∃ D b, d = freshCaller x.2.1 D b) ∨ ∃ (s l : ℕ) (d' : FanCaller (ST1.representative x.2.1.1.1))
      (e : PeelEvent (ST1.representative x.2.1.1.1)) (sd : F14.Side) (j : ℕ), a = child a.dropLast s ∧ a ≠ [] ∧ a ≠ [0] ∧
      a.dropLast ∈ callers c ∧ mosaicCaller x a.dropLast = some d' ∧
      childStep x a = some l ∧ (mosaicTrace x a.dropLast)[l]? = some e ∧ e.step = .bridge sd j ∧ l < stopStep c x P m a.dropLast ∧
      d = ⟨e.child, d'.poolKey, d'.originalRim, d'.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ ∧
      d = detachedCaller x.2.1 d' e := by
  by_cases h1 : a = []
  · subst h1
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  by_cases h2 : a = [0]
  · subst h2
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1596.child_exists (n := a.dropLast) (s := s) (by rw [← hs]; exact hd)
  rw [← hs] at h4
  have h7 := h6
  unfold detachedCaller at h7
  cases hst : e.step with
  | face => rw [hst] at h7; exact .inl ⟨_, _, h7⟩
  | bridge sd j =>
    rw [hst] at h7
    dsimp only at h7
    split_ifs at h7
    · exact .inl ⟨_, _, h7⟩
    · exact .inr ⟨s, l, d', e, sd, j, hs, h1, h2, P1596.drop_mem ha h1 h2, h3, h4, h5, hst,
        P1597.entered_lt (P1596.mem_entered.2 ⟨a, ha, ⟨h1, h2, rfl⟩, h4⟩), h7, h6⟩

theorem disk_inj {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : Function.Injective d.disk.dart :=
  (P1647.mosaic_valid hd).1

theorem kin_of (G : St c P m x) : ∀ (n : ℕ) {a : S12.Address}, a.length = n → a ∈ callers c → ∀ {d}, mosaicCaller x a = some d → Kin d := by
  intro n
  induction n with
  | zero =>
    intro a hl ha d hd
    rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨s, l, d', e, sd, j, -, h1, -⟩
    · exact kin_fresh _ (disk_inj hd) b
    · exact absurd (List.eq_nil_of_length_eq_zero hl) h1
  | succ n ih =>
    intro a hl ha d hd
    rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨s, l, d', e, sd, j, hs, h1, h2, h3, h4, h5, h6, h7, -, -, h9⟩
    · exact kin_fresh _ (disk_inj hd) b
    · have K := ih (by rw [List.length_dropLast]; omega) h3 h4
      have he : e ∈ callerTrace x.2.1 d' := by rw [← trace_eq h4]; exact List.mem_of_getElem? h6
      obtain ⟨z, hz, -⟩ := step_data h4 h6
      have h10 := kin_detached K he (P1648.old_child h4 hz h6 (P1648.old_run h4 K.old hz)) (by
        have := (child_at h4 h6).trans ((at_sub l).trans (st_sub h4 l))
        rwa [nameDarts_eq h4] at this)
      rw [h9]; exact h10

/-- The entry j of the list of the birth b, as a slot. -/
def ent (x : PalmSample) (b : S12.Address) (j : ℕ) : ℕ :=
  ((mosaicCaller x b).bind fun d => (d.targetAt x.2.1 j).map fun t => d.originalRim.idxOf t).getD 0

theorem ent_eq (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) :
    ent x (poolBirth x a) j = ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0 := by
  obtain ⟨-, D, e, h1, h2, h3⟩ := birth_data G.real ha hd
  have h4 : d.targetAt x.2.1 j = (freshCaller x.2.1 D e).targetAt x.2.1 j := by
    unfold FanCaller.targetAt; rw [h3, h2]; rfl
  rw [h4, h3, ent, h1]; rfl

theorem pool_some {b : S12.Address} (h : poolBirth x b = b) :
    H22.pool c x b = some (P1751.rimLen x b, (List.range (H22.poolLen c x b)).map (ent x b)) := by
  unfold H22.pool; rw [ite_eq_left h]; rfl

theorem birth_short (a : S12.Address) : (poolBirth x a).length ≤ a.length := by
  have h := congrArg List.length (birth_take x a)
  rw [List.length_take] at h; omega

theorem Twin.self (T : Twin c P m x y) {a : S12.Address} (ha : a ∈ callers c) (h : poolBirth x a = a) : poolBirth y a = a := by
  have h1 := T.pools a ha
  rw [pool_some h] at h1
  by_contra h2
  unfold H22.pool at h1
  rw [ite_eq_right h2] at h1
  cases h1

theorem Twin.len (T : Twin c P m x y) {a : S12.Address} (ha : a ∈ callers c) (h : poolBirth x a = a) :
    P1751.rimLen x a = P1751.rimLen y a ∧ H22.poolLen c x a = H22.poolLen c y a ∧
      ∀ j < H22.poolLen c x a, ent x a j = ent y a j := by
  have h1 := T.pools a ha
  rw [pool_some h, pool_some (T.self ha h), Option.some.injEq, Prod.mk.injEq] at h1
  have h2 := congrArg List.length h1.2
  rw [List.length_map, List.length_map, List.length_range, List.length_range] at h2
  refine ⟨h1.1, h2, fun j hj => ?_⟩
  have h3 := congrArg (fun l : List ℕ => l[j]?) h1.2
  simpa [List.getElem?_range hj, List.getElem?_range (h2 ▸ hj)] using h3

/-- **Births, and slots which are seen, agree.** -/
theorem Twin.rel (T : Twin c P m x y) : ∀ (n : ℕ) {a : S12.Address}, a.length = n → a ∈ callers c →
    ∀ {d d'}, mosaicCaller x a = some d → mosaicCaller y a = some d' → Rel d d' ∧ poolBirth x a = poolBirth y a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hl ha d d' hd hd'
    have hlt : ∀ {z : PalmSample} (_ : St c P m z) {v v'} (_ : mosaicCaller z a = some v) (_ : a ≠ []) (_ : a.dropLast ∈ callers c)
        (_ : mosaicCaller z a.dropLast = some v') (_ : v.poolKey = v'.poolKey), poolBirth z a ≠ a := by
      intro z G v v' h1 h2 h3 h4 h5 h6
      rw [birth_parent G ha h3 h1 h4 h5] at h6
      have h7 := birth_short (x := z) a.dropLast
      rw [h6, List.length_dropLast] at h7
      have := List.length_pos_of_ne_nil h2
      omega
    rcases kind T.left ha hd with ⟨D, b, rfl⟩ | ⟨s, l, v, e, sd, j, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    · have hb := birth_self T.left ha hd
      rcases kind T.right ha hd' with ⟨D', b', rfl⟩ | ⟨s, l, v, e, sd, j, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
      · refine ⟨rel_fresh (disk_inj hd) (disk_inj hd') ?_, hb.trans (T.self ha hb).symm⟩
        have := (T.len ha hb).1
        simpa only [P1751.rimLen, hd, hd', Option.map_some, Option.getD_some] using this
      · exact absurd (T.self ha hb) (hlt T.right hd' h1 h3 h4 (by rw [h9]))
    · have hb := hlt T.left hd h1 h3 h4 (by rw [h9])
      rcases kind T.right ha hd' with ⟨D', b', rfl⟩ | ⟨s', l', v', e', sd', j', -, -, -, -, h4', h5', h6', h7', h8', h9', -⟩
      · exact absurd (T.symm.self ha (birth_self T.right ha hd')) hb
      · have hll := T.born a ha (.inl ⟨h1, h2, l, e, sd, j, h5, h6, h7⟩)
        rw [h5, h5', Option.some.injEq] at hll
        subst hll
        obtain ⟨⟨g1, g2⟩, g3⟩ := ih a.dropLast.length (by
          rw [List.length_dropLast]; have := List.length_pos_of_ne_nil h1; omega) rfl h3 h4 h4'
        refine ⟨⟨by rw [h9, h9']; exact g1, fun p t t' ht ht' => ?_⟩, ?_⟩
        · have K := kin_of T.left _ rfl h3 h4
          have K' := kin_of T.right _ rfl h3 h4'
          rw [h9] at ht
          rw [h9'] at ht'
          have hm := T.moves _ h3
          unfold P1921.moves at hm
          rw [trace_eq h4, trace_eq h4', ← T.stop _ h3] at hm
          rw [trace_eq h4] at h6
          rw [trace_eq h4'] at h6'
          have ho : ∀ {k : ℕ} {z : FiniteSample k} {v : FanCaller (ST1.representative z.1.1)} {t p : ℕ}, Kin v →
              v.originalRim[p]? = some t → P799.OldBoundary [t] v.disk := by
            intro k z v t p K h b hb
            rw [List.mem_singleton] at hb
            exact K.old b (by rw [hb]; exact List.mem_of_getElem? h)
          have := child_marks K.valid K'.valid (ho K ht) (ho K' ht') (g2 p t t' ht ht') hm h6 h6' h8 h7
          rw [h9, h9']
          simpa only [rimOf, List.rotate_zero] using this
        · rw [birth_parent T.left ha h3 hd h4 (by rw [h9]), birth_parent T.right ha h3 hd' h4' (by rw [h9']), g3]

/-- Every entry is a slot of the rim. -/
theorem entry {d : FanCaller (ST1.representative x.2.1.1.1)} (K : Kin d) (h : 0 < d.originalRim.length) (j : ℕ) :
    ∃ t, d.targetAt x.2.1 j = some t ∧ d.originalRim[((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0]? = some t := by
  unfold FanCaller.targetAt cyclicSlot
  rw [dite_eq_left h]
  simp only [bind, Option.bind_some]
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ h)]
  refine ⟨_, rfl, ?_⟩
  simp only [Option.map_some, Option.getD_some, K.nodup.idxOf_getElem]
  exact List.getElem?_eq_getElem _

theorem Twin.index_some (T : Twin c P m x y) {a : S12.Address} (ha : a ∈ callers c) (hs : H22.Shows c a (poolBirth x a)) {j : ℕ}
    (h : targetPoolIndex x a = some j) : targetPoolIndex y a = some j := by
  obtain ⟨d, hd⟩ := T.left.caller ha
  obtain ⟨d', hd'⟩ := T.right.caller ha
  obtain ⟨⟨r1, r2⟩, hb⟩ := T.rel _ rfl ha hd hd'
  have K := kin_of T.left _ rfl ha hd
  have K' := kin_of T.right _ rfl ha hd'
  obtain ⟨hbc, D, b, hD, -⟩ := birth_data T.left.real ha hd
  have hbb := birth_self T.left hbc hD
  obtain ⟨-, hlen, hent⟩ := T.len hbc hbb
  have hj : j < H22.poolLen c x (poolBirth x a) := by
    refine Nat.lt_of_succ_le (le_foldr_max (List.mem_filterMap.2 ⟨a, ha, ?_⟩))
    rw [ite_eq_left ⟨rfl, hs⟩, h]; rfl
  unfold targetPoolIndex at h ⊢
  simp only [hd] at h
  simp only [hd']
  split_ifs at h with hex
  rw [Option.some.injEq] at h
  have hpos : 0 < d.originalRim.length := by
    obtain ⟨i, t, h1, -⟩ := hex
    unfold FanCaller.targetAt cyclicSlot at h1
    by_contra h0
    rw [dite_eq_right h0] at h1
    cases h1
  have key : ∀ i ≤ j, (∃ t, d.targetAt x.2.1 i = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) ↔
      ∃ t, d'.targetAt y.2.1 i = some t ∧ t ∈ d'.eligible ∧ t ≠ d'.active := by
    intro i hi
    obtain ⟨t, h1, h2⟩ := entry K hpos i
    obtain ⟨t', h1', h2'⟩ := entry K' (r1 ▸ hpos) i
    have h3 := hent i (by omega)
    rw [ent_eq T.left ha hd, hb, ent_eq T.right ha hd'] at h3
    rw [← h3] at h2'
    have h4 := r2 _ t t' h2 h2'
    have h5 := chosen K (List.mem_of_getElem? h2)
    have h6 := chosen K' (List.mem_of_getElem? h2')
    rw [h4, ← h6] at h5
    rw [h1, h1']
    simpa using h5
  have h0 := Nat.find_spec hex
  rw [h] at h0
  have hex' : ∃ j, ∃ t, d'.targetAt y.2.1 j = some t ∧ t ∈ d'.eligible ∧ t ≠ d'.active := ⟨j, (key j le_rfl).1 h0⟩
  rw [dite_eq_left hex', Option.some.injEq, Nat.find_eq_iff]
  refine ⟨(key j le_rfl).1 h0, fun i hi hn => ?_⟩
  exact Nat.find_min hex (h ▸ hi) ((key i hi.le).2 hn)

/-- **The same entry is chosen**, and it lies at the same slot of a rim of the same length. -/
theorem Twin.index (T : Twin c P m x y) {a : S12.Address} (ha : a ∈ callers c) (hs : H22.Shows c a (poolBirth x a)) :
    targetPoolIndex x a = targetPoolIndex y a := by
  obtain ⟨d, hd⟩ := T.left.caller ha
  obtain ⟨d', hd'⟩ := T.right.caller ha
  have hb := (T.rel _ rfl ha hd hd').2
  cases h : targetPoolIndex x a with
  | some j => exact (T.index_some ha hs h).symm
  | none =>
    cases h' : targetPoolIndex y a with
    | none => rfl
    | some j => rw [T.symm.index_some ha (hb ▸ hs) h'] at h; exact h.symm

theorem Twin.target (T : Twin c P m x y) {a : S12.Address} (ha : a ∈ callers c) (hr : readsTarget c a) {d d'}
    (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    ((targetIndex x.2.1 d).map fun j => (d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0)) =
    (targetIndex y.2.1 d').map fun j => (d'.originalRim.length, j, ((d'.targetAt y.2.1 j).map d'.originalRim.idxOf).getD 0) := by
  obtain ⟨r, hb⟩ := T.rel _ rfl ha hd hd'
  have hi := T.index ha (.inl hr)
  rw [index_eq hd, index_eq hd', ← hi]
  cases h : targetPoolIndex x a with
  | none => rfl
  | some j =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨r.1, ?_⟩
    obtain ⟨hbc, D, b, hD, -⟩ := birth_data T.left.real ha hd
    obtain ⟨-, -, hent⟩ := T.len hbc (birth_self T.left hbc hD)
    have hj : j < H22.poolLen c x (poolBirth x a) := by
      refine Nat.lt_of_succ_le (le_foldr_max (List.mem_filterMap.2 ⟨a, ha, ?_⟩))
      rw [ite_eq_left ⟨rfl, .inl hr⟩, h]; rfl
    rw [← ent_eq T.left ha hd, ← ent_eq T.right ha hd', ← hb]
    exact hent j hj

end CriticalFK.P1921
