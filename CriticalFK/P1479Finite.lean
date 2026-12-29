import CriticalFK.P1377Plan
import CriticalFK.P1374Cells
import CriticalFK.P1376
import CriticalFK.P1378Ring

/-! P1479: finite part. A slot which is first in the list of a caller is the target of its trace and stays on the rim of every survivor; the
old rim, its list and the eligible slots pass unchanged through the detached disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1479
open I01 S08 S48

variable {x : PalmSample} {A : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- State and event of a step. -/
theorem state_before (hc : finiteCaller x A = some c) {i : ℕ} {e} (he : (requestTrace x A)[i]? = some e) :
    ∃ z, requestState x A i = some z ∧ IsPeelEvent x.2.1 z e ∧ P872.Exact z.disk ∧ requestState x A (i + 1) = some e.after := by
  have ht : requestTrace x A = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have h2 : requestState x A (i + 1) = some e.after := by
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [← ht, he]; rfl
  obtain ⟨z, hz⟩ : ∃ z, requestState x A i = some z := by
    cases i with
    | zero =>
      refine ⟨⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩, ?_⟩
      simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, ite_true]
    | succ i =>
      have hl := (List.getElem?_eq_some_iff.1 he).1
      refine ⟨((requestTrace x A)[i]'(by omega)).after, ?_⟩
      simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← ht, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨h1, h3⟩ := P872.request_step hz he
  exact ⟨z, hz, h1, h3, h2⟩

/-- **The target stays on the rim of every survivor.** -/
theorem target_stays (hc : finiteCaller x A = some c) {t : ℕ} (ht : c.target x.2.1 = some t) (hb : t ∈ c.disk.boundary) :
    ∀ (i : ℕ) z, requestState x A i = some z → z.frame.target = t ∧ t ∈ z.disk.boundary := by
  intro i
  induction i with
  | zero =>
    intro z hz
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at hz
    subst hz
    refine ⟨?_, hb⟩
    have hl := List.idxOf_lt_length_iff.2 hb
    simp only [ht, Option.getD_some]
    rw [P656.frameAt_target _ hl, List.getElem?_idxOf hb]; rfl
  | succ i ih =>
    intro w hw
    have hw' := hw
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hw
    have he' : (requestTrace x A)[i]? = some e := by simpa [requestTrace, hc] using he
    obtain ⟨z, h1, h2, -, -⟩ := state_before hc he'
    have h3 : e.after.frame.target = t := (P656.applySlot_target h2.2.2.1).trans (ih z h1).1
    refine ⟨h3, ?_⟩
    obtain ⟨-, -, m, hm⟩ := h2.2.1
    have h4 : e.after.frame.target ∈ e.after.frame.slots.reverse := by simp [SlotFrame.slots]
    rw [hm, h3] at h4
    exact List.mem_rotate.1 h4

/-- The edge of a slot lies in every disk with this slot. -/
theorem edge_sub {k : ℕ} {y : FiniteSample k} (d : FanCaller (ST1.representative y.1.1)) {n t : ℕ} (ht : d.targetAt y n = some t)
    {D : EmbeddedDisk (ST1.representative y.1.1)} (hD : t ∈ D.boundary) : P1377.targetEdge y d n ⊆ D.cell := by
  intro q hq
  simp only [P1377.targetEdge, mem_iUnion] at hq
  obtain ⟨t', h1, a, h2, hq⟩ := hq
  obtain rfl := Option.some.inj (ht.symm.trans h1)
  obtain ⟨i, -, b, -, hb⟩ := (P656.boundary_mem D).1 hD
  rw [P656.sideNumber_injective (h2.trans hb.symm)] at hq
  exact P872.mem_edge b hq

theorem edge_nonempty {k : ℕ} {y : FiniteSample k} (d : FanCaller (ST1.representative y.1.1)) {n t : ℕ} (ht : d.targetAt y n = some t)
    (hD : t ∈ d.disk.boundary) : (P1377.targetEdge y d n).Nonempty := by
  obtain ⟨i, -, b, -, hb⟩ := (P656.boundary_mem d.disk).1 hD
  refine ⟨sideOrigin _ (d.disk.dart b), ?_⟩
  simp only [P1377.targetEdge, mem_iUnion]
  exact ⟨t, ht, b, hb, P506.sideOrigin_mem_trace _ _⟩

/-- The first entry on the rim is the target. -/
theorem target_first {k : ℕ} {y : FiniteSample k} (d : FanCaller (ST1.representative y.1.1)) {n t : ℕ} (ht : d.targetAt y n = some t)
    (h1 : t ∈ d.eligible) (h2 : t ≠ d.active) (h3 : ∀ i < n, ∀ u, d.targetAt y i = some u → u ∉ d.eligible) : d.target y = some t := by
  have hex : ∃ j, ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨n, t, ht, h1, h2⟩
  unfold FanCaller.target
  rw [dite_eq_left hex]
  have : Nat.find hex = n := by
    refine le_antisymm (Nat.find_min' hex ⟨t, ht, h1, h2⟩) (not_lt.1 fun h => ?_)
    obtain ⟨u, hu, hu', -⟩ := Nat.find_spec hex
    exact h3 _ h u hu hu'
  rw [this, ht]

/-- What a caller on the route keeps of the birth `c0`: list, rim, and the slot `t`. -/
structure Keeps (c0 d : FanCaller (ST1.representative x.2.1.1.1)) (t : ℕ) : Prop where
  pool : d.poolKey = c0.poolKey
  rim : d.originalRim = c0.originalRim
  sub : ∀ u ∈ d.eligible, u ∈ d.disk.boundary
  mem : t ∈ d.eligible

theorem Keeps.birth {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {pos : Bool} {t : ℕ} (ht : t ∈ D.boundary) :
    Keeps (freshCaller x.2.1 D pos) (freshCaller x.2.1 D pos) t := ⟨rfl, rfl, fun _ h => h, ht⟩

theorem Keeps.down {c0 d : FanCaller (ST1.representative x.2.1.1.1)} {t : ℕ} (h : Keeps c0 d t) {e}
    (hf : (detachedCaller x.2.1 d e).fresh = false) (ht : t ∈ (detachedCaller x.2.1 d e).disk.boundary) :
    Keeps c0 (detachedCaller x.2.1 d e) t ∧ (detachedCaller x.2.1 d e).sourceIndex = 0 := by
  rw [P505.detachedCaller_disk] at ht
  rcases P957.detached_shape x.2.1 d e with ⟨pos, h1⟩ | ⟨-, h1⟩
  · rw [h1] at hf; cases hf
  · rw [h1]
    refine ⟨⟨h.pool, h.rim, fun u hu => ?_, ?_⟩, rfl⟩
    · simpa using (List.mem_filter.1 hu).2
    · exact List.mem_filter.2 ⟨h.mem, by simpa using ht⟩

/-- The route of the slot `t`, with callers `k e` at the prefixes `e` of `l`. -/
theorem keeps_route {s : Bool} {a : List ℕ} {c0 : FanCaller (ST1.representative x.2.1.1.1)} {t : ℕ} (h0 : Keeps c0 c0 t)
    (hc0 : finiteCaller x (sideAddress s a) = some c0) : ∀ l : List ℕ,
    (∀ e i, e ++ [i] <+: l → ∃ d ev, finiteCaller x (sideAddress s (a ++ e)) = some d ∧
      finiteCaller x (sideAddress s (a ++ (e ++ [i]))) = some (detachedCaller x.2.1 d ev) ∧
      (detachedCaller x.2.1 d ev).fresh = false ∧
      ((detachedCaller x.2.1 d ev).targetAt x.2.1 = c0.targetAt x.2.1 → t ∈ (detachedCaller x.2.1 d ev).disk.boundary)) →
    ∀ d, finiteCaller x (sideAddress s (a ++ l)) = some d → Keeps c0 d t ∧ (l ≠ [] → d.sourceIndex = 0) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ d hd
    rw [List.append_nil, hc0] at hd
    cases hd
    exact ⟨h0, fun h => absurd rfl h⟩
  | append_singleton l i ih =>
    intro h d hd
    obtain ⟨d', ev, h1, h2, h3, h4⟩ := h l i List.prefix_rfl
    obtain ⟨k1, -⟩ := ih (fun e m hm => h e m (hm.trans (List.prefix_append _ _))) d' h1
    cases h2.symm.trans hd
    have hlist : (detachedCaller x.2.1 d' ev).poolKey = c0.poolKey ∧ (detachedCaller x.2.1 d' ev).originalRim = c0.originalRim := by
      rcases P957.detached_shape x.2.1 d' ev with ⟨pos, h1⟩ | ⟨-, h1⟩
      · rw [h1] at h3; cases h3
      · rw [h1]; exact ⟨k1.pool, k1.rim⟩
    have h5 := k1.down h3 (h4 (funext fun j => P1378.target_same hlist.1 hlist.2 j))
    exact ⟨h5.1, fun _ => h5.2⟩

/-- A slot of the rim with a positive place is not the active one. -/
theorem ne_active_old {d : FanCaller (ST1.representative x.2.1.1.1)} {t : ℕ} (h0 : d.sourceIndex = 0) (ht : t ∈ d.disk.boundary)
    (hp : 0 < d.disk.boundary.idxOf t) : t ≠ d.active := by
  intro h
  have hl := List.length_pos_of_mem ht
  unfold FanCaller.active at h
  rw [h0, List.getElem?_eq_getElem hl, Option.getD_some] at h
  have : d.disk.boundary.idxOf t = 0 := by
    rw [h]
    revert hl
    generalize d.disk.boundary = l
    intro hl
    cases l with
    | nil => simp at hl
    | cons u l => simp
  omega

/-- An entry of a birth which is not too near to the source is not the active slot. -/
theorem ne_active_birth {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {pos : Bool} (hD : Function.Injective D.dart) {n t : ℕ}
    (ht : (freshCaller x.2.1 D pos).targetAt x.2.1 n = some t)
    (h1 : targetSeed x.2.1.2 D.key n < 1) (h2 : 1 ≤ targetSeed x.2.1.2 D.key n * D.filling.1) :
    t ≠ (freshCaller x.2.1 D pos).active := by
  intro h
  set c := freshCaller x.2.1 D pos with hcd
  have hp : 0 < D.filling.1 := by
    by_contra hn
    have : D.filling.1 = 0 := by omega
    rw [this] at h2; norm_num at h2
  have hlen := P656.boundary_length D
  have hs : c.sourceIndex < D.filling.1 := by
    rcases (P656.fresh_valid (x := x.2.1) D hD pos).2.2 with h | h
    · exact h
    · have h : D.filling.1 = 0 := h
      omega
  have hrl : c.originalRim.length = D.filling.1 := by
    change (D.boundary.rotate _).length = _
    rw [List.length_rotate, hlen]
  have hnd : c.originalRim.Nodup := List.nodup_rotate.2 (P656.boundary_nodup D hD)
  rw [P957.targetAt_slot _ _ (by omega)] at ht
  have h3 : c.originalRim[0]? = some t := by
    change (D.boundary.rotate c.sourceIndex)[0]? = _
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega), h]
    unfold FanCaller.active
    change _ = some (D.boundary[c.sourceIndex]?.getD 0)
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have h4 := (hnd.getElem?_inj (by omega)).1 (h3.trans ht.symm)
  rw [hrl, P957.slot_eq hp] at h4
  have h5 : ⌊targetSeed x.2.1.2 c.poolKey n * D.filling.1⌋₊ < D.filling.1 := by
    refine (Nat.floor_lt (zero_le_one.trans h2)).2 ?_
    have : (0 : ℝ) < D.filling.1 := by exact_mod_cast hp
    exact mul_lt_of_lt_one_left this h1
  rw [Nat.mod_eq_of_lt h5] at h4
  have h6 : 1 ≤ ⌊targetSeed x.2.1.2 c.poolKey n * D.filling.1⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  omega

end CriticalFK.P1479
