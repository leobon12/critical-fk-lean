import CriticalFK.P661Repair
import CriticalFK.P70Perimeters

/-! P661: the direction of the two root callers is the direction of the central loop: the outer flag of each side of the
cut lies on the ring, and all flags of the ring lie on the marked loop. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P661
open I01 S03 ST1

section ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (representative m.map) ≃ RingDart D E}

/-- `t` lies on the marked loop. -/
def OnLoop (m : MarkedLoop n) (t : Flag n) : Prop :=
  (interfaceGraph (representative m.map).1.val (representative m.map).2).connectedComponentMk t =
    (interfaceGraph (representative m.map).1.val (representative m.map).2).connectedComponentMk m.start

theorem onLoop_seam (t : Flag n) : OnLoop m (seam (representative m.map) t) ↔ OnLoop m t := by
  unfold OnLoop; rw [P70.seam_component]

theorem ring_flip (H : RingInOriginal m w D E e) {i : Fin (k + l)}
    (h : ∀ t, e (.inl t) = .inr (i, true) → OnLoop m t) (t : Flag n) (ht : e (.inl t) = .inr (cyclicNext i, false)) : OnLoop m t := by
  obtain ⟨u, hu⟩ := (H.2.2.1 (e.symm (.inr (i, true)))).2 (by rw [e.apply_symm_apply]; trivial)
  have hu' : e (.inl u) = .inr (i, true) := by rw [← hu, e.apply_symm_apply]
  have h1 := H.1 (.inl u)
  rw [hu'] at h1
  have h2 : (Sum.inl (across (representative m.map).1.val 1 u) : TutteSide (representative m.map)) = .inl t :=
    e.injective (h1.trans ht.symm)
  rw [← Sum.inl.inj h2]
  exact (P70.link_component _ u).trans (h u hu')

theorem ring_seam (H : RingInOriginal m w D E e) {i : Fin (k + l)} {t u : Flag n}
    (ht : e (.inl t) = .inr (i, w.val i)) (hu : e (.inl u) = .inr (i, !(w.val i))) : OnLoop m t ↔ OnLoop m u := by
  have h1 := H.2.1 (.inl t)
  rw [ht] at h1
  simp only [ringNext, ite_true] at h1
  have h2 := e.injective (h1.trans hu.symm)
  simp only [tutteNext] at h2
  split_ifs at h2 with h3
  rw [← Sum.inl.inj h2, onLoop_seam]

theorem ring_both (H : RingInOriginal m w D E e) {i : Fin (k + l)} {b : Bool}
    (h : ∀ t, e (.inl t) = .inr (i, b) → OnLoop m t) (b' : Bool) (t : Flag n) (ht : e (.inl t) = .inr (i, b')) : OnLoop m t := by
  by_cases hb : b' = b
  · exact h t (hb ▸ ht)
  obtain ⟨u, hu⟩ := (H.2.2.1 (e.symm (.inr (i, b)))).2 (by rw [e.apply_symm_apply]; trivial)
  have hu' : e (.inl u) = .inr (i, b) := by rw [← hu, e.apply_symm_apply]
  have h1 := h u hu'
  by_cases hw : b = w.val i
  · have h2 : b' = !(w.val i) := by rw [← hw]; cases b <;> cases b' <;> simp_all
    exact (ring_seam H (hw ▸ hu') (h2 ▸ ht)).1 h1
  · have h2 : b = !(w.val i) := by cases b <;> cases hh : w.val i <;> simp_all
    have h3 : b' = w.val i := by cases b <;> cases b' <;> simp_all
    exact (ring_seam H (h3 ▸ ht) (h2 ▸ hu')).2 h1

theorem ring_loop (H : RingInOriginal m w D E e) : ∀ (j : ℕ) (hj : j < k + l) (b : Bool) (t : Flag n),
    e (.inl t) = .inr (⟨j, hj⟩, b) → OnLoop m t
  | 0, hj => by
    obtain ⟨i, hi, hs⟩ := H.2.2.2
    have e0 : i = ⟨0, hj⟩ := Fin.ext hi
    refine ring_both H (b := true) fun t ht => ?_
    have : (Sum.inl t : TutteSide (representative m.map)) = .inl m.start := e.injective (by rw [ht, hs, e0])
    rw [Sum.inl.inj this]; rfl
  | j + 1, hj => by
    refine ring_both H (b := false) fun t ht => ?_
    refine ring_flip H (i := ⟨j, by omega⟩) (ring_loop H j (by omega) true) t ?_
    rw [ht]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hj).symm

/-- The dart of a disk which is a base of the ring has its outer flag on the loop. -/
theorem base_loop (H : RingInOriginal m w D E e) {a : DiskDart D ⊕ DiskDart E} {i : Fin (k + l)}
    (hi : ringBase w D E i = some (.inl a)) :
    OnLoop m (match e.symm (.inl a) with | .inl t => t | .inr q => triangleFlag (representative m.map) q) := by
  have hex : ∃ i, ringBase w D E i = some (.inl a) := ⟨i, hi⟩
  have h1 := H.2.1 (e.symm (.inl a))
  rw [e.apply_symm_apply] at h1
  have h2 : ringNext w D E (.inl a) = .inr (hex.choose, w.val hex.choose) := by
    simp only [ringNext, dite_eq_left hex]
  rw [h2] at h1
  split
  · rename_i t ht
    rw [ht] at h1
    simp only [tutteNext] at h1
    split_ifs at h1 with h3
    · exact (onLoop_seam t).1 (ring_loop H _ _ _ _ h1)
    · exfalso
      have := (H.2.2.1 (.inr (triangleOf (representative m.map) t))).2 (by rw [h1]; trivial)
      simp at this
  · rename_i q hq
    rw [hq] at h1
    exact ring_loop H _ _ _ _ h1

theorem first_letter {N : ℕ} (w : Fin N → Bool) (b : Bool) (h : ∃ i, w i = b) :
    ∃ i, w i = b ∧ (Finset.univ.filter fun j : Fin N => j.val < i.val ∧ w j = b).card = 0 := by
  have hex : ∃ x : ℕ, ∃ hx : x < N, w ⟨x, hx⟩ = b := by obtain ⟨i, hi⟩ := h; exact ⟨i.1, i.2, hi⟩
  obtain ⟨hx, h1⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hx⟩, h1, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j - ⟨h2, h3⟩
  exact Nat.find_min hex h2 ⟨j.2, h3⟩

theorem blue_base (w : RingWord k l) (D : Disk k) (E : Disk l) {a : DiskDart D} (ha : boundaryDart D 0 = some a) :
    ∃ i, ringBase w D E i = some (.inl (.inl a)) := by
  have hk : 0 < k := by
    rcases D with D | T
    · simp [boundaryDart] at ha
    · exact T.2.property.1
  have hc := w.property
  obtain ⟨i, hi, h0⟩ := first_letter w.val true (by
    by_contra hn
    push Not at hn
    rw [Finset.filter_eq_empty_iff.2 fun i _ => hn i, Finset.card_empty] at hc
    omega)
  refine ⟨i, ?_⟩
  have : wordRank w i true = 0 := h0
  simp [ringBase, hi, this, ha]

theorem red_base (w : RingWord k l) (D : Disk k) (E : Disk l) {a : DiskDart E} (ha : boundaryDart E 0 = some a) :
    ∃ i, ringBase w D E i = some (.inl (.inr a)) := by
  have hl : 0 < l := by
    rcases E with E | T
    · simp [boundaryDart] at ha
    · exact T.2.property.1
  have hc := w.property
  obtain ⟨i, hi, h0⟩ := first_letter w.val false (by
    by_contra hn
    have hn' : ∀ i, w.val i = true := fun i => by
      by_contra h; exact hn ⟨i, by simpa using h⟩
    rw [Finset.filter_true_of_mem fun i _ => hn' i, Finset.card_univ, Fintype.card_fin] at hc
    omega)
  refine ⟨i, ?_⟩
  have : wordRank w i false = 0 := h0
  simp [ringBase, hi, this, ha]

end ring

theorem direction_of_loop (x : PalmSample) {t : Flag (ST4.size x.1)} (h : OnLoop (markedLoop x) t) :
    physicalDirection x.2.1 t = physicalDirection x.2.1 x.2.2 := by
  unfold physicalDirection
  exact congrArg _ (physicalLoopKey_eq _ _ _ h)

/-- **Both root callers have the direction of the central loop.** -/
theorem root_direction {x : PalmSample} {s : Bool} {c} (hc : finiteCaller x (S48.sideAddress s []) = some c) :
    callerDirection x.2.1 c = physicalDirection x.2.1 x.2.2 := by
  cases hp : embeddedCut (markedLoop x) with
  | none => cases s <;> simp [finiteCaller, S48.sideAddress, hp] at hc
  | some p =>
    have h := hp
    unfold embeddedCut at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, -, h⟩ := h
    split_ifs at h with hex
    have hR := hex.choose_spec
    have hp' := Option.some.inj h
    cases s
    · have e1 : c = freshCaller x.2.1 p.1 true := by simpa [finiteCaller, S48.sideAddress, hp] using hc.symm
      rw [e1]
      change (true && _) = _
      rw [Bool.true_and]
      refine direction_of_loop x ?_
      change OnLoop (markedLoop x) p.1.outerFlag
      rw [← hp']
      unfold EmbeddedDisk.outerFlag
      split
      · rfl
      · rename_i a ha
        obtain ⟨i, hi⟩ := blue_base q.1 q.2.1 q.2.2 ha
        have hb := base_loop hR hi
        split
        · rename_i t ht
          have ht' : hex.choose.symm (Sum.inl (Sum.inl a)) = Sum.inl t := ht
          rw [ht'] at hb
          exact hb
        · rename_i t ht
          have ht' : hex.choose.symm (Sum.inl (Sum.inl a)) = Sum.inr t := ht
          rw [ht'] at hb
          exact hb
    · have e1 : c = freshCaller x.2.1 p.2 true := by
        simpa [finiteCaller, S48.sideAddress, hp, descendCaller] using hc.symm
      rw [e1]
      change (true && _) = _
      rw [Bool.true_and]
      refine direction_of_loop x ?_
      change OnLoop (markedLoop x) p.2.outerFlag
      rw [← hp']
      unfold EmbeddedDisk.outerFlag
      split
      · rfl
      · rename_i a ha
        obtain ⟨i, hi⟩ := red_base q.1 q.2.1 q.2.2 ha
        have hb := base_loop hR hi
        split
        · rename_i t ht
          have ht' : hex.choose.symm (Sum.inl (Sum.inr a)) = Sum.inl t := ht
          rw [ht'] at hb
          exact hb
        · rename_i t ht
          have ht' : hex.choose.symm (Sum.inl (Sum.inr a)) = Sum.inr t := ht
          rw [ht'] at hb
          exact hb

end CriticalFK.P661
