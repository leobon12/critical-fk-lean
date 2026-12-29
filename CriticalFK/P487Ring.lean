import CriticalFK.P487Disk

/-! The vertices of a map whose root triangle lies in a ring of triangles: those of the outer
disk stay unchanged. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 P160

theorem ring_bv_mod {p : ℕ} (D : Disk p) {i j : ℕ} (h : i % p = j % p) :
    boundaryVertex D i = boundaryVertex D j := by
  rw [← bd_equal, P182.boundaryEqual_mod, h, bd_equal]

/-- The number of outer bases before `k`. -/
def ct (w : List Bool) (k : ℕ) : ℕ := ((w.take k).filter (fun b => b == true)).length

theorem ct_succ {w : List Bool} (i : Fin w.length) :
    ct w (i.val + 1) = ct w i.val + if w[i] = true then 1 else 0 := by
  unfold ct
  have : w.take (i.val + 1) = w.take i.val ++ [w[i.val]] := by simp
  rw [this, List.filter_append, List.length_append]
  congr 1
  change _ = if w[i.val] = true then 1 else 0
  cases w[i.val] <;> rfl

theorem ct_mono (w : List Bool) {i j : ℕ} (h : i ≤ j) : ct w i ≤ ct w j :=
  (List.Sublist.filter _ (List.take_sublist_take_left h)).length_le

theorem ct_total (w : List Bool) : ct w w.length = (w.filter id).length := by
  unfold ct; rw [List.take_length]; congr 2; funext b; cases b <;> rfl

section
variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}

theorem ring_base_true {i : Fin w.length} (h : w[i] = true) : faceBase D E w i =
    if ct w i.val = 0 then some (.inl (.inr true)) else
      (boundaryDart E (ct w i.val - 1)).map (Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
  unfold faceBase ct
  simp only [h, ite_true]

theorem ring_base_false {i : Fin w.length} (h : w[i] = false) : ∃ r, faceBase D E w i =
    (boundaryDart D r).map (Sum.inl ∘ Sum.inl ∘ Sum.inl) := by
  unfold faceBase
  simp only [h, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

theorem base_cases (i : Fin w.length) (x : FaceDart D E w.length)
    (h : faceBase D E w i = some x) :
    (w[i] = true ∧ ct w i.val = 0 ∧ x = .inl (.inr true)) ∨
    (w[i] = true ∧ ct w i.val ≠ 0 ∧ ∃ a, boundaryDart E (ct w i.val - 1) = some a ∧
      x = .inl (.inl (.inr a))) ∨ (w[i] = false ∧ ∃ a, x = .inl (.inl (.inl a))) := by
  cases hi : w[i] with
  | true =>
    rw [ring_base_true hi] at h
    split_ifs at h with h0
    · exact .inl ⟨rfl, h0, (Option.some.inj h).symm⟩
    · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inl ⟨rfl, h0, a, ha, he.symm⟩)
  | false =>
    obtain ⟨r, hr⟩ := ring_base_false (D := D) (E := E) hi
    rw [hr] at h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
    exact .inr (.inr ⟨rfl, a, he.symm⟩)

theorem next_ring (i : Fin w.length) (b : Bool) : faceNext D E w (.inr (i, b)) =
    if b = w[i] then .inr (i, !b) else (faceBase D E w i).getD (.inr (i, b)) := rfl

theorem next_base {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool}
    (h : ∃ i, faceBase D E w i = some (.inl a)) :
    ∃ i, faceBase D E w i = some (.inl a) ∧ faceNext D E w (.inl a) = .inr (i, w[i]) :=
  ⟨h.choose, h.choose_spec, by simp only [faceNext]; rw [dite_eq_left h]⟩

theorem next_nobase {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool}
    (h : ¬ ∃ i, faceBase D E w i = some (.inl a)) : faceNext D E w (.inl a) = match a with
        | .inr false =>
          (if (w.filter id).length - 1 < q then
            (S03.boundaryDart E ((w.filter id).length-1)).map
              (Sum.inl ∘ Sum.inl ∘ Sum.inr) else none).getD (.inl (.inr false))
        | .inr true => .inl (.inr true)
        | .inl (.inl d) => .inl (.inl (.inl (S03.diskNext D d)))
        | .inl (.inr d) => if S03.boundaryDart E (q-1) = some d then .inl (.inr false)
            else .inl (.inl (.inr (S03.diskNext E d))) := by
  simp only [faceNext]; rw [dite_eq_right h]
  rcases a with (a | a) | (_ | _) <;> rfl

/-- The standing assumptions on the word: the first base is an outer one, the inner disk is
a point only if there is no inner base, and the outer disk is large enough. -/
structure RW (D : Disk k) (E : Disk q) (w : List Bool) : Prop where
  pos : 0 < w.length
  first : w[0] = true
  inner : ∀ i : Fin w.length, w[i] = false → 0 < k
  outer : ct w w.length ≤ q

theorem RW.ct_pos (H : RW D E w) {i : ℕ} (hi : 0 < i) : 0 < ct w i := by
  have h := ct_succ (⟨0, H.pos⟩ : Fin w.length)
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  rw [h1] at h
  have := ct_mono w (show 0 + 1 ≤ i by omega)
  simp only [ite_true] at h; omega

theorem ct_lt {i : Fin w.length} (h : w[i] = true) : ct w i.val < ct w w.length := by
  have h1 := ct_succ i
  rw [h] at h1
  have := ct_mono w (show i.val + 1 ≤ w.length from i.isLt)
  simp only [ite_true] at h1; omega

theorem RW.next_root (H : RW D E w) : ∃ a, boundaryDart E (ct w w.length - 1) = some a ∧
    faceNext D E w (.inl (.inr false)) = .inl (.inl (.inr a)) := by
  have h0 := H.ct_pos H.pos
  have h1 := H.outer
  obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w w.length - 1)
  refine ⟨a, ha, ?_⟩
  rw [next_nobase]
  · simp only [← ct_total, show ct w w.length - 1 < q by omega, ite_true, ha]; rfl
  · rintro ⟨i, hi⟩
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h⟩ <;> cases h

theorem RW.next_flipRoot (H : RW D E w) : ∃ i : Fin w.length, w[i] = true ∧ ct w i.val = 0 ∧
    faceNext D E w (.inl (.inr true)) = .inr (i, true) := by
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  obtain ⟨i, hi, hn⟩ := next_base (D := D) (E := E) (w := w) (a := .inr true) ⟨⟨0, H.pos⟩, by
    rw [ring_base_true h1]; exact ite_eq_left (by simp [ct])⟩
  rcases base_cases i _ hi with ⟨h2, h3, _⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h⟩
  · exact ⟨i, h2, h3, by rw [hn, h2]⟩
  · cases h
  · cases h

theorem RW.next_outer (_ : RW D E w) (b : DiskDart E) :
    (∃ i : Fin w.length, w[i] = true ∧ ct w i.val ≠ 0 ∧
      boundaryDart E (ct w i.val - 1) = some b ∧
      faceNext D E w (.inl (.inl (.inr b))) = .inr (i, true)) ∨
    ((¬ ∃ i, faceBase D E w i = some (.inl (.inl (.inr b)))) ∧
      faceNext D E w (.inl (.inl (.inr b))) = if boundaryDart E (q-1) = some b
        then .inl (.inr false) else .inl (.inl (.inr (diskNext E b)))) := by
  by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inr b)))
  · obtain ⟨i, hi, hn⟩ := next_base h
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨h2, h3, a, ha, h⟩ | ⟨_, a, h⟩
    · cases h
    · cases h; exact .inl ⟨i, h2, h3, ha, by rw [hn, h2]⟩
    · cases h
  · exact .inr ⟨h, next_nobase h⟩

/-- One turn at the outer end of a link. -/
theorem RW.turn_link (H : RW D E w) (i : Fin w.length) :
    (i.val + 1 = w.length ∧ faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inr true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = false ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inr (⟨i.val + 1, h⟩, true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = true ∧
      ∃ a, boundaryDart E (ct w (i.val + 1) - 1) = some a ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inl (.inr a))) := by
  rcases next_cases i with h | ⟨h, h'⟩
  · have hl : i.val + 1 < w.length := h ▸ (cyclicNext i).isLt
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := Fin.ext h
    rw [e, next_ring]
    cases hw : w[(⟨i.val + 1, hl⟩ : Fin w.length)] with
    | false => exact .inr (.inl ⟨hl, hw, rfl⟩)
    | true =>
      have h0 : 0 < ct w (i.val + 1) := H.ct_pos (Nat.succ_pos i.val)
      have h1 : ct w (i.val + 1) < ct w w.length := ct_lt hw
      have h2 := H.outer
      obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w (i.val + 1) - 1)
      refine .inr (.inr ⟨hl, hw, a, ha, ?_⟩)
      rw [ite_eq_right (by simp), ring_base_true hw]
      change (if ct w (i.val + 1) = 0 then _ else
        (boundaryDart E (ct w (i.val + 1) - 1)).map _).getD _ = _
      rw [ite_eq_right (by omega), ha]; rfl
  · refine .inl ⟨h', ?_⟩
    have e : cyclicNext i = ⟨0, H.pos⟩ := Fin.ext h
    have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
    rw [e, next_ring, h1, ite_eq_right (by simp), ring_base_true h1, ite_eq_left (by simp [ct])]
    rfl

variable (D E w) in
def oLabel : FaceDart D E w.length → Option (FillingVertex ⟨q, E⟩)
  | .inl (.inl (.inl _)) => none
  | .inl (.inl (.inr a)) => some (diskVertex E a)
  | .inl (.inr true) => some (boundaryVertex E (ct w w.length - 1))
  | .inl (.inr false) => some (boundaryVertex E 0)
  | .inr (_, false) => none
  | .inr (i, true) => some (boundaryVertex E (ct w (i.val + 1) - 1))

theorem oLabel_turn (H : RW D E w) (x : FaceDart D E w.length) :
    oLabel D E w (faceNext D E w (faceFlip D E x)) = oLabel D E w x := by
  rcases x with ((a | a) | (_ | _)) | ⟨i, (_ | _)⟩
  · change oLabel D E w (faceNext D E w (.inl (.inl (.inl (diskFlip D a))))) = none
    by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
    · obtain ⟨i, hi, hn⟩ := next_base h
      rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨h2, a, h⟩
      · cases h
      · cases h
      · rw [hn, h2]; rfl
    · rw [next_nobase h]; rfl
  · change oLabel D E w (faceNext D E w (.inl (.inl (.inr (diskFlip E a))))) =
      some (diskVertex E a)
    rcases H.next_outer (diskFlip E a) with ⟨i, h1, h2, h3, h4⟩ | ⟨_, h4⟩
    · rw [h4]
      change some _ = some _
      rw [ct_succ, h1, ite_eq_left rfl, ← vertex_step, bd_vertex E (bd_next E h3)]
      congr 2; omega
    · rw [h4]
      split_ifs with h
      · change some _ = some _
        have h5 := bd_next E h
        have hq : 0 < q := by
          have := H.outer; have := H.ct_pos H.pos; omega
        rw [show q - 1 + 1 = 0 + q by omega, boundary_period] at h5
        rw [← bd_vertex E h5, vertex_step]
      · exact congrArg some (vertex_step E a)
  · change oLabel D E w (faceNext D E w (.inl (.inr true))) = some _
    obtain ⟨i, h1, h2, h3⟩ := H.next_flipRoot
    rw [h3]
    change some _ = some _
    rw [ct_succ, h1, ite_eq_left rfl, h2]
  · change oLabel D E w (faceNext D E w (.inl (.inr false))) = some _
    obtain ⟨a, ha, h⟩ := H.next_root
    rw [h]
    exact congrArg some (bd_vertex E ha)
  · change oLabel D E w (faceNext D E w (.inr (cyclicPrev i, true))) = none
    rw [next_ring]
    split_ifs with h
    · rfl
    · have h1 : w[cyclicPrev i] = false := by
        cases h2 : w[cyclicPrev i] with
        | true => exact absurd h2.symm h
        | false => rfl
      obtain ⟨r, hr⟩ := ring_base_false (D := D) (E := E) h1
      obtain ⟨a, ha⟩ := bd_exists D (H.inner _ h1) r
      rw [hr, ha]; rfl
  · change oLabel D E w (faceNext D E w (.inr (cyclicNext i, false))) = some _
    rcases H.turn_link i with ⟨h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, a, ha, h2⟩
    · rw [h2, h1]; rfl
    · rw [h2]
      change some _ = some _
      have h3 := ct_succ (⟨i.val + 1, hl⟩ : Fin w.length)
      have h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := h1
      rw [h1] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      simp only [h3]
    · rw [h2]; exact congrArg some (bd_vertex E ha)

section inv
variable {β : Type} (s : FaceDart D E w.length → β)

theorem link_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) :
    ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
      ∀ a, boundaryDart E (ct w (i.val + 1) - 1) = some a →
      s (.inr (i, true)) = s (.inl (.inl (.inr a))) := by
  intro r
  induction r with
  | zero =>
    intro i hi a ha
    rcases H.turn_link i with ⟨h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, a, ha, h2⟩
    · rw [← hs (.inr (i, true))]
      change s (faceNext D E w (.inr (cyclicNext i, false))) = _
      rw [h2, ← hs (.inl (.inr true))]
      change s (faceNext D E w (.inl (.inr false))) = _
      obtain ⟨b, hb, h⟩ := H.next_root
      rw [h1, hb] at ha
      cases ha; rw [h]
    · omega
    · omega
  | succ r ih =>
    intro i hi a ha
    rcases H.turn_link i with ⟨h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, b, hb, h2⟩
    · omega
    · rw [← hs (.inr (i, true))]
      change s (faceNext D E w (.inr (cyclicNext i, false))) = _
      rw [h2]
      refine ih ⟨i.val + 1, hl⟩ (by simp only; omega) a ?_
      have h3 := ct_succ (⟨i.val + 1, hl⟩ : Fin w.length)
      have h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := h1
      rw [h1] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      simp only [h3]; exact ha
    · rw [← hs (.inr (i, true))]
      change s (faceNext D E w (.inr (cyclicNext i, false))) = _
      rw [hb] at ha; cases ha
      rw [h2]

theorem link_inv' (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (i : Fin w.length) {a : DiskDart E} (ha : boundaryDart E (ct w (i.val + 1) - 1) = some a) :
    s (.inr (i, true)) = s (.inl (.inl (.inr a))) :=
  link_inv s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega) a ha

theorem root_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    {a : DiskDart E} (ha : boundaryDart E 0 = some a) :
    s (.inl (.inl (.inr a))) = s (.inl (.inr false)) := by
  obtain ⟨i, h1, h2, h3⟩ := H.next_flipRoot
  rw [← hs (.inl (.inr false))]
  change _ = s (faceNext D E w (.inl (.inr true)))
  rw [h3]
  refine (link_inv' s H hs i ?_).symm
  rw [ct_succ, h1, h2]; exact ha

theorem outer_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (a : DiskDart E) : s (.inl (.inl (.inr (diskNext E (diskFlip E a))))) =
      s (.inl (.inl (.inr a))) := by
  rw [← hs (.inl (.inl (.inr a)))]
  change _ = s (faceNext D E w (.inl (.inl (.inr (diskFlip E a)))))
  rcases H.next_outer (diskFlip E a) with ⟨i, h1, h2, h3, h4⟩ | ⟨_, h4⟩
  · rw [h4]
    refine (link_inv' s H hs i ?_).symm
    rw [ct_succ, h1, ← bd_next E h3]
    congr 1; simp only [ite_true]; omega
  · rw [h4]
    split_ifs with h
    · have h5 := bd_next E h
      have hq : 0 < q := by
        have := H.outer; have := H.ct_pos H.pos; omega
      rw [show q - 1 + 1 = 0 + q by omega, boundary_period] at h5
      exact root_inv s H hs h5
    · rfl
end inv

theorem RW.iter (H : RW D E w) {i : ℕ} (hi : ct w w.length - 1 + i < q) :
    ∀ {a}, boundaryDart E (ct w w.length - 1 + i) = some a →
      (faceNext D E w)^[i + 1] (.inl (.inr false)) = .inl (.inl (.inr a)) := by
  induction i with
  | zero =>
    intro a h
    obtain ⟨b, hb, h1⟩ := H.next_root
    rw [Nat.add_zero, hb] at h; cases h
    exact h1
  | succ i ih =>
    intro a h
    obtain ⟨a', h'⟩ := bd_exists E (by omega) (ct w w.length - 1 + i)
    rw [iterate_succ_apply', ih (by omega) h']
    rcases H.next_outer a' with ⟨j, h1, h2, h3, h4⟩ | ⟨_, h4⟩
    · have h5 := ct_lt h1
      have := bd_inj E (by omega) (by omega) (h3.trans h'.symm)
      omega
    · rw [h4, ite_eq_right]
      · have := bd_next E h'
        rw [show ct w w.length - 1 + (i + 1) = ct w w.length - 1 + i + 1 by omega, this] at h
        cases h; rfl
      · intro h2
        have := bd_inj E (by omega) (by omega) (h2.trans h'.symm)
        omega
end
end CriticalFK.P487
