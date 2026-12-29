import CriticalFK.P491RDisk

/-! P491: a ring of triangles at the root. Counting of bases; the links next to the outer and inner bases; the vertices
of the outer disk (pattern of `P487Ring`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 Function I01 S08 S48

/-- The number of bases of the colour `b` before `k`. -/
def ct (w : List Bool) (b : Bool) (k : ℕ) : ℕ := ((w.take k).filter (fun c => c == b)).length

theorem ct_zero (w : List Bool) (b : Bool) : ct w b 0 = 0 := by simp [ct]

theorem ct_succ {w : List Bool} (b : Bool) (i : Fin w.length) :
    ct w b (i.val + 1) = ct w b i.val + if w[i] = b then 1 else 0 := by
  unfold ct
  have : w.take (i.val + 1) = w.take i.val ++ [w[i.val]] := by simp
  rw [this, List.filter_append, List.length_append]
  congr 1
  change _ = if w[i.val] = b then 1 else 0
  cases w[i.val] <;> cases b <;> rfl

theorem ct_mono (w : List Bool) (b : Bool) {i j : ℕ} (h : i ≤ j) : ct w b i ≤ ct w b j :=
  (List.Sublist.filter _ (List.take_sublist_take_left h)).length_le

theorem ct_total (w : List Bool) : ct w true w.length = (w.filter id).length := by
  unfold ct; rw [List.take_length]; congr 2; funext b; cases b <;> rfl

/-- Every number below the total is the rank of a base. -/
theorem ct_surj {w : List Bool} {b : Bool} {c : ℕ} (h : c < ct w b w.length) :
    ∃ i : Fin w.length, w[i] = b ∧ ct w b i.val = c := by
  have hex : ∃ k, c < ct w b k := ⟨_, h⟩
  let k := Nat.find hex
  have hk : c < ct w b k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro h0; rw [h0, ct_zero] at hk; omega
  have hkl : k ≤ w.length := Nat.find_min' hex h
  have h1 : ct w b (k - 1) ≤ c := not_lt.1 (Nat.find_min hex (show k - 1 < k by omega))
  let i : Fin w.length := ⟨k - 1, by omega⟩
  have h2 := ct_succ b i
  have h3 : i.val + 1 = k := by simp only [i]; omega
  rw [h3] at h2
  split_ifs at h2 with h4
  · exact ⟨i, h4, by change ct w b (k-1) = c; have : ct w b i.val = ct w b (k-1) := rfl; omega⟩
  · have : ct w b i.val = ct w b (k-1) := rfl
    omega

section
variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}

theorem ring_base_true {i : Fin w.length} (h : w[i] = true) : faceBase D E w i =
    if ct w true i.val = 0 then some (.inl (.inr true)) else
      (boundaryDart E (ct w true i.val - 1)).map (Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
  unfold faceBase ct
  simp only [h, ite_true]

theorem ring_base_false {i : Fin w.length} (h : w[i] = false) : faceBase D E w i =
    (boundaryDart D ((k - ct w false i.val) % k)).map (Sum.inl ∘ Sum.inl ∘ Sum.inl) := by
  unfold faceBase ct
  simp only [h, Bool.false_eq_true, ite_false]

theorem base_cases (i : Fin w.length) (x : FaceDart D E w.length) (h : faceBase D E w i = some x) :
    (w[i] = true ∧ ct w true i.val = 0 ∧ x = .inl (.inr true)) ∨
    (w[i] = true ∧ ct w true i.val ≠ 0 ∧ ∃ a, boundaryDart E (ct w true i.val - 1) = some a ∧
      x = .inl (.inl (.inr a))) ∨ (w[i] = false ∧ ∃ a, Slot D a ∧ x = .inl (.inl (.inl a))) := by
  cases hi : w[i] with
  | true =>
    rw [ring_base_true hi] at h
    split_ifs at h with h0
    · exact .inl ⟨rfl, h0, (Option.some.inj h).symm⟩
    · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inl ⟨rfl, h0, a, ha, he.symm⟩)
  | false =>
    rw [ring_base_false hi] at h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
    exact .inr (.inr ⟨rfl, a, ⟨_, ha⟩, he.symm⟩)

theorem next_ring (i : Fin w.length) (b : Bool) : faceNext D E w (.inr (i, b)) =
    if b = w[i] then .inr (i, !b) else (faceBase D E w i).getD (.inr (i, b)) := rfl

theorem next_base {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool} (h : ∃ i, faceBase D E w i = some (.inl a)) :
    ∃ i, faceBase D E w i = some (.inl a) ∧ faceNext D E w (.inl a) = .inr (i, w[i]) :=
  ⟨h.choose, h.choose_spec, by simp only [faceNext]; rw [dite_eq_left h]⟩

theorem next_nobase {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool}
    (h : ¬ ∃ i, faceBase D E w i = some (.inl a)) : faceNext D E w (.inl a) = match a with
        | .inr false =>
          (if (w.filter id).length - 1 < q then (S03.boundaryDart E ((w.filter id).length-1)).map
              (Sum.inl ∘ Sum.inl ∘ Sum.inr) else none).getD (.inl (.inr false))
        | .inr true => .inl (.inr true)
        | .inl (.inl d) => .inl (.inl (.inl (S03.diskNext D d)))
        | .inl (.inr d) => if S03.boundaryDart E (q-1) = some d then .inl (.inr false)
            else .inl (.inl (.inr (S03.diskNext E d))) := by
  simp only [faceNext]; rw [dite_eq_right h]
  rcases a with (a | a) | (_ | _) <;> rfl

/-- The triangle of a ring base: two links, then the base again. -/
theorem base_triangle {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool} (h : ∃ i, faceBase D E w i = some (.inl a)) :
    ∃ i b, faceNext D E w (.inl a) = .inr (i, b) ∧ faceNext D E w (.inr (i, b)) = .inr (i, !b) ∧
      faceNext D E w (.inr (i, !b)) = .inl a := by
  obtain ⟨i, h1, h2⟩ := next_base h
  refine ⟨i, w[i], h2, by rw [next_ring, ite_eq_left rfl], ?_⟩
  rw [next_ring, ite_eq_right (by simp), h1]; rfl

/-- The standing assumptions on the word. -/
structure RW (D : Disk k) (E : Disk q) (w : List Bool) : Prop where
  pos : 0 < w.length
  first : w[0] = true
  inner : ct w false w.length = k
  outer : ct w true w.length ≤ q

theorem RW.ct_pos (H : RW D E w) {i : ℕ} (hi : 0 < i) : 0 < ct w true i := by
  have h := ct_succ true (⟨0, H.pos⟩ : Fin w.length)
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  rw [h1] at h
  have := ct_mono w true (show 0 + 1 ≤ i by omega)
  simp only [ite_true] at h; omega

theorem ct_lt {b : Bool} {i : Fin w.length} (h : w[i] = b) : ct w b i.val < ct w b w.length := by
  have h1 := ct_succ b i
  rw [h] at h1
  have := ct_mono w b (show i.val + 1 ≤ w.length from i.isLt)
  simp only [ite_true] at h1; omega

theorem RW.next_root (H : RW D E w) : ∃ a, boundaryDart E (ct w true w.length - 1) = some a ∧
    faceNext D E w (.inl (.inr false)) = .inl (.inl (.inr a)) := by
  have h0 := H.ct_pos H.pos
  have h1 := H.outer
  obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true w.length - 1)
  refine ⟨a, ha, ?_⟩
  rw [next_nobase]
  · simp only [← ct_total, show ct w true w.length - 1 < q by omega, ite_true, ha]; rfl
  · rintro ⟨i, hi⟩
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩ <;> cases h

theorem RW.next_flipRoot (H : RW D E w) : ∃ i : Fin w.length, w[i] = true ∧ ct w true i.val = 0 ∧
    faceNext D E w (.inl (.inr true)) = .inr (i, true) := by
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  obtain ⟨i, hi, hn⟩ := next_base (D := D) (E := E) (w := w) (a := .inr true) ⟨⟨0, H.pos⟩, by
    rw [ring_base_true h1]; exact ite_eq_left (by simp [ct])⟩
  rcases base_cases i _ hi with ⟨h2, h3, _⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩
  · exact ⟨i, h2, h3, by rw [hn, h2]⟩
  · cases h
  · cases h

theorem RW.next_outer (_ : RW D E w) (b : DiskDart E) :
    (∃ i : Fin w.length, w[i] = true ∧ ct w true i.val ≠ 0 ∧ boundaryDart E (ct w true i.val - 1) = some b ∧
      faceNext D E w (.inl (.inl (.inr b))) = .inr (i, true)) ∨
    ((¬ ∃ i, faceBase D E w i = some (.inl (.inl (.inr b)))) ∧
      faceNext D E w (.inl (.inl (.inr b))) = if boundaryDart E (q-1) = some b
        then .inl (.inr false) else .inl (.inl (.inr (diskNext E b)))) := by
  by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inr b)))
  · obtain ⟨i, hi, hn⟩ := next_base h
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨h2, h3, a, ha, h⟩ | ⟨_, a, _, h⟩
    · cases h
    · cases h; exact .inl ⟨i, h2, h3, ha, by rw [hn, h2]⟩
    · cases h
  · exact .inr ⟨h, next_nobase h⟩

/-- The bases on the outer disk: the first slots. -/
theorem RW.outer_base (_ : RW D E w) {m : ℕ} (hm : m + 1 < ct w true w.length) {a : DiskDart E}
    (ha : boundaryDart E m = some a) : ∃ i, faceBase D E w i = some (.inl (.inl (.inr a))) := by
  obtain ⟨i, h1, h2⟩ := ct_surj hm
  exact ⟨i, by rw [ring_base_true h1, h2, ite_eq_right (by omega), Nat.add_sub_cancel, ha]; rfl⟩

/-- The bases on the inner disk: all slots. -/
theorem RW.inner_base (H : RW D E w) {a : DiskDart D} (ha : Slot D a) :
    ∃ i, faceBase D E w i = some (.inl (.inl (.inl a))) := by
  obtain ⟨m, hm, ha⟩ := ha.lt
  obtain ⟨i, h1, h2⟩ := ct_surj (w := w) (b := false) (c := (k - m) % k)
    (by rw [H.inner]; exact Nat.mod_lt _ (by omega))
  refine ⟨i, ?_⟩
  have h3 : (k - (k - m) % k) % k = m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    · rw [Nat.mod_eq_of_lt (show k - m < k by omega), show k - (k - m) = m by omega, Nat.mod_eq_of_lt hm]
  rw [ring_base_false h1, h2, h3, ha]; rfl

/-- One turn at the outer end of a link. -/
theorem RW.turn_link (H : RW D E w) (i : Fin w.length) :
    (i.val + 1 = w.length ∧ faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inr true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = false ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inr (⟨i.val + 1, h⟩, true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = true ∧ ∃ a, boundaryDart E (ct w true (i.val + 1) - 1) = some a ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inl (.inr a))) := by
  rcases P160.next_cases i with h | ⟨h, h'⟩
  · have hl : i.val + 1 < w.length := h ▸ (cyclicNext i).isLt
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := Fin.ext h
    rw [e, next_ring]
    cases hw : w[(⟨i.val + 1, hl⟩ : Fin w.length)] with
    | false => exact .inr (.inl ⟨hl, hw, rfl⟩)
    | true =>
      have h0 : 0 < ct w true (i.val + 1) := H.ct_pos (Nat.succ_pos i.val)
      have h1 : ct w true (i.val + 1) < ct w true w.length := ct_lt hw
      have h2 := H.outer
      obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true (i.val + 1) - 1)
      refine .inr (.inr ⟨hl, hw, a, ha, ?_⟩)
      rw [ite_eq_right (by simp), ring_base_true hw]
      change (if ct w true (i.val + 1) = 0 then _ else
        (boundaryDart E (ct w true (i.val + 1) - 1)).map _).getD _ = _
      rw [ite_eq_right (by omega), ha]; rfl
  · refine .inl ⟨h', ?_⟩
    have e : cyclicNext i = ⟨0, H.pos⟩ := Fin.ext h
    have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
    rw [e, next_ring, h1, ite_eq_right (by simp), ring_base_true h1, ite_eq_left (by simp [ct])]
    rfl

section inv
variable {β : Type*} (s : FaceDart D E w.length → β)

theorem link_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) :
    ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
      ∀ a, boundaryDart E (ct w true (i.val + 1) - 1) = some a →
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
      have h3 := ct_succ true (⟨i.val + 1, hl⟩ : Fin w.length)
      have h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := h1
      rw [h1] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      simp only [h3]; exact ha
    · rw [← hs (.inr (i, true))]
      change s (faceNext D E w (.inr (cyclicNext i, false))) = _
      rw [hb] at ha; cases ha
      rw [h2]

theorem link_inv' (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (i : Fin w.length) {a : DiskDart E} (ha : boundaryDart E (ct w true (i.val + 1) - 1) = some a) :
    s (.inr (i, true)) = s (.inl (.inl (.inr a))) :=
  link_inv s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega) a ha

theorem root_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    {a : DiskDart E} (ha : boundaryDart E 0 = some a) : s (.inl (.inl (.inr a))) = s (.inl (.inr false)) := by
  obtain ⟨i, h1, h2, h3⟩ := H.next_flipRoot
  rw [← hs (.inl (.inr false))]
  change _ = s (faceNext D E w (.inl (.inr true)))
  rw [h3]
  refine (link_inv' s H hs i ?_).symm
  rw [ct_succ, h1, h2]; exact ha

theorem outer_inv (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (a : DiskDart E) : s (.inl (.inl (.inr (diskNext E (diskFlip E a))))) = s (.inl (.inl (.inr a))) := by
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
      have hq : 0 < q := by have := H.outer; have := H.ct_pos H.pos; omega
      rw [show q - 1 + 1 = 0 + q by omega, P160.boundary_period] at h5
      exact root_inv s H hs h5
    · rfl
end inv

theorem RW.iter (H : RW D E w) {i : ℕ} (hi : ct w true w.length - 1 + i < q) :
    ∀ {a}, boundaryDart E (ct w true w.length - 1 + i) = some a →
      (faceNext D E w)^[i + 1] (.inl (.inr false)) = .inl (.inl (.inr a)) := by
  induction i with
  | zero =>
    intro a h
    obtain ⟨b, hb, h1⟩ := H.next_root
    rw [Nat.add_zero, hb] at h; cases h
    exact h1
  | succ i ih =>
    intro a h
    obtain ⟨a', h'⟩ := bd_exists E (by omega) (ct w true w.length - 1 + i)
    rw [iterate_succ_apply', ih (by omega) h']
    rcases H.next_outer a' with ⟨j, h1, h2, h3, h4⟩ | ⟨_, h4⟩
    · have h5 := ct_lt h1
      have := bd_inj E (by omega) (by omega) (h3.trans h'.symm)
      omega
    · rw [h4, ite_eq_right]
      · have := bd_next E h'
        rw [show ct w true w.length - 1 + (i + 1) = ct w true w.length - 1 + i + 1 by omega, this] at h
        cases h; rfl
      · intro h2
        have := bd_inj E (by omega) (by omega) (h2.trans h'.symm)
        omega
end
end CriticalFK.P491.R
