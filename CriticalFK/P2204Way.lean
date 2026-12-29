import CriticalFK.P2204Source

/-! P2204, part 7, one finite map: down the way to the consumer. `way_fill`: the slots between two common slots with equal weights are on all rims, at the places in between. `way_near`: two common slots which are close in the source are close
on all rims, if all sides of the callers above the consumer are long. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514 P1886
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

theorem alive_mother {s' : ℕ} (hc : ∃ d, mosaicCaller x (child a s') = some d) : Alive x a := by
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e0, c0, hc0, he0, -⟩ := birth_data hd
  exact ⟨⟨c0, hc0⟩, by have := (List.getElem?_eq_some_iff.1 he0).1; omega⟩

theorem not_consumer {s' : ℕ} (hu : Under (child a s') (adr c t)) : a ≠ adr c t := fun h => by
  have := (P1804.prefix_of_under hu).length_le; rw [child_length, ← h] at this; omega

/-- Above the consumer `up` is the position in the source plus the perimeters with their weights. -/
theorem way_up (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) {L} (hW : Way a0 L) {a l} (hL : L = a :: l) (hu : Under a (adr c t)) :
    ∃ K : ℤ, ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x a ∧ (a ≠ adr c t → up x a y.1.1 = K + sgn s.2.2 * y.1.2 + rsum x L (wt c t a0 Z A x y)) := by
  obtain ⟨K, hK⟩ := way_place (Z := Z) (A := A) F hp hx hW a l hL hu
  refine ⟨K, fun y hy => ⟨(hK y hy).1, fun hne => ?_⟩⟩
  have h := (hK y hy).2
  rw [base_above hne] at h
  unfold up
  split_ifs at h ⊢ <;> linarith

/-- Two numbers of one period with a bounded difference mod R. -/
theorem small_mod {R u c : ℤ} (hR : 0 < R) (h1 : -R < u - c) (h2 : u - c < R) (h : ∃ i : ℤ, u = c + i * R) : u = c := by
  obtain ⟨i, rfl⟩ := h
  have : i = 0 := by
    have h3 : i * R < 1 * R := by linarith
    have h4 : -1 * R < i * R := by linarith
    have := lt_of_mul_lt_mul_right h3 hR.le
    have := lt_of_mul_lt_mul_right h4 hR.le
    omega
  rw [this]; ring

theorem up_mod (v : ℕ) : ∃ i : ℤ, up x a v = rimPos x a v + i * rimLen x a := by
  unfold up; split_ifs
  exacts [⟨1, by ring⟩, ⟨0, by ring⟩]

theorem way_fill (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) {v e : ℕ} (hv : (v, e) ∈ Src c s x P m)
    (h1 : y.1.2 < e) (h2 : e < w.1.2) : ∀ {L}, Way a0 L → ∀ a l, L = a :: l → Under a (adr c t) → (∀ b ∈ L, wt c t a0 Z A x y b = wt c t a0 Z A x w b) →
      v ∈ rim x a ∧ ∃ i : ℤ, rimPos x a v = rimPos x a w.1.1 + sgn s.2.2 * ((e : ℤ) - w.1.2) + i * rimLen x a := by
  intro L h
  induction h with
  | one =>
    rintro a l e' - -
    cases e'
    obtain ⟨k1, k2⟩ := src_fill F hp hx hy hw hv h1 h2
    exact ⟨k1, 0, by rw [k2]; ring⟩
  | @cons b l' s' h ih =>
    rintro a l e' hu he
    cases e'
    have hu' : Under b (adr c t) := .head ⟨s', rfl⟩ hu
    have heL := fun d hd => he d (List.mem_cons_of_mem _ hd)
    obtain ⟨kv, i, hi⟩ := ih _ _ rfl hu' heL
    obtain ⟨K, hK⟩ := way_up (A := A) F hp hx h rfl hu'
    obtain ⟨K', hK'⟩ := way_up (A := A) F hp hx (h.cons s') rfl hu
    have hne := not_consumer hu
    obtain ⟨_, _, _, _, _, ⟨d, hd⟩, _⟩ := comm_data hp hx hy
    have H : Alive x b := alive_mother (by obtain ⟨d', hd', -⟩ := under_some hu hd; exact ⟨d', hd'⟩)
    obtain ⟨σ, C, c1, c2⟩ := kid H s'
    have uy := (hK y hy).2 hne
    have uw := (hK w hw).2 hne
    rw [rsum_congr heL] at uy
    have ry := up_range H (hK y hy).1
    have rw' := up_range H (hK w hw).1
    have rv := up_range H kv
    have hR := per H
    have uv : up x b v = up x b w.1.1 + sgn s.2.2 * ((e : ℤ) - w.1.2) := by
      refine small_mod (R := rimLen x b) (by omega) ?_ ?_ ?_
      · rcases sgn_cases s.2.2 with h | h <;> rw [h] at uy uw ⊢ <;> omega
      · rcases sgn_cases s.2.2 with h | h <;> rw [h] at uy uw ⊢ <;> omega
      · obtain ⟨i1, e1⟩ := up_mod (x := x) (a := b) v
        obtain ⟨i2, e2⟩ := up_mod (x := x) (a := b) w.1.1
        exact ⟨i1 + i - i2, by rw [e1, e2, hi]; ring⟩
    have kc : v ∈ rim x (child b s') := by
      rcases sgn_cases s.2.2 with h | h <;> rw [h] at uy uw uv
      · exact c2 y.1.1 w.1.1 v kv (hK y hy).1 (hK w hw).1 (hK' y hy).1 (hK' w hw).1 (by omega) (by omega)
      · exact c2 w.1.1 y.1.1 v kv (hK w hw).1 (hK y hy).1 (hK' w hw).1 (hK' y hy).1 (by omega) (by omega)
    exact ⟨kc, 0, by rw [(c1 v kv kc).2, (c1 w.1.1 (hK w hw).1 (hK' w hw).1).2, uv]; ring⟩

theorem way_near (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) {M : ℕ} {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m)
    (hd : |(y.1.2 : ℤ) - w.1.2| ≤ M) : ∀ {L}, Way a0 L → ∀ a l, L = a :: l → Under a (adr c t) → (∀ b ∈ l, ∀ σ, M ≤ sideLen x b 0 σ) →
      ∃ i : ℤ, rimPos x a y.1.1 = rimPos x a w.1.1 + sgn s.2.2 * ((y.1.2 : ℤ) - w.1.2) + i * rimLen x a ∧ (a = a0 ∨ i = 0) := by
  intro L h
  induction h with
  | one =>
    rintro a l e' - -
    cases e'
    obtain ⟨K, hK⟩ := F.read x P m hx
    rw [(hK y hy).2.2, (hK w hw).2.2]
    split_ifs
    exacts [⟨0, by ring, .inl rfl⟩, ⟨-1, by ring, .inl rfl⟩, ⟨1, by ring, .inl rfl⟩, ⟨0, by ring, .inl rfl⟩]
  | @cons b l' s' h ih =>
    rintro a l e' hu hl
    cases e'
    have hu' : Under b (adr c t) := .head ⟨s', rfl⟩ hu
    obtain ⟨i, hi, -⟩ := ih _ _ rfl hu' fun d hd => hl d (List.mem_cons_of_mem _ hd)
    obtain ⟨K, hK⟩ := way_up (Z := Z) (A := False) F hp hx h rfl hu'
    obtain ⟨K', hK'⟩ := way_up (Z := Z) (A := False) F hp hx (h.cons s') rfl hu
    obtain ⟨_, _, _, _, _, ⟨d, hd'⟩, _⟩ := comm_data hp hx hy
    have H : Alive x b := alive_mother (by obtain ⟨d', hd', -⟩ := under_some hu hd'; exact ⟨d', hd'⟩)
    obtain ⟨σ, C, c1, -⟩ := kid H s'
    obtain ⟨⟨gy, oy⟩, py⟩ := c1 _ (hK y hy).1 (hK' y hy).1
    obtain ⟨⟨gw, ow⟩, pw⟩ := c1 _ (hK w hw).1 (hK' w hw).1
    have hR := per H
    have l1 := hl b List.mem_cons_self .left
    have l2 := hl b List.mem_cons_self .right
    have ly := oy.len
    have lw := ow.len
    have hh : ∀ v, v ∈ rim x b → ∀ g, On x b 0 σ g v → up x b v = if σ = .left then (sourceAt x b + sideLen x b 0 .left - g : ℤ) else sourceAt x b + sideLen x b 0 .left + 2 + g := by
      intro v h3 g hg
      rcases up_cases H h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨g', h, h'⟩ | ⟨g', h, h'⟩
      · exact (hg.not_a H h).elim
      · exact (hg.not_t H h).elim
      · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using h'
      · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using h'
    have ey := hh _ (hK y hy).1 _ oy
    have ew := hh _ (hK w hw).1 _ ow
    have hs : |sgn s.2.2 * ((y.1.2 : ℤ) - w.1.2)| ≤ M := by rcases sgn_cases s.2.2 with h | h <;> rw [h] <;> simpa [abs_sub_comm] using hd
    rw [abs_le] at hs
    have uv : up x b y.1.1 - up x b w.1.1 = sgn s.2.2 * ((y.1.2 : ℤ) - w.1.2) := by
      refine small_mod (R := rimLen x b) (by omega) ?_ ?_ ?_
      · cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] at ey ew <;> omega
      · cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] at ey ew <;> omega
      · obtain ⟨i1, e1⟩ := up_mod (x := x) (a := b) y.1.1
        obtain ⟨i2, e2⟩ := up_mod (x := x) (a := b) w.1.1
        exact ⟨i1 + i - i2, by rw [e1, e2, hi]; ring⟩
    exact ⟨0, by rw [py, pw]; linarith, .inr rfl⟩

end CriticalFK.P2204
