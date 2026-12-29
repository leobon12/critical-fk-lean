import CriticalFK.P1492Inv

/-! P1492: the forward induction for the slots of the second walk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
  {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ} {Win : ℤ → Prop} {δ : ℤ}
  {near far : Set (FlagSphere M.1.val)}

/-- What is known of the relation of the retained steps. -/
def Pars (S : ℕ → EmbeddedDisk M) (h f : ℕ → ℤ) (S' : ℕ → EmbeddedDisk M') (a a' n₁ c n₂ : ℕ) (l r : ℤ) (R : ℕ → TutteSide M → TutteSide M' → Prop) : Prop :=
  ∀ x x', Ret a a' n₁ c n₂ x x' →
    Par (S x) (S (x+1)) (S' x') (S' (x'+1)) (h x - l).toNat (r - f x).toNat (h (x+1) - l).toNat (r - f (x+1)).toNat (R x)

variable (H : Two w w' a a' n₁ c n₂ l l' r r' β ζ Win δ near far) {R : ℕ → TutteSide M → TutteSide M' → Prop}
  (hR : Pars S h f S' a a' n₁ c n₂ l r R)
include H

namespace Two

/-- Sizes at a retained state. -/
theorem state₁ {i : ℕ} (hi : i ≤ n₁) : a + i ≤ W ∧ a' + i ≤ W' ∧ ((S (a+i)).filling.1 : ℤ) = h (a+i) - f (a+i) + 1 ∧
    ((S' (a'+i)).filling.1 : ℤ) = h' (a'+i) - f' (a'+i) + 1 ∧ (h' (a'+i) - l' = h (a+i) - l ∧ f' (a'+i) - r' = f (a+i) - r ∧ l ≤ h (a+i) ∧ f (a+i) ≤ r) ∧ r ≤ l ∧ r' ≤ l' :=
  have l1 := H.len; have l2 := H.len'
  ⟨by omega, by omega, w.per _ (by omega), w'.per _ (by omega), H.lab₁ i hi, H.sep, H.sep'⟩

theorem state₂ {i : ℕ} (hi : i ≤ n₂) : a + n₁ + c + i ≤ W ∧ a' + n₁ + c + i ≤ W' ∧ ((S (a+n₁+c+i)).filling.1 : ℤ) = h (a+n₁+c+i) - f (a+n₁+c+i) + 1 ∧
    ((S' (a'+n₁+c+i)).filling.1 : ℤ) = h' (a'+n₁+c+i) - f' (a'+n₁+c+i) + 1 ∧
    (h' (a'+n₁+c+i) - l' = h (a+n₁+c+i) - l ∧ f' (a'+n₁+c+i) - r' = f (a+n₁+c+i) - r ∧ l ≤ h (a+n₁+c+i) ∧ f (a+n₁+c+i) ≤ r) ∧ r ≤ l ∧ r' ≤ l' :=
  have l1 := H.len; have l2 := H.len'
  ⟨by omega, by omega, w.per _ (by omega), w'.per _ (by omega), H.lab₂ i hi, H.sep, H.sep'⟩

omit H in
/-- A slot of the second polygon has a partner, or its label is in the middle. -/
theorem partner {u u' : ℕ} (hu : ((S u).filling.1 : ℤ) = h u - f u + 1 ∧ ((S' u').filling.1 : ℤ) = h' u' - f' u' + 1 ∧
      (h' u' - l' = h u - l ∧ f' u' - r' = f u - r ∧ l ≤ h u ∧ f u ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    {j : ℕ} {s'} (hj : j < (S' u').filling.1) (hs : sd (S' u') j = some s') :
    (∃ s L, LP S h S' h' l l' r r' u u' L s s' ∧ (l ≤ L ∧ h' u' - j - l' = L - l ∨ L < r ∧ h' u' - j - r' = L - r)) ∨
      r' ≤ h' u' - j ∧ h' u' - j < l' := by
  rcases lt_or_ge (h' u' - j) l' with h1 | h1
  · rcases lt_or_ge (h' u' - j) r' with h2 | h2
    · obtain ⟨s, h3⟩ := sd_exists (S u) (i := (h u - (h' u' - j - r' + r)).toNat) (by omega)
      have e : h u - (h u - (h' u' - j - r' + r)).toNat = h' u' - j - r' + r := by omega
      exact .inl ⟨s, _, ⟨_, j, by omega, hj, h3, hs, rfl, .inr ⟨by omega, by omega⟩⟩, .inr ⟨by omega, by omega⟩⟩
    · exact .inr ⟨h2, h1⟩
  · obtain ⟨s, h3⟩ := sd_exists (S u) (i := j) (by omega)
    exact .inl ⟨s, _, ⟨_, j, by omega, hj, h3, hs, rfl, .inl ⟨by omega, by omega⟩⟩, .inl ⟨by omega, by omega⟩⟩

omit H in
theorem lp_iff {u u' : ℕ} (hu : ((S u).filling.1 : ℤ) = h u - f u + 1 ∧ ((S' u').filling.1 : ℤ) = h' u' - f' u' + 1 ∧
      (h' u' - l' = h u - l ∧ f' u' - r' = f u - r ∧ l ≤ h u ∧ f u ≤ r) ∧ r ≤ l ∧ r' ≤ l') {s s'} :
    SP (S u) (S' u') (h u - l).toNat (r - f u).toNat s s' ↔ ∃ L, LP S h S' h' l l' r r' u u' L s s' := by
  constructor
  · rintro ⟨i, i', hi, hi', h1, h2, h3⟩
    refine ⟨_, i, i', hi, hi', h1, h2, rfl, ?_⟩
    rcases h3 with h3 | ⟨j, h3⟩
    · exact .inl (by omega)
    · exact .inr (by omega)
  · rintro ⟨L, i, i', hi, hi', h1, h2, rfl, h3⟩
    refine ⟨i, i', hi, hi', h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact .inl (by omega)
    · exact .inr ⟨(S u).filling.1 - i, by omega⟩

/-! ### The first time -/

/-- Slots of the first walk before the first interval are far, or in the window. -/
theorem far₀ {x j : ℕ} {s} (hx : x ≤ a) (hj : j < (S x).filling.1) (hs : sd (S x) j = some s) (hW : ¬ Win (h x - j)) : tutteSideTrace M s ⊆ far := by
  have l1 := H.len
  rcases w.prov (Nat.zero_le x) (by omega) hj hs with ⟨y, -, h1, t, rfl, h2⟩ | ⟨i, h1, h2, h3⟩
  · exact base_trace (H.outFar y (.inl (by omega)) t h2) (H.outFar y (.inl (by omega)) _ (own_seam (w.geo y (by omega)) (w.geo (y+1) (by omega)) h2))
  · rw [← sd_trace h2]
    refine H.rimFar i h1 fun hw => ?_
    have h4 := (H.win _ hw).1 x hx
    rcases h3 with ⟨rfl, rfl⟩ | ⟨-, -, h5, h6⟩
    · exact hW hw
    · rcases Nat.eq_zero_or_pos j with rfl | h7
      · have := h6 rfl; omega
      · exact hW (h5 h7 ▸ hw)

/-- The same for the second walk. -/
theorem far₀' {x j : ℕ} {s'} (hx : x ≤ a') (hj : j < (S' x).filling.1) (hs : sd (S' x) j = some s') :
    (∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t') ∨ ∃ L, Win L ∧ h' x - j = L + δ := by
  have l1 := H.len'
  rcases w'.prov (Nat.zero_le x) (by omega) hj hs with ⟨y, -, h1, t, h3, h2⟩ | ⟨i, h1, h2, h3⟩
  · exact .inl ⟨t, h3, .inl ⟨y, .inl (by omega), h2⟩⟩
  · by_cases hw : ∃ L, Win L ∧ h' 0 - i = L + δ
    · right
      obtain ⟨L, hw, hL⟩ := hw
      have h4 := (H.win _ hw).2.1 x hx
      rcases h3 with ⟨rfl, rfl⟩ | ⟨-, -, h5, h6⟩
      · exact ⟨L, hw, hL⟩
      · rcases Nat.eq_zero_or_pos j with rfl | h7
        · have := h6 rfl; omega
        · exact ⟨L, hw, by rw [h5 h7, hL]⟩
    · left
      obtain ⟨q, rfl⟩ := sd_inr (w'.geo 0 (by omega)) h2
      have hb : bs M' (triangleFlag M' q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M' q)
      refine ⟨triangleFlag M' q, hb, .inr (.inr ⟨fun hq => ?_, i, h1, hb ▸ h2, fun L hL e => hw ⟨L, hL, e⟩⟩)⟩
      obtain ⟨b, hb', e⟩ := Option.map_eq_some_iff.1 h2
      exact inner_of_has (w'.geo 0 (by omega)) e hq ⟨i, hb'⟩

theorem v₀ {L : ℤ} {s s'} (hl : LP S h S' h' l l' r r' a a' L s s') :
    V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s' := by
  have st := H.state₁ (Nat.zero_le _)
  simp only [Nat.add_zero] at st
  obtain ⟨i, i', hi, hi', h1, h2, rfl, h3⟩ := hl
  by_cases hw : Win (h a - i)
  · obtain ⟨e1, e2, e3⟩ := H.win _ hw
    have p1 := w.persist (Nat.zero_le a) (by omega) fun x _ hx => e1 x hx
    have p2 := w'.persist (Nat.zero_le a') (by omega) fun x _ hx => e2 x hx
    have b1 := e1 a le_rfl
    have b2 := e2 a' le_rfl
    rw [show (h a - (h a - i)).toNat = i by omega, h1] at p1
    rw [show (h' a' - (h a - i + δ)).toNat = i' by omega, h2] at p2
    obtain ⟨q, rfl⟩ := sd_inr (w.geo a (by omega)) h1
    obtain ⟨q', rfl⟩ := sd_inr (w'.geo a' (by omega)) h2
    have hb : bs M (triangleFlag M q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M q)
    have hb' : bs M' (triangleFlag M' q') = .inr q' := congrArg Sum.inr (P70.triangleOf_triangleFlag M' q')
    refine .inl ⟨triangleFlag M q, triangleFlag M' q', .inr ⟨fun hq => ?_, fun hq => ?_, ⟨?_, ?_⟩, _, hw, hb ▸ p1.symm, hb' ▸ p2.symm⟩, hb, hb'⟩
    · obtain ⟨b, h5, e⟩ := Option.map_eq_some_iff.1 h1
      exact inner_of_has (w.geo 0 (by omega)) (Option.map_eq_some_iff.1 p1.symm).choose_spec.2 hq ⟨_, (Option.map_eq_some_iff.1 p1.symm).choose_spec.1⟩
    · exact inner_of_has (w'.geo 0 (by omega)) (Option.map_eq_some_iff.1 p2.symm).choose_spec.2 hq ⟨_, (Option.map_eq_some_iff.1 p2.symm).choose_spec.1⟩
    · have c1 := sd_color (w.geo 0 (by omega)) p1.symm
      have c2 := sd_color (w'.geo 0 (by omega)) p2.symm
      rw [H.blue, ← c2] at c1
      simpa [P70.sideColor] using c1
    · have c1 := sd_color (w.geo 0 (by omega)) p1.symm
      have c2 := sd_color (w'.geo 0 (by omega)) p2.symm
      rw [H.blue, ← c2, ← hb, ← hb'] at c1
      have d1 := P84.base_color M (triangleFlag M q)
      have d2 := P84.base_color M' (triangleFlag M' q')
      change P70.sideColor M (bs M (triangleFlag M q)) = _ at d1
      change P70.sideColor M' (bs M' (triangleFlag M' q')) = _ at d2
      rw [d1, d2, decide_eq_decide] at c1
      exact c1
  · refine .inr (.inr ⟨H.far₀ le_rfl hi h1 hw, .inl ?_⟩)
    rcases H.far₀' le_rfl hi' h2 with h4 | ⟨L, hL, h4⟩
    · exact h4
    · obtain ⟨-, -, e3⟩ := H.win _ hL
      exact (hw (by rwa [show h a - i = L by omega])).elim

/-- The middle slots at the first time. -/
theorem mid₀ {j : ℕ} {s'} (hj : j < (S' a').filling.1) (hs : sd (S' a') j = some s') (h1 : r' ≤ h' a' - j ∧ h' a' - j < l') :
    ∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t' := by
  rcases H.far₀' le_rfl hj hs with h2 | ⟨L, hL, h2⟩
  · exact h2
  · obtain ⟨-, -, e3⟩ := H.win _ hL
    omega

/-! ### One retained step -/
include hR

omit H in
theorem v_succ {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x')
    (st : ((S x).filling.1 : ℤ) = h x - f x + 1 ∧ ((S' x').filling.1 : ℤ) = h' x' - f' x' + 1 ∧
      (h' x' - l' = h x - l ∧ f' x' - r' = f x - r ∧ l ≤ h x ∧ f x ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (st1 : ((S (x+1)).filling.1 : ℤ) = h (x+1) - f (x+1) + 1 ∧ ((S' (x'+1)).filling.1 : ℤ) = h' (x'+1) - f' (x'+1) + 1 ∧
      (h' (x'+1) - l' = h (x+1) - l ∧ f' (x'+1) - r' = f (x+1) - r ∧ l ≤ h (x+1) ∧ f (x+1) ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (ih : ∀ L s s', LP S h S' h' l l' r r' x x' L s s' → V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s')
    {L s s'} (hl : LP S h S' h' l l' r r' (x+1) (x'+1) L s s') :
    V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s' := by
  rcases (hR x x' hx).inn ((lp_iff st1).2 ⟨L, hl⟩) with h1 | ⟨t, t', h1, h2, h3⟩
  · obtain ⟨L, h1⟩ := (lp_iff st).1 h1
    exact ih L s s' h1
  · exact .inl ⟨t, t', .inl ⟨x, x', hx, h3⟩, h1, h2⟩

theorem mid_succ {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x')
    (st1 : ((S (x+1)).filling.1 : ℤ) = h (x+1) - f (x+1) + 1 ∧ ((S' (x'+1)).filling.1 : ℤ) = h' (x'+1) - f' (x'+1) + 1 ∧
      (h' (x'+1) - l' = h (x+1) - l ∧ f' (x'+1) - r' = f (x+1) - r ∧ l ≤ h (x+1) ∧ f (x+1) ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (ih : ∀ j < (S' x').filling.1, ∀ s', sd (S' x') j = some s' → r' ≤ h' x' - j → h' x' - j < l' → ∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t')
    {j : ℕ} {s'} (hj : j < (S' (x'+1)).filling.1) (hs : sd (S' (x'+1)) j = some s') (h1 : r' ≤ h' (x'+1) - j) (h2 : h' (x'+1) - j < l') :
    ∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t' := by
  have hW : x' < W' := by have := H.len'; rcases hx with ⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩ <;> omega
  have e1 := w'.hs x' hW
  rcases slot_from (w'.geo x' hW.le) (w'.step x' hW) hj hs with ⟨⟨t', rfl, h4, h5⟩, -⟩ | ⟨i, h3, h4, h5, h6⟩
  · exfalso
    obtain ⟨u, hu⟩ := (hR x x' hx).total' h4 h5
    rcases (hR x x' hx).kind hu with ⟨t, u', rfl, e⟩ | ⟨q, q', -, e⟩
    · cases e
      rcases (hR x x' hx).base hu with h6 | h6
      · exact ((hR x x' hx).mem h6).2.2.2 (sd_mem hs)
      · obtain ⟨L, i, i', hi, hi', -, h7, h8, h9⟩ := (lp_iff st1).1 h6
        cases sd_inj (w'.geo (x'+1) hW) hj hi' hs h7
        omega
    · cases e
  · refine ih i h4 s' h5 ?_ ?_ <;> omega

end Two

end CriticalFK.P1492
