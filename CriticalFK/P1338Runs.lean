import CriticalFK.P1338Gen

/-! P1338: sets of places which are finitely many runs, with ends in a family of sequences any two of which are equal or infinitely far apart (`Fam`). So every
run is empty or longer than any number. Then: the common labels on the sides of a caller are such runs (`FatS`), and stay so at later cuts. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P872

abbrev Sq := ℕ → ℤ

def Fam (E : Set Sq) : Prop := ∀ x ∈ E, ∀ y ∈ E, Sp x y

/-- Finitely many runs with ends in `E`. -/
def Runs (E : Set Sq) (R : ℕ → ℤ → Prop) : Prop :=
  ∃ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ E ∧ a.2 ∈ E) ∧ ∀ᶠ j in atTop, ∀ k, R j k ↔ ∃ a ∈ L, a.1 j ≤ k ∧ k < a.2 j

section runs
variable {E E' : Set Sq} {R R' : ℕ → ℤ → Prop} {a b u w : Sq}

theorem Runs.congr (h : Runs E R) (e : ∀ᶠ j in atTop, ∀ k, R j k ↔ R' j k) : Runs E R' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, by filter_upwards [h2, e] with j a b k; rw [← b, a]⟩

theorem Runs.none (e : ∀ᶠ j in atTop, ∀ k, ¬ R j k) : Runs E R :=
  ⟨[], by simp, e.mono fun j hj k => by simp [hj k]⟩

theorem Runs.one (ha : a ∈ E) (hb : b ∈ E) (e : ∀ᶠ j in atTop, ∀ k, R j k ↔ a j ≤ k ∧ k < b j) : Runs E R :=
  ⟨[(a, b)], by simp [ha, hb], e.mono fun j hj k => by simp [hj k]⟩

theorem Runs.or (h : Runs E R) (h' : Runs E R') : Runs E fun j k => R j k ∨ R' j k := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h1', h2'⟩ := h'
  refine ⟨L ++ L', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), ?_⟩
  filter_upwards [h2, h2'] with j a b k
  rw [a, b]
  simp only [List.mem_append, or_and_right, exists_or]

theorem Runs.any {ι : Type} (l : List ι) {R : ι → ℕ → ℤ → Prop} (h : ∀ i ∈ l, Runs E (R i)) : Runs E fun j k => ∃ i ∈ l, R i j k := by
  induction l with
  | nil => exact .none (.of_forall fun j k => by simp)
  | cons i l ih =>
    exact ((h i List.mem_cons_self).or (ih fun i hi => h i (List.mem_cons_of_mem _ hi))).congr (.of_forall fun j k => by simp)

/-- Another coordinate `φ`, on the places where `Q` holds: enough for one run. -/
theorem Runs.bind (H : Runs E R) {φ : ℕ → ℤ → ℤ} {Q : ℕ → ℤ → Prop}
    (f : ∀ a ∈ E, ∀ b ∈ E, Runs E' fun j k => Q j k ∧ a j ≤ φ j k ∧ φ j k < b j) : Runs E' fun j k => Q j k ∧ R j (φ j k) := by
  obtain ⟨L, h1, h2⟩ := H
  refine (Runs.any L (R := fun a j k => Q j k ∧ a.1 j ≤ φ j k ∧ φ j k < a.2 j) fun a ha => f _ (h1 a ha).1 _ (h1 a ha).2).congr ?_
  filter_upwards [h2] with j hj k
  rw [hj]
  constructor
  · rintro ⟨a, ha, h3, h4⟩; exact ⟨h3, a, ha, h4⟩
  · rintro ⟨h3, a, ha, h4⟩; exact ⟨a, ha, h3, h4⟩

theorem Fam.max (F : Fam E) (ha : a ∈ E) (hb : b ∈ E) : ∃ c ∈ E, ∀ᶠ j in atTop, c j = max (a j) (b j) := by
  rcases (F a ha b hb).cases with h | h | h
  · exact ⟨a, ha, h.mono fun j hj => by omega⟩
  · exact ⟨a, ha, (h 0).mono fun j hj => by omega⟩
  · exact ⟨b, hb, (h 0).mono fun j hj => by omega⟩

theorem Fam.min (F : Fam E) (ha : a ∈ E) (hb : b ∈ E) : ∃ c ∈ E, ∀ᶠ j in atTop, c j = min (a j) (b j) := by
  rcases (F a ha b hb).cases with h | h | h
  · exact ⟨a, ha, h.mono fun j hj => by omega⟩
  · exact ⟨b, hb, (h 0).mono fun j hj => by omega⟩
  · exact ⟨a, ha, (h 0).mono fun j hj => by omega⟩

/-- The common part of two runs. -/
theorem Fam.cut (F : Fam E) (hu : u ∈ E) (hw : w ∈ E) (ha : a ∈ E) (hb : b ∈ E) (e : ∀ᶠ j in atTop, ∀ k, R j k ↔ (u j ≤ k ∧ k < w j) ∧ a j ≤ k ∧ k < b j) :
    Runs E R := by
  obtain ⟨x, hx, h1⟩ := F.max hu ha
  obtain ⟨y, hy, h2⟩ := F.min hw hb
  refine .one hx hy ?_
  filter_upwards [e, h1, h2] with j r1 r2 r3 k
  rw [r1, r2, r3, max_le_iff, lt_min_iff]; tauto

theorem Runs.within (H : Runs E R) (F : Fam E) (hu : u ∈ E) (hw : w ∈ E) : Runs E fun j k => (u j ≤ k ∧ k < w j) ∧ R j k :=
  H.bind (φ := fun _ k => k) fun _ ha _ hb => F.cut hu hw ha hb (.of_forall fun _ _ => Iff.rfl)

/-- **No place, or a run longer than any number.** -/
theorem Runs.long (H : Runs E R) (F : Fam E) : (∀ᶠ j in atTop, ∀ k, ¬ R j k) ∨ ∀ N : ℕ, ∀ᶠ j in atTop, ∃ k, ∀ i : ℕ, i < N → R j (k + i) := by
  obtain ⟨L, h1, h2⟩ := H
  have key : ∀ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ E ∧ a.2 ∈ E) → (∀ᶠ j in atTop, ∀ a ∈ L, a.2 j ≤ a.1 j) ∨ ∃ a ∈ L, ∀ N : ℤ, ∀ᶠ j in atTop, a.1 j + N ≤ a.2 j := by
    intro L
    induction L with
    | nil => intro _; exact .inl (by simp)
    | cons a L ih =>
      intro h
      obtain ⟨k1, k2⟩ := h a List.mem_cons_self
      have ne : (∀ᶠ j in atTop, a.2 j ≤ a.1 j) → (∀ᶠ j in atTop, ∀ a' ∈ a :: L, a'.2 j ≤ a'.1 j) ∨ ∃ a' ∈ a :: L, ∀ N : ℤ, ∀ᶠ j in atTop, a'.1 j + N ≤ a'.2 j := by
        intro k3
        rcases ih fun a ha => h a (List.mem_cons_of_mem _ ha) with k4 | ⟨a', ha', k4⟩
        · left
          filter_upwards [k3, k4] with j r1 r2 a' ha'
          rcases List.mem_cons.1 ha' with rfl | ha'
          exacts [r1, r2 a' ha']
        · exact .inr ⟨a', List.mem_cons_of_mem _ ha', k4⟩
      rcases (F _ k1 _ k2).cases with k3 | k3 | k3
      · exact ne (k3.mono fun j hj => hj.ge)
      · exact ne ((k3 0).mono fun j hj => by omega)
      · exact .inr ⟨a, List.mem_cons_self, k3⟩
  rcases key L h1 with k | ⟨a, ha, k⟩
  · left
    filter_upwards [h2, k] with j r1 r2 k' hk
    obtain ⟨a, ha, h3, h4⟩ := (r1 k').1 hk
    have := r2 a ha; omega
  · right
    intro N
    filter_upwards [h2, k N] with j r1 r2
    exact ⟨a.1 j, fun i hi => (r1 _).2 ⟨a, ha, by omega, by omega⟩⟩
end runs

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- A family of ends for the side `s` of the caller `n`: with all least lengths, and 0. -/
structure Ends (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (E : Set Sq) : Prop where
  low : ∀ t u, IsCut h n t → IsCut h n u → lowAt (fun j => p.finite j ω) p.scale h m n t u s ∈ E
  zero : (fun _ => 0) ∈ E
  fam : Fam E
  kk : ∀ x ∈ E, KK p ω h m n x

theorem Ends.len {s : F14.Side} {E : Set Sq} (H : Ends p ω h m n s E) {t : MosaicTime} (ht : IsCut h n t) :
    (fun j => (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ)) ∈ E := by
  have e : (fun j => (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ)) = lowAt (fun j => p.finite j ω) p.scale h m n t t s := by
    funext j; simp only [lowAt]; rw [low_self]
  rw [e]; exact H.low t t ht ht

/-- The least lengths and 0. -/
def lows (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) : Set Sq :=
  {x | (x = fun _ => 0) ∨ ∃ t u, IsCut h n t ∧ IsCut h n u ∧ x = lowAt (fun j => p.finite j ω) p.scale h m n t u s}

theorem lows_kk {s : F14.Side} : ∀ x ∈ lows p ω h m n s, KK p ω h m n x := by
  rintro x (rfl | ⟨t, u, ht, hu, rfl⟩)
  · exact .const n 0
  · exact .low ht hu

theorem Good.lows_fam (G : Good p ω h m) (hn : Here p ω n) (s : F14.Side) : Fam (lows p ω h m n s) := by
  rintro x (rfl | ⟨t, u, ht, hu, rfl⟩) y (rfl | ⟨t', u', ht', hu', rfl⟩)
  · exact .refl _
  · exact (G.low_zero hn ht' hu' s).symm
  · exact G.low_zero hn ht hu s
  · exact G.lows_sp hn ht hu ht' hu' s

/-- More ends: a set `V` with good differences. -/
theorem Good.ends (G : Good p ω h m) (hn : Here p ω n) (s : F14.Side) {V : Set Sq} (h1 : ∀ x ∈ V, KK p ω h m n x) (h2 : Fam V)
    (h3 : ∀ x ∈ V, ∀ y ∈ lows p ω h m n s, Sp x y) : Ends p ω h m n s (lows p ω h m n s ∪ V) where
  low := fun t u ht hu => .inl (.inr ⟨t, u, ht, hu, rfl⟩)
  zero := .inl (.inl rfl)
  fam := by
    rintro x (hx | hx) y (hy | hy)
    · exact G.lows_fam hn s x hx y hy
    · exact (h3 y hy x hx).symm
    · exact h3 x hx y hy
    · exact h2 x hx y hy
  kk := by
    rintro x (hx | hx)
    exacts [lows_kk x hx, h1 x hx]

/-- **The labels of `S` on the two sides of the caller at one cut are runs**, each empty or infinitely long. -/
structure FatS (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  anch : Anch p ω h m S n t
  side : ∀ s : F14.Side, ∃ E, Ends p ω h m n s E ∧ Runs E fun j k => ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) k d

/-- **Later cuts.** -/
theorem FatS.move (E : Env p ω h m) {t t' : MosaicTime} (A : FatS p ω h m S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) :
    FatS p ω h m S n t' := by
  refine ⟨A.anch.move E.set ht hl (fun s => E.tops _ _ _ s A.anch.cut ht) ho, fun s => ?_⟩
  obtain ⟨X, H, R⟩ := A.side s
  refine ⟨X, H, ?_⟩
  rcases ho with ho | ho
  · refine (R.within H.fam H.zero (H.low t t' A.anch.cut ht)).congr ?_
    filter_upwards [A.anch.live, hl, ho, A.anch.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6 k
    have h6 := (AtS.iff h3).1 h6
    simp only [AtS.iff h3, AtS.iff h4, side_later h1 h2 h5.le h3 h4 h6]
    constructor
    · rintro ⟨⟨_, h7⟩, d, h8⟩; exact ⟨d, h8, h7⟩
    · rintro ⟨d, h8, h7⟩
      refine ⟨⟨?_, h7⟩, d, h8⟩
      obtain ⟨q, _, _, h9, _⟩ := h8
      omega
  · refine R.congr (ho.mono fun j hj k => ?_)
    unfold AtS; rw [hj]

end CriticalFK.P1338
