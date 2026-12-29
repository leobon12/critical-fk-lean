import CriticalFK.P1647Arcs

/-! P1647: relations between a place and an index which are finitely many arcs: on each arc the index is a constant plus or minus the place,
and the ends and constants belong to a class of sequences closed under differences, all of them sharp. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1647
open P965 I01

structure Cls (K : (ℕ → ℤ) → Prop) : Prop where
  const : ∀ c : ℤ, K fun _ => c
  sub : ∀ {y y'}, K y → K y' → K fun j => y j - y' j
  congr : ∀ {y y'}, K y → (∀ᶠ j in atTop, y j = y' j) → K y'
  sharp : ∀ {y}, K y → Sharp y

variable {K : (ℕ → ℤ) → Prop} {y y' u : ℕ → ℤ} {τ σ : ℤ} {R R' : ℕ → ℤ → ℤ → Prop}

namespace Cls
variable (C : Cls K)
include C

theorem add (h : K y) (h' : K y') : K fun j => y j + y' j :=
  C.congr (C.sub h (C.sub (C.const 0) h')) (.of_forall fun j => by ring)

theorem neg (h : K y) : K fun j => - y j := C.congr (C.sub (C.const 0) h) (.of_forall fun j => by ring)

theorem addc (h : K y) (c : ℤ) : K fun j => y j + c := C.add h (C.const c)

theorem sgn (h : K y) (hτ : τ = 1 ∨ τ = -1) : K fun j => τ * y j := by
  rcases hτ with rfl | rfl
  · simpa using h
  · simpa using C.neg h

theorem le (h : K y) (h' : K y') : (∀ᶠ j in atTop, y j ≤ y' j) ∨ ∀ᶠ j in atTop, y' j < y j := by
  rcases C.sharp (C.sub h' h) with ⟨d, hd⟩ | hd | hd
  · rcases le_or_gt 0 d with h0 | h0
    · exact .inl (hd.mono fun j hj => by have hj : y' j - y j = d := hj; omega)
    · exact .inr (hd.mono fun j hj => by have hj : y' j - y j = d := hj; omega)
  · exact .inl ((hd.eventually_ge_atTop 0).mono fun j hj => by omega)
  · exact .inr ((hd.eventually_lt_atBot 0).mono fun j hj => by omega)

theorem max (h : K y) (h' : K y') : K fun j => max (y j) (y' j) := by
  rcases C.le h h' with h1 | h1
  · exact C.congr h' (h1.mono fun j hj => (max_eq_right hj).symm)
  · exact C.congr h (h1.mono fun j hj => (max_eq_left hj.le).symm)

theorem min (h : K y) (h' : K y') : K fun j => min (y j) (y' j) := by
  rcases C.le h h' with h1 | h1
  · exact C.congr h (h1.mono fun j hj => (min_eq_left hj).symm)
  · exact C.congr h' (h1.mono fun j hj => (min_eq_right hj.le).symm)
end Cls

/-- One arc: first place, end, constant. -/
abbrev Tri := (ℕ → ℤ) × (ℕ → ℤ) × (ℕ → ℤ)

def Arcs3 (K : (ℕ → ℤ) → Prop) (τ : ℤ) (R : ℕ → ℤ → ℤ → Prop) : Prop :=
  ∃ L : List Tri, (∀ a ∈ L, K a.1 ∧ K a.2.1 ∧ K a.2.2) ∧
    ∀ᶠ j in atTop, ∀ h d : ℤ, R j h d ↔ ∃ a ∈ L, a.1 j ≤ h ∧ h < a.2.1 j ∧ d = a.2.2 j + τ * h

theorem Arcs3.congr (h : Arcs3 K τ R) (e : ∀ᶠ j in atTop, ∀ h d, R j h d ↔ R' j h d) : Arcs3 K τ R' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, by filter_upwards [h2, e] with j a b h d; rw [← b, a]⟩

theorem Arcs3.none (e : ∀ᶠ j in atTop, ∀ h d, ¬ R j h d) : Arcs3 K τ R :=
  ⟨[], by simp, by filter_upwards [e] with j a h d; simp [a]⟩

theorem Arcs3.one {lo hi c : ℕ → ℤ} (h1 : K lo) (h2 : K hi) (h3 : K c)
    (e : ∀ᶠ j in atTop, ∀ h d, R j h d ↔ lo j ≤ h ∧ h < hi j ∧ d = c j + τ * h) : Arcs3 K τ R :=
  ⟨[(lo, hi, c)], by simp [h1, h2, h3], by filter_upwards [e] with j a h d; simp [a]⟩

theorem Arcs3.or (h : Arcs3 K τ R) (h' : Arcs3 K τ R') : Arcs3 K τ fun j h d => R j h d ∨ R' j h d := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h1', h2'⟩ := h'
  refine ⟨L ++ L', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), ?_⟩
  filter_upwards [h2, h2'] with j a b h d
  rw [a, b]
  simp only [List.mem_append, or_and_right, exists_or]

/-- Any change of the three data which stays in the class. -/
theorem Arcs3.map {τ' : ℤ} (h : Arcs3 K τ R) (f : Tri → Tri) (hf : ∀ a, K a.1 → K a.2.1 → K a.2.2 → K (f a).1 ∧ K (f a).2.1 ∧ K (f a).2.2)
    (e : ∀ L : List Tri, ∀ᶠ j in atTop, (∀ h d, R j h d ↔ ∃ a ∈ L, a.1 j ≤ h ∧ h < a.2.1 j ∧ d = a.2.2 j + τ * h) →
      ∀ h d, R' j h d ↔ ∃ a ∈ L, (f a).1 j ≤ h ∧ h < (f a).2.1 j ∧ d = (f a).2.2 j + τ' * h) : Arcs3 K τ' R' := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L.map f, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hf b (h1 b hb).1 (h1 b hb).2.1 (h1 b hb).2.2
  · filter_upwards [h2, e L] with j a b h d
    rw [b a h d]
    constructor
    · rintro ⟨a, ha, h3⟩; exact ⟨f a, List.mem_map_of_mem ha, h3⟩
    · rintro ⟨_, ha, h3⟩
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      exact ⟨a', ha', h3⟩

variable (C : Cls K)
include C

theorem Arcs3.ge (h : Arcs3 K τ R) (hu : K u) : Arcs3 K τ fun j h d => R j h d ∧ u j ≤ h :=
  h.map (fun a => (fun j => max (a.1 j) (u j), a.2)) (fun a h1 h2 h3 => ⟨C.max h1 hu, h2, h3⟩)
    fun L => .of_forall fun j e h d => by
      rw [e]; constructor
      · rintro ⟨⟨a, ha, h1, h2, h3⟩, h4⟩; exact ⟨a, ha, max_le h1 h4, h2, h3⟩
      · rintro ⟨a, ha, h1, h2, h3⟩; exact ⟨⟨a, ha, (le_max_left _ _).trans h1, h2, h3⟩, (le_max_right _ _).trans h1⟩

theorem Arcs3.lt (h : Arcs3 K τ R) (hu : K u) : Arcs3 K τ fun j h d => R j h d ∧ h < u j :=
  h.map (fun a => (a.1, fun j => min (a.2.1 j) (u j), a.2.2)) (fun a h1 h2 h3 => ⟨h1, C.min h2 hu, h3⟩)
    fun L => .of_forall fun j e h d => by
      rw [e]; constructor
      · rintro ⟨⟨a, ha, h1, h2, h3⟩, h4⟩; exact ⟨a, ha, h1, lt_min h2 h4, h3⟩
      · rintro ⟨a, ha, h1, h2, h3⟩; exact ⟨⟨a, ha, h1, h2.trans_le (min_le_left _ _), h3⟩, h2.trans_le (min_le_right _ _)⟩

/-- Another coordinate on the places: `h ↦ u + ρ h`. -/
theorem Arcs3.move {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) (hτ : τ = 1 ∨ τ = -1) (h : Arcs3 K τ R) (hu : K u) :
    Arcs3 K (τ * ρ) fun j h d => R j (u j + ρ * h) d := by
  rcases hρ with rfl | rfl
  · refine h.map (fun a => (fun j => a.1 j - u j, fun j => a.2.1 j - u j, fun j => a.2.2 j + τ * u j))
      (fun a h1 h2 h3 => ⟨C.sub h1 hu, C.sub h2 hu, C.add h3 (C.sgn hu hτ)⟩) fun L => .of_forall fun j e h d => ?_
    rw [e]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rcases hτ with rfl | rfl <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only at * <;> omega
  · refine h.map (fun a => (fun j => u j - a.2.1 j + 1, fun j => u j - a.1 j + 1, fun j => a.2.2 j + τ * u j))
      (fun a h1 h2 h3 => ⟨C.addc (C.sub hu h2) 1, C.addc (C.sub hu h1) 1, C.add h3 (C.sgn hu hτ)⟩) fun L => .of_forall fun j e h d => ?_
    rw [e]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rcases hτ with rfl | rfl <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only at * <;> omega

/-- The relation between the two indices of a place. -/
theorem Arcs3.comp {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) (hτ : τ = 1 ∨ τ = -1) (h : Arcs3 K τ R) (hu : K u) :
    Arcs3 K (τ * ρ) fun j d b => ∃ h, R j h d ∧ b = u j + ρ * h := by
  have hτρ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
  rcases hτ with rfl | rfl
  · refine h.map (fun a => (fun j => a.2.2 j + a.1 j, fun j => a.2.2 j + a.2.1 j, fun j => u j - 1 * ρ * a.2.2 j))
      (fun a h1 h2 h3 => ⟨C.add h3 h1, C.add h3 h2, C.sub hu (C.sgn h3 hτρ)⟩) fun L => .of_forall fun j e d b => ?_
    constructor
    · rintro ⟨h, h1, h2⟩
      obtain ⟨a, ha, h3, h4, h5⟩ := (e _ _).1 h1
      exact ⟨a, ha, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [h2, h5]; ring⟩
    · rintro ⟨a, ha, h3, h4, h5⟩
      dsimp only at h3 h4 h5
      exact ⟨d - a.2.2 j, (e _ _).2 ⟨a, ha, by omega, by omega, by ring⟩, by rw [h5]; ring⟩
  · refine h.map (fun a => (fun j => a.2.2 j - a.2.1 j + 1, fun j => a.2.2 j - a.1 j + 1, fun j => u j - -1 * ρ * a.2.2 j))
      (fun a h1 h2 h3 => ⟨C.addc (C.sub h3 h2) 1, C.addc (C.sub h3 h1) 1, C.sub hu (C.sgn h3 hτρ)⟩) fun L => .of_forall fun j e d b => ?_
    constructor
    · rintro ⟨h, h1, h2⟩
      obtain ⟨a, ha, h3, h4, h5⟩ := (e _ _).1 h1
      exact ⟨a, ha, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [h2, h5]; ring⟩
    · rintro ⟨a, ha, h3, h4, h5⟩
      dsimp only at h3 h4 h5
      exact ⟨a.2.2 j - d, (e _ _).2 ⟨a, ha, by omega, by omega, by ring⟩, by rw [h5]; ring⟩

/-- One place `u`, with the second index `y`. -/
theorem Arcs3.point (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h : Arcs3 K τ R) (hu : K u) (hy : K y) :
    Arcs3 K σ fun j d b => R j (u j) d ∧ b = y j := by
  have hρ : τ * σ = 1 ∨ τ * σ = -1 := by rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  have h1 := ((h.ge C hu).lt C (C.addc hu 1)).comp C hρ hτ (C.sub hy (C.sgn hu hρ))
  have e : τ * (τ * σ) = σ := by rcases hτ with rfl | rfl <;> ring
  rw [e] at h1
  refine h1.congr (.of_forall fun j d b => ?_)
  constructor
  · rintro ⟨h, ⟨⟨h2, h3⟩, h4⟩, h5⟩
    obtain rfl : h = u j := by omega
    exact ⟨h2, by rw [h5]; ring⟩
  · rintro ⟨h2, rfl⟩
    exact ⟨u j, ⟨⟨h2, le_rfl⟩, by omega⟩, by ring⟩

/-- **Arcs give a settled transport.** -/
theorem Arcs3.fixed (hσ : σ = 1 ∨ σ = -1) {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b')
    (h : Arcs3 K σ fun j d b => ∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) :
    Fixed fun j => (transportReversed (S j) (T j), transportSignature (S j) (T j) (transportReversed (S j) (T j))) := by
  obtain ⟨L, h1, h2⟩ := h
  have k1 : ∀ i : Fin L.length, K L[i].1 := fun i => (h1 _ (List.getElem_mem _)).1
  have k2 : ∀ i : Fin L.length, K L[i].2.1 := fun i => (h1 _ (List.getElem_mem _)).2.1
  have k3 : ∀ i : Fin L.length, K L[i].2.2 := fun i => (h1 _ (List.getElem_mem _)).2.2
  have k4 : ∀ i : Fin L.length, K fun j => L[i].2.2 j + 2 * σ * L[i].1 j := fun i =>
    C.congr (C.add (C.add (k3 i) (C.sgn (k1 i) hσ)) (C.sgn (k1 i) hσ)) (.of_forall fun j => by ring)
  refine transport_fixed (A := Fin L.length) hσ (lo := fun i => L[i].1) (hi := fun i => L[i].2.1) (c := fun i => L[i].2.2) hS hT ?_
    (fun i => C.sharp (C.sub (k1 i) (k2 i))) (fun i k => C.sharp (C.sub (k3 i) (k3 k))) (fun i k => C.sharp (C.sub (k2 i) (k2 k)))
    (fun i => C.sharp (k3 i)) (fun i k => C.sharp (C.sub (k4 i) (k4 k))) (fun i => C.sharp (k4 i)) (fun i k => C.sharp (C.sub (k1 i) (k1 k)))
  filter_upwards [h2] with j hj d b
  rw [hj]
  constructor
  · rintro ⟨a, ha, h3⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, hi⟩, h3⟩
  · rintro ⟨i, h3⟩
    exact ⟨_, List.getElem_mem i.2, h3⟩

end CriticalFK.P1647
