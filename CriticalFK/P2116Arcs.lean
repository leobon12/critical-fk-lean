import CriticalFK.P2116Count

/-! P2116: labels as arcs. `Arcs F K 𝒱 κ α β R`: at the places y with α ≤ y < β the numbers d with R y d are V + κ y on finitely many arcs lo ≤ y < hi, whose ends are marked places (class K) and whose offsets V are in 𝒱.
Restriction, gluing, change of the coordinate, and the values which a consumer sees (`Arcs.vals`, `Arcs.point_vals`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open P2115 (Settles)

variable {ι : Type} {F : Filter ι} {K K' : Set (ι → ℤ)} {𝒱 𝒱' 𝒲 : Set (ι → ℤ)} {κ σ : ℤ} {α β γ c : ι → ℤ} {R R' : ι → ℤ → ℤ → Prop}

/-- A class of marked places. -/
structure Marks (F : Filter ι) (K : Set (ι → ℤ)) : Prop where
  congr : ∀ {y y' : ι → ℤ}, y ∈ K → (∀ᶠ j in F, y' j = y j) → y' ∈ K
  add : ∀ {y : ι → ℤ}, y ∈ K → ∀ d : ℤ, (fun j => y j + d) ∈ K
  lt : ∀ {y y' : ι → ℤ}, y ∈ K → y' ∈ K → Settles F fun j => y j < y' j

theorem Marks.le (M : Marks F K) {y y' : ι → ℤ} (h : y ∈ K) (h' : y' ∈ K) : Settles F fun j => y j ≤ y' j :=
  (M.lt h' h).not.congr (.of_forall fun _ => not_lt.symm)
theorem Marks.eq (M : Marks F K) {y y' : ι → ℤ} (h : y ∈ K) (h' : y' ∈ K) : Settles F fun j => y j = y' j :=
  ((M.le h h').and (M.le h' h)).congr (.of_forall fun _ => le_antisymm_iff)
theorem Marks.max (M : Marks F K) {y y' : ι → ℤ} (h : y ∈ K) (h' : y' ∈ K) : (fun j => max (y j) (y' j)) ∈ K := by
  rcases M.le h h' with q | q
  · exact M.congr h' (q.mono fun j h => max_eq_right h)
  · exact M.congr h (q.mono fun j h => max_eq_left (not_le.1 h).le)
theorem Marks.min (M : Marks F K) {y y' : ι → ℤ} (h : y ∈ K) (h' : y' ∈ K) : (fun j => min (y j) (y' j)) ∈ K := by
  rcases M.le h h' with q | q
  · exact M.congr h (q.mono fun j h => min_eq_left h)
  · exact M.congr h' (q.mono fun j h => min_eq_right (not_le.1 h).le)

/-- Begin, end, offset. -/
abbrev Arc (ι : Type) := (ι → ℤ) × (ι → ℤ) × (ι → ℤ)

def OnArc (κ : ℤ) (A : List (Arc ι)) (j : ι) (y d : ℤ) : Prop := ∃ q ∈ A, q.1 j ≤ y ∧ y < q.2.1 j ∧ d = q.2.2 j + κ * y

def Arcs (F : Filter ι) (K 𝒱 : Set (ι → ℤ)) (κ : ℤ) (α β : ι → ℤ) (R : ι → ℤ → ℤ → Prop) : Prop :=
  ∃ A : List (Arc ι), (∀ q ∈ A, q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2 ∈ 𝒱 ∧ ∀ᶠ j in F, α j ≤ q.1 j ∧ q.1 j < q.2.1 j ∧ q.2.1 j ≤ β j) ∧
    ∀ᶠ j in F, ∀ y d, α j ≤ y → y < β j → (R j y d ↔ OnArc κ A j y d)

theorem all_list {T : Type*} {p : T → ι → Prop} : ∀ {A : List T}, (∀ q ∈ A, ∀ᶠ j in F, p q j) → ∀ᶠ j in F, ∀ q ∈ A, p q j
  | [], _ => .of_forall fun _ => by simp
  | q :: A, h => ((h q (by simp)).and (all_list (A := A) fun a ha => h a (List.mem_cons_of_mem _ ha))).mono fun j h => by simpa using h

namespace Arcs

theorem congr (H : Arcs F K 𝒱 κ α β R) (e : ∀ᶠ j in F, ∀ y d, α j ≤ y → y < β j → (R' j y d ↔ R j y d)) : Arcs F K 𝒱 κ α β R' := by
  obtain ⟨A, h1, h2⟩ := H
  exact ⟨A, h1, (h2.and e).mono fun j h y d a b => (h.2 y d a b).trans (h.1 y d a b)⟩

theorem none (e : ∀ᶠ j in F, ∀ y d, α j ≤ y → y < β j → ¬ R j y d) : Arcs F K 𝒱 κ α β R :=
  ⟨[], by simp, e.mono fun j h y d a b => iff_of_false (h y d a b) (by simp [OnArc])⟩

theorem mono (H : Arcs F K 𝒱 κ α β R) (h : ∀ V ∈ 𝒱, V ∈ 𝒱') : Arcs F K 𝒱' κ α β R := by
  obtain ⟨A, h1, h2⟩ := H
  exact ⟨A, fun q hq => ⟨(h1 q hq).1, (h1 q hq).2.1, h _ (h1 q hq).2.2.1, (h1 q hq).2.2.2⟩, h2⟩

theorem congrK {κ' : ℤ} (H : Arcs F K 𝒱 κ α β R) (h : κ' = κ) : Arcs F K 𝒱 κ' α β R := h ▸ H

/-- One arc. -/
theorem one {lo hi V : ι → ℤ} (h1 : lo ∈ K) (h2 : hi ∈ K) (hV : V ∈ 𝒱) (hs : Settles F fun j => lo j < hi j) (hr : ∀ᶠ j in F, α j ≤ lo j ∧ hi j ≤ β j)
    (h : ∀ᶠ j in F, ∀ y d, α j ≤ y → y < β j → (R j y d ↔ lo j ≤ y ∧ y < hi j ∧ d = V j + κ * y)) : Arcs F K 𝒱 κ α β R := by
  rcases hs with hs | hs
  · exact ⟨[(lo, hi, V)], fun q hq => by obtain rfl := List.mem_singleton.1 hq; exact ⟨h1, h2, hV, (hr.and hs).mono fun j h => ⟨h.1.1, h.2, h.1.2⟩⟩, h.mono fun j h y d a b => (h y d a b).trans (by simp [OnArc])⟩
  · exact .none ((h.and hs).mono fun j h y d a b k => by have := (h.1 y d a b).1 k; exact h.2 (by omega))

/-- A smaller region. -/
theorem clamp (M : Marks F K) (H : Arcs F K 𝒱 κ α β R) {α' β' : ι → ℤ} (ha : α' ∈ K) (hb : β' ∈ K) (hr : ∀ᶠ j in F, α j ≤ α' j ∧ β' j ≤ β j) : Arcs F K 𝒱 κ α' β' R := by
  obtain ⟨A, h1, h2⟩ := H
  have key : ∀ A : List (Arc ι), (∀ q ∈ A, q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2 ∈ 𝒱 ∧ ∀ᶠ j in F, α j ≤ q.1 j ∧ q.1 j < q.2.1 j ∧ q.2.1 j ≤ β j) →
      ∃ A' : List (Arc ι), (∀ q ∈ A', q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2 ∈ 𝒱 ∧ ∀ᶠ j in F, α' j ≤ q.1 j ∧ q.1 j < q.2.1 j ∧ q.2.1 j ≤ β' j) ∧
        ∀ᶠ j in F, ∀ y d, α' j ≤ y → y < β' j → (OnArc κ A j y d ↔ OnArc κ A' j y d) := by
    intro A
    induction A with
    | nil => exact fun _ => ⟨[], by simp, .of_forall fun j y d _ _ => .rfl⟩
    | cons q A ih =>
      intro h
      obtain ⟨A', k1, k2⟩ := ih fun a ha => h a (by simp [ha])
      obtain ⟨q1, q2, q3, -⟩ := h q (by simp)
      have m1 := M.max q1 ha
      have m2 := M.min q2 hb
      have ec : ∀ (q : Arc ι) (A : List (Arc ι)) j y d, OnArc κ (q :: A) j y d ↔ (q.1 j ≤ y ∧ y < q.2.1 j ∧ d = q.2.2 j + κ * y) ∨ OnArc κ A j y d := fun q A j y d => by simp [OnArc]
      rcases M.lt m1 m2 with hs | hs
      · refine ⟨(fun j => max (q.1 j) (α' j), fun j => min (q.2.1 j) (β' j), q.2.2) :: A', fun a ha' => ?_, k2.mono fun j k2 y d a b => ?_⟩
        · rcases List.mem_cons.1 ha' with rfl | ha'
          · exact ⟨m1, m2, q3, hs.mono fun j h => ⟨le_max_right _ _, h, min_le_right _ _⟩⟩
          · exact k1 a ha'
        · rw [ec, ec, k2 y d a b]
          refine or_congr_left ?_
          simp only [max_le_iff, lt_min_iff]; tauto
      · refine ⟨A', k1, (k2.and hs).mono fun j ⟨k2, hs⟩ y d a b => ?_⟩
        rw [ec, k2 y d a b]
        refine or_iff_right fun h => hs ?_
        exact lt_of_le_of_lt (max_le h.1 a) (lt_min h.2.1 b)
  obtain ⟨A', k1, k2⟩ := key A h1
  exact ⟨A', k1, (h2.and (k2.and hr)).mono fun j ⟨h2, k2, hr⟩ y d a b => (h2 y d (hr.1.trans a) (b.trans_le hr.2)).trans (k2 y d a b)⟩

/-- Two regions. -/
theorem glue (H : Arcs F K 𝒱 κ α β R) (H' : Arcs F K 𝒱 κ β γ R) (hr : ∀ᶠ j in F, α j ≤ β j ∧ β j ≤ γ j) : Arcs F K 𝒱 κ α γ R := by
  obtain ⟨A, h1, h2⟩ := H
  obtain ⟨A', h1', h2'⟩ := H'
  refine ⟨A ++ A', fun q hq => ?_, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨a, b, c, d⟩ := h1 q hq
      exact ⟨a, b, c, (d.and hr).mono fun j h => ⟨h.1.1, h.1.2.1, h.1.2.2.trans h.2.2⟩⟩
    · obtain ⟨a, b, c, d⟩ := h1' q hq
      exact ⟨a, b, c, (d.and hr).mono fun j h => ⟨h.2.1.trans h.1.1, h.1.2.1, h.1.2.2⟩⟩
  · filter_upwards [h2, h2', all_list fun q hq => (h1 q hq).2.2.2, all_list fun q hq => (h1' q hq).2.2.2] with j a b c d y e h3 h4
    have ap : OnArc κ (A ++ A') j y e ↔ OnArc κ A j y e ∨ OnArc κ A' j y e := by simp [OnArc, or_and_right, exists_or]
    rw [ap]
    by_cases h5 : y < β j
    · rw [a y e h3 h5]
      exact (or_iff_left fun ⟨q, hq, h6, _⟩ => by have := d q hq; omega).symm
    · rw [b y e (not_lt.1 h5) h4]
      exact (or_iff_right fun ⟨q, hq, _, h6, _⟩ => by have := c q hq; omega).symm

/-- The coordinate y = y' + c. -/
theorem slide (M' : Marks F K') (H : Arcs F K 𝒱 κ α β R) (M : Marks F K) (hK : ∀ y ∈ K, (∀ᶠ j in F, α j ≤ y j ∧ y j < β j) → (fun j => y j - c j) ∈ K')
    (hV : ∀ V ∈ 𝒱, (fun j => V j + κ * c j) ∈ 𝒱') {α' β' : ι → ℤ} (hr : ∀ᶠ j in F, α' j = α j - c j ∧ β' j = β j - c j)
    (e : ∀ᶠ j in F, ∀ y d, α' j ≤ y → y < β' j → (R' j y d ↔ R j (y + c j) d)) : Arcs F K' 𝒱' κ α' β' R' := by
  obtain ⟨A, h1, h2⟩ := H
  refine ⟨A.map fun q => (fun j => q.1 j - c j, fun j => q.2.1 j - c j, fun j => q.2.2 j + κ * c j), fun q hq => ?_, ?_⟩
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, b, v, d⟩ := h1 q hq'
    refine ⟨hK _ a (d.mono fun j h => ⟨h.1, by omega⟩), M'.congr (M'.add (hK _ (M.add b (-1)) (d.mono fun j h => ⟨by omega, by omega⟩)) 1) (.of_forall fun j => by dsimp only; ring), hV _ v, ?_⟩
    exact (d.and hr).mono fun j h => by dsimp only; omega
  · filter_upwards [h2, e, hr] with j a b r y d h3 h4
    rw [b y d h3 h4, a _ d (by omega) (by omega)]
    constructor
    · rintro ⟨q, hq, h5, h6, h7⟩
      exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [h7]; ring⟩
    · rintro ⟨q', hq', h5, h6, h7⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      dsimp only at h5 h6 h7
      exact ⟨q, hq, by omega, by omega, by rw [h7]; ring⟩

/-- The coordinate y = c - y'. -/
theorem flip (M' : Marks F K') (H : Arcs F K 𝒱 κ α β R) (M : Marks F K) (hK : ∀ y ∈ K, (∀ᶠ j in F, α j ≤ y j ∧ y j < β j) → (fun j => c j - y j) ∈ K')
    (hV : ∀ V ∈ 𝒱, (fun j => V j + κ * c j) ∈ 𝒱') {κ' : ℤ} (hκ : κ' = -κ) {α' β' : ι → ℤ} (hr : ∀ᶠ j in F, α' j = c j - β j + 1 ∧ β' j = c j - α j + 1)
    (e : ∀ᶠ j in F, ∀ y d, α' j ≤ y → y < β' j → (R' j y d ↔ R j (c j - y) d)) : Arcs F K' 𝒱' κ' α' β' R' := by
  subst hκ
  obtain ⟨A, h1, h2⟩ := H
  refine ⟨A.map fun q => (fun j => c j - q.2.1 j + 1, fun j => c j - q.1 j + 1, fun j => q.2.2 j + κ * c j), fun q hq => ?_, ?_⟩
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, b, v, d⟩ := h1 q hq'
    refine ⟨M'.congr (hK _ (M.add b (-1)) (d.mono fun j h => ⟨by omega, by omega⟩)) (.of_forall fun j => by dsimp only; ring), M'.add (hK _ a (d.mono fun j h => ⟨h.1, by omega⟩)) 1, hV _ v, ?_⟩
    exact (d.and hr).mono fun j h => by dsimp only; omega
  · filter_upwards [h2, e, hr] with j a b r y d h3 h4
    rw [b y d h3 h4, a _ d (by omega) (by omega)]
    constructor
    · rintro ⟨q, hq, h5, h6, h7⟩
      exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [h7]; ring⟩
    · rintro ⟨q', hq', h5, h6, h7⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      dsimp only at h5 h6 h7
      exact ⟨q, hq, by omega, by omega, by rw [h7]; ring⟩

/-- **The values of a consumer which reads a region.** The place y has the number w + ε y there, which is 0 only at y₀. -/
theorem vals (M : Marks F K) (H : Arcs F K 𝒱 κ α β R) {ε : ℤ} (hε : ε = σ * κ) (h1 : ε = 1 ∨ ε = -1) {w y₀ : ι → ℤ} (h0 : y₀ ∈ K) (hw : ∀ᶠ j in F, w j + ε * y₀ j = 0)
    (hV : ∀ V ∈ 𝒱, (fun j => w j - σ * V j) ∈ 𝒲) {C : ι → ℤ → ℤ → Prop} (hC : ∀ᶠ j in F, ∀ d b, C j d b ↔ ∃ y, α j ≤ y ∧ y < β j ∧ R j y d ∧ b = w j + ε * y) : Vals F σ 𝒲 C := by
  obtain ⟨A, a1, a2⟩ := H
  refine (Vals.gather (R := fun q j d b => ∃ y, q.1 j ≤ y ∧ y < q.2.1 j ∧ d = q.2.2 j + κ * y ∧ b = w j + ε * y) A fun q hq => ?_).congr ?_
  · obtain ⟨k1, k2, k3, k4⟩ := a1 q hq
    refine Vals.one (E := fun _ => True) (N := fun j => ¬ (q.1 j = y₀ j ∧ q.2.1 j = y₀ j + 1)) (Settles.const True) ((M.eq k1 h0).and (M.eq k2 (M.add h0 1))).not (hV _ k3) ?_
    filter_upwards [k4, hw] with j k hw
    refine ⟨?_, fun _ => ⟨_, _, q.1 j, le_rfl, k.2.1, rfl, rfl⟩, fun hn => ?_⟩
    · rintro d b ⟨y, h3, h4, rfl, rfl⟩
      refine ⟨trivial, by rw [hε]; ring, fun hb hn => hb ?_⟩
      obtain rfl : y = y₀ j := by omega
      exact hw
    · by_cases h5 : q.1 j = y₀ j
      · refine ⟨_, _, ⟨q.1 j + 1, by omega, by have := k.2.1; by_contra h6; exact hn ⟨h5, by omega⟩, rfl, rfl⟩, ?_⟩
        rcases h1 with rfl | rfl <;> omega
      · refine ⟨_, _, ⟨q.1 j, le_rfl, k.2.1, rfl, rfl⟩, ?_⟩
        rcases h1 with rfl | rfl <;> omega
  · filter_upwards [hC, a2, all_list fun q hq => (a1 q hq).2.2.2] with j a b c' d e
    rw [a]
    constructor
    · rintro ⟨y, h3, h4, h5, h6⟩
      obtain ⟨q, hq, h7, h8, h9⟩ := (b y d h3 h4).1 h5
      exact ⟨q, hq, y, h7, h8, h9, h6⟩
    · rintro ⟨q, hq, y, h7, h8, h9, h6⟩
      have := c' q hq
      exact ⟨y, by omega, by omega, (b y d (by omega) (by omega)).2 ⟨q, hq, h7, h8, h9⟩, h6⟩

/-- **One place**, with the number b₀. -/
theorem point_vals (M : Marks F K) (H : Arcs F K 𝒱 κ α β R) {y b₀ : ι → ℤ} (hy : y ∈ K) (hr : ∀ᶠ j in F, α j ≤ y j ∧ y j < β j) (hb : Settles F fun j => b₀ j ≠ 0)
    (hV : ∀ V ∈ 𝒱, (fun j => b₀ j - σ * (V j + κ * y j)) ∈ 𝒲) {C : ι → ℤ → ℤ → Prop} (hC : ∀ᶠ j in F, ∀ d b, C j d b ↔ R j (y j) d ∧ b = b₀ j) : Vals F σ 𝒲 C := by
  obtain ⟨A, a1, a2⟩ := H
  refine (Vals.gather (R := fun q j d b => (q.1 j ≤ y j ∧ y j < q.2.1 j) ∧ d = q.2.2 j + κ * y j ∧ b = b₀ j) A fun q hq => ?_).congr ?_
  · obtain ⟨k1, k2, k3, k4⟩ := a1 q hq
    refine Vals.one ((M.le k1 hy).and (M.lt hy k2)) (((M.le k1 hy).and (M.lt hy k2)).and hb) (hV _ k3) (.of_forall fun j => ?_)
    refine ⟨?_, fun h => ⟨_, _, h, rfl, rfl⟩, fun h => ⟨_, _, ⟨h.1, rfl, rfl⟩, h.2⟩⟩
    rintro d b ⟨h, rfl, rfl⟩
    exact ⟨h, rfl, fun h' => ⟨h, h'⟩⟩
  · filter_upwards [hC, a2, hr] with j a b r d e
    rw [a, b _ d r.1 r.2]
    constructor
    · rintro ⟨⟨q, hq, h7, h8, h9⟩, h6⟩; exact ⟨q, hq, ⟨h7, h8⟩, h9, h6⟩
    · rintro ⟨q, hq, ⟨h7, h8⟩, h9, h6⟩; exact ⟨⟨q, hq, h7, h8, h9⟩, h6⟩

/-- Whether a place has a number settles. -/
theorem at_settles (M : Marks F K) (H : Arcs F K 𝒱 κ α β R) {y : ι → ℤ} (hy : y ∈ K) (hr : ∀ᶠ j in F, α j ≤ y j ∧ y j < β j) : Settles F fun j => ∃ d, R j (y j) d := by
  obtain ⟨A, a1, a2⟩ := H
  refine (settles_list A (E := fun q j => q.1 j ≤ y j ∧ y j < q.2.1 j) fun q hq => (M.le (a1 q hq).1 hy).and (M.lt hy (a1 q hq).2.1)).congr ?_
  filter_upwards [a2, hr] with j b r
  constructor
  · rintro ⟨d, h⟩; obtain ⟨q, hq, h7, h8, _⟩ := (b _ d r.1 r.2).1 h; exact ⟨q, hq, h7, h8⟩
  · rintro ⟨q, hq, h7, h8⟩; exact ⟨_, (b _ _ r.1 r.2).2 ⟨q, hq, h7, h8, rfl⟩⟩

end Arcs
end CriticalFK.P2116
