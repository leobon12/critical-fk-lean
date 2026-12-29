import CriticalFK.P582Geometry

/-! Every move of a core lies in exactly one item: a half shell, a chunk, a forced
move, or the rest of one window. The true oscillation of a core is at most the sum
of the amplitudes of the items inside it. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P582
open S22

variable {n e k w f H : ℕ} {p : IntegrationPlan n e k w f H} (L : Layout p)

namespace Layout

/-- The window `i` lies in the core of `j`. -/
def below (i j : Fin w) : Prop := i ≠ j ∧ L.cl j ≤ L.wl i ∧ L.wr i ≤ L.cr j

def right (i : Fin w) : Finset (Fin H) := moves H (L.cr i) (L.wr i)
def left (i : Fin w) : Finset (Fin H) := moves H (L.wl i) (L.cl i)
def chunk (l : Fin k) : Finset (Fin H) := moves H (L.xl l) (L.xr l)

/-- The ordinary moves of the core of `i` outside all windows inside it. -/
def rest (i : Fin w) : Finset (Fin H) := (moves H (L.cl i) (L.cr i)).filter fun m =>
  (∀ l, m ∉ L.chunk l) ∧ (∀ t, m ≠ p.forcedTime t) ∧
    ∀ j, L.below j i → m ∉ moves H (L.wl j) (L.wr j)

/-- `i` is the smallest window whose core contains the chunk, or the forced move. -/
def ownsChunk (i : Fin w) (l : Fin k) : Prop :=
  (L.cl i ≤ L.xl l ∧ L.xr l ≤ L.cr i) ∧
    ∀ j, L.below j i → ¬ (L.cl j ≤ L.xl l ∧ L.xr l ≤ L.cr j)
def ownsForced (i : Fin w) (t : Fin f) : Prop :=
  (L.cl i ≤ (p.forcedTime t).val ∧ (p.forcedTime t).val < L.cr i) ∧
    ∀ j, L.below j i → ¬ (L.cl j ≤ (p.forcedTime t).val ∧ (p.forcedTime t).val < L.cr j)

abbrev Item (w k f : ℕ) := Fin w ⊕ Fin w ⊕ Fin w ⊕ Fin k ⊕ Fin f

def item : Item w k f → Finset (Fin H)
  | .inl i => L.right i
  | .inr (.inl i) => L.left i
  | .inr (.inr (.inl i)) => L.rest i
  | .inr (.inr (.inr (.inl l))) => L.chunk l
  | .inr (.inr (.inr (.inr t))) => {p.forcedTime t}

variable {L}

theorem below_trans {i j l : Fin w} (hne : i ≠ l) (h1 : L.below i j) (h2 : L.below j l) :
    L.below i l := by
  have := (L.isWin j).h1; have := (L.isWin j).h3
  exact ⟨hne, by have := h1.2; have := h2.2; omega, by have := h1.2; have := h2.2; omega⟩

theorem nest {i j : Fin w} {m : ℕ} (hi : L.wl i ≤ m ∧ m < L.wr i) (hj : L.wl j ≤ m ∧ m < L.wr j) :
    i = j ∨ L.below i j ∨ L.below j i := by
  by_cases h : i = j
  · exact .inl h
  · rcases L.pair i j h with h1 | h1 | h1 | h1
    · omega
    · omega
    · exact .inr (.inl ⟨h, h1⟩)
    · exact .inr (.inr ⟨Ne.symm h, h1⟩)

variable {r₀ κ : ℝ}

/-- A window inside a core has a finer level. -/
theorem below_level (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {i j : Fin w} (h : L.below i j) :
    (p.tests j).level < (p.tests i).level := by
  by_contra! hle
  have hi := L.isWin i
  have hj := L.isWin j
  have hT : 0 ≤ p.scales.T := by
    have h1 : 0 < inn p i := by linarith [inn_large hv i]
    have h2 : (0 : ℝ) < p.scales.R := by
      exact_mod_cast (show 0 < p.scales.R by have := hv.1; omega)
    exact ((div_pos_iff_of_pos_right (pow_pos h2 _)).mp h1).le
  have h1 : rad p j ≤ rad p i := P421.scale_antitone p.scales hv.1 hT hle
  have h2 := rad_ge hv h0 j
  have h3 := hi.len.1.1
  have h4 := hj.coreLen
  have h5 := inn_large hv j
  have h6 : ((L.wr i - L.cr i : ℕ) : ℝ) ≤ (L.cr j - L.cl j : ℕ) := by
    exact_mod_cast (show L.wr i - L.cr i ≤ L.cr j - L.cl j by
      have := h.2; have := hi.h1; have := hi.h2; omega)
  linarith

theorem below_scale (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {i j : Fin w} (h : L.below i j) :
    rad p i ≤ inn p j := by
  have hT : 0 ≤ p.scales.T := by
    have h1 : 0 < inn p i := by linarith [inn_large hv i]
    have h2 : (0 : ℝ) < p.scales.R := by
      exact_mod_cast (show 0 < p.scales.R by have := hv.1; omega)
    exact ((div_pos_iff_of_pos_right (pow_pos h2 _)).mp h1).le
  exact P421.scale_antitone p.scales hv.1 hT (below_level hv h0 h)

theorem below_trans' (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i j l : Fin w)
    (h1 : L.below i j) (h2 : L.below j l) : L.below i l :=
  below_trans (by
    rintro rfl
    have := below_level hv h0 h1; have := below_level hv h0 h2; omega) h1 h2

theorem below_forest (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i j l : Fin w)
    (h1 : L.below i j) (h2 : L.below i l) : j = l ∨ L.below j l ∨ L.below l j := by
  have hi := L.isWin i
  have hj := L.isWin j
  have hl := L.isWin l
  have h3 : L.cr i < L.wr i := by
    have h4 := hi.len.1.1
    have h5 := rad_ge hv h0 i
    have h6 := inn_large hv i
    by_contra! h7
    rw [Nat.sub_eq_zero_of_le h7, Nat.cast_zero] at h4
    linarith
  have := h1.2; have := h2.2; have := hi.h1; have := hi.h2
  have := hj.h1; have := hj.h3; have := hl.h1; have := hl.h3
  exact nest (m := L.wl i) (by omega) (by omega)

theorem owner_chunk_unique (l : Fin k) {i j : Fin w} (hi : L.ownsChunk i l)
    (hj : L.ownsChunk j l) : i = j := by
  have := L.chunkLen l; have := hi.1; have := hj.1
  have := (L.isWin i).h1; have := (L.isWin i).h3
  have := (L.isWin j).h1; have := (L.isWin j).h3
  rcases nest (L := L) (i := i) (j := j) (m := L.xl l) (by omega) (by omega) with h | h | h
  · exact h
  · exact absurd hi.1 (hj.2 i h)
  · exact absurd hj.1 (hi.2 j h)

theorem owner_forced_unique (t : Fin f) {i j : Fin w} (hi : L.ownsForced i t)
    (hj : L.ownsForced j t) : i = j := by
  have := hi.1; have := hj.1
  have := (L.isWin i).h1; have := (L.isWin i).h3
  have := (L.isWin j).h1; have := (L.isWin j).h3
  rcases nest (L := L) (i := i) (j := j) (m := (p.forcedTime t).val) (by omega) (by omega)
    with h | h | h
  · exact h
  · exact absurd hi.1 (hj.2 i h)
  · exact absurd hj.1 (hi.2 j h)

theorem item_unique (hinj : Function.Injective p.forcedTime) {m : Fin H} :
    ∀ {a b : Item w k f}, m ∈ L.item a → m ∈ L.item b → a = b := by
  have hW (i) : L.wl i ≤ L.cl i ∧ L.cl i ≤ L.cr i ∧ L.cr i ≤ L.wr i :=
    ⟨(L.isWin i).h1, (L.isWin i).h2, (L.isWin i).h3⟩
  -- two shells
  have hrr (i j) (h1 : m ∈ L.right i ∨ m ∈ L.left i) (h2 : m ∈ L.right j ∨ m ∈ L.left j) :
      i = j := by
    simp only [right, left, mem_moves] at h1 h2
    have := hW i; have := hW j
    rcases nest (L := L) (i := i) (j := j) (m := m.val) (by omega) (by omega) with h | h | h
    · exact h
    · have := h.2; omega
    · have := h.2; omega
  have hrl (i j) (h1 : m ∈ L.right i) (h2 : m ∈ L.left j) : False := by
    obtain rfl := hrr i j (.inl h1) (.inr h2)
    simp only [right, left, mem_moves] at h1 h2
    have := hW i; omega
  have hsr (i j) (h1 : m ∈ L.right i ∨ m ∈ L.left i) (h2 : m ∈ L.rest j) : False := by
    simp only [right, left, rest, Finset.mem_filter, mem_moves] at h1 h2
    have := hW i; have := hW j
    rcases nest (L := L) (i := i) (j := j) (m := m.val) (by omega) (by omega) with h | h | h
    · subst h; omega
    · exact h2.2.2.2 i h (by omega)
    · have := h.2; omega
  have hsc (i l) (h1 : m ∈ L.right i ∨ m ∈ L.left i) (h2 : m ∈ L.chunk l) : False := by
    simp only [right, left, chunk, mem_moves] at h1 h2
    have := hW i; have := L.chunkWin l i; omega
  have hsf (i t) (h1 : m ∈ L.right i ∨ m ∈ L.left i) (h2 : m = p.forcedTime t) : False := by
    subst h2
    simp only [right, left, mem_moves] at h1
    have := hW i; have := L.forcedWin t i; omega
  have hee (i j) (h1 : m ∈ L.rest i) (h2 : m ∈ L.rest j) : i = j := by
    simp only [rest, Finset.mem_filter, mem_moves] at h1 h2
    have := hW i; have := hW j
    rcases nest (L := L) (i := i) (j := j) (m := m.val) (by omega) (by omega) with h | h | h
    · exact h
    · exact absurd (by omega) (h2.2.2.2 i h)
    · exact absurd (by omega) (h1.2.2.2 j h)
  have hec (i l) (h1 : m ∈ L.rest i) (h2 : m ∈ L.chunk l) : False :=
    (Finset.mem_filter.mp h1).2.1 l h2
  have hef (i t) (h1 : m ∈ L.rest i) (h2 : m = p.forcedTime t) : False :=
    (Finset.mem_filter.mp h1).2.2.1 t h2
  have hcc (l q) (h1 : m ∈ L.chunk l) (h2 : m ∈ L.chunk q) : l = q := by
    by_contra h
    simp only [chunk, mem_moves] at h1 h2
    have := L.chunkPair l q h; omega
  have hcf (l t) (h1 : m ∈ L.chunk l) (h2 : m = p.forcedTime t) : False := by
    subst h2
    simp only [chunk, mem_moves] at h1
    have := L.forcedChunk t l; omega
  rintro (i | i | i | l | t) (j | j | j | q | u) h1 h2 <;>
    simp only [item, Finset.mem_singleton] at h1 h2
  · rw [hrr i j (.inl h1) (.inl h2)]
  · exact (hrl i j h1 h2).elim
  · exact (hsr i j (.inl h1) h2).elim
  · exact (hsc i q (.inl h1) h2).elim
  · exact (hsf i u (.inl h1) h2).elim
  · exact (hrl j i h2 h1).elim
  · rw [hrr i j (.inr h1) (.inr h2)]
  · exact (hsr i j (.inr h1) h2).elim
  · exact (hsc i q (.inr h1) h2).elim
  · exact (hsf i u (.inr h1) h2).elim
  · exact (hsr j i (.inl h2) h1).elim
  · exact (hsr j i (.inr h2) h1).elim
  · rw [hee i j h1 h2]
  · exact (hec i q h1 h2).elim
  · exact (hef i u h1 h2).elim
  · exact (hsc j l (.inl h2) h1).elim
  · exact (hsc j l (.inr h2) h1).elim
  · exact (hec j l h2 h1).elim
  · rw [hcc l q h1 h2]
  · exact (hcf l u h1 h2).elim
  · exact (hsf j t (.inl h2) h1).elim
  · exact (hsf j t (.inr h2) h1).elim
  · exact (hef j t h2 h1).elim
  · exact (hcf q t h2 h1).elim
  · rw [hinj (h1.symm.trans h2)]

theorem item_disjoint (hinj : Function.Injective p.forcedTime) {a b : Item w k f} (h : a ≠ b) :
    Disjoint (L.item a) (L.item b) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => h (item_unique hinj h1 h2)

/-- The window itself and all windows in its core. -/
def under (L : Layout p) (i : Fin w) : Finset (Fin w) :=
  Finset.univ.filter fun j => j = i ∨ L.below j i

/-- Among the windows under `i` with some property there is a finest one. -/
theorem finest (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {i : Fin w} (Q : Fin w → Prop) (hQ : Q i) :
    ∃ j ∈ L.under i, Q j ∧ ∀ l, L.below l j → ¬ Q l := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image ((L.under i).filter Q)
    (fun j => (p.tests j).level) ⟨i, by simp [under, hQ]⟩
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
  refine ⟨j, hj1, hj2, fun l hl hQl => ?_⟩
  have h1 : l ∈ L.under i := by
    simp only [under, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 ⊢
    rcases hj1 with rfl | hj1
    · exact .inr hl
    · exact .inr (below_trans' hv h0 _ _ _ hl hj1)
  have := hm l (Finset.mem_filter.mpr ⟨h1, hQl⟩)
  have := below_level hv h0 hl
  omega

theorem item_cover (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {i : Fin w} {m : Fin H}
    (hm : m ∈ moves H (L.cl i) (L.cr i)) : ∃ a, m ∈ L.item a := by
  by_cases h1 : ∃ l, m ∈ L.chunk l
  · obtain ⟨l, hl⟩ := h1; exact ⟨.inr (.inr (.inr (.inl l))), hl⟩
  by_cases h2 : ∃ t, m = p.forcedTime t
  · obtain ⟨t, ht⟩ := h2; exact ⟨.inr (.inr (.inr (.inr t))), Finset.mem_singleton.mpr ht⟩
  push Not at h1 h2
  rw [mem_moves] at hm
  have := (L.isWin i).h1; have := (L.isWin i).h3
  obtain ⟨j, -, hj, hj'⟩ := finest hv h0 (i := i)
    (fun j => m ∈ moves H (L.wl j) (L.wr j)) (mem_moves.mpr (by omega))
  rw [mem_moves] at hj
  by_cases h3 : m.val < L.cl j
  · exact ⟨.inr (.inl j), mem_moves.mpr (by omega)⟩
  by_cases h4 : L.cr j ≤ m.val
  · exact ⟨.inl j, mem_moves.mpr (by omega)⟩
  · exact ⟨.inr (.inr (.inl j)), Finset.mem_filter.mpr ⟨mem_moves.mpr (by omega), h1, h2, hj'⟩⟩

end Layout
end CriticalFK.P582
