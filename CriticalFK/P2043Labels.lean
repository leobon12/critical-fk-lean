import CriticalFK.P2043Tied
import CriticalFK.P2043Count

/-! P2043, part 4: **the labels of tied addresses** (`label_same`): a target of the one caller and the target of the same rank (among the targets in P) of the other caller have the same label. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (nodeAt signOf sourceOf lifeOf sideOf perimOf core kept remains offset)

/-- The target i of the caller n lies in P. -/
def InP (P : Window) (w : Full) (n i : ℕ) : Prop := aim w.2 n i ∈ onSphere P

/-- **Kept**: a target of the caller is on the rim of the cell of an address exactly if it is a point of the closed cell. -/
def Kept (w : Full) (V : Visits) : Prop := ∀ a i, (V a).label w.2.1 i < 1 ↔ aim w.2 (V a).caller i ∈ core .marks w.1.1 a

theorem local_iff (P : Window) (w : Full) (n k : ℕ) (x : Sph) :
    P598.localTarget w.2.1 n P k = some x ↔ ∃ i, InP P w n i ∧ Nat.count (InP P w n) i = k ∧ aim w.2 n i = x := by
  unfold P598.localTarget
  have hc : ∀ i, ((List.range i).filter fun l => decide (S11.targetPoint (P598.alone w.2.1) 0 n l ∈ onSphere P)).length = Nat.count (InP P w n) i := fun i => by
    rw [range_count]
    simp only [decide_eq_true_eq]; rfl
  simp only [hc]
  split_ifs with h
  · obtain ⟨h1,h2⟩ := h.choose_spec
    constructor
    · intro e; exact ⟨_,h1,h2,Option.some.inj e⟩
    · rintro ⟨i,k1,k2,rfl⟩
      have : h.choose = i := rank_inj (S := InP P w n) h1 k1 (h2.trans k2.symm)
      rw [this]; rfl
  · exact ⟨fun e => (by cases e),fun ⟨i,k1,k2,_⟩ => absurd ⟨i,k1,k2⟩ h⟩

/-- Equal lists of targets in P: the targets are matched by rank, and matched targets are one point. -/
theorem lists {P : Window} {w w' : Full} {n m : ℕ} (h : ∀ i, P598.localTarget w.2.1 n P i = P598.localTarget w'.2.1 m P i) :
    Even (InP P w n) (InP P w' m) ∧ ∀ i j, Rel (InP P w n) (InP P w' m) i j → aim w.2 n i = aim w'.2 m j := by
  constructor
  · intro k
    constructor
    · rintro ⟨i,hi,hk⟩
      obtain ⟨j,h1,h2,-⟩ := (local_iff P w' m k _).1 ((h k).symm.trans ((local_iff P w n k _).2 ⟨i,hi,hk,rfl⟩))
      exact ⟨j,h1,h2⟩
    · rintro ⟨j,hj,hk⟩
      obtain ⟨i,h1,h2,-⟩ := (local_iff P w n k _).1 ((h k).trans ((local_iff P w' m k _).2 ⟨j,hj,hk,rfl⟩))
      exact ⟨i,h1,h2⟩
  · rintro i j ⟨h1,h2,h3⟩
    obtain ⟨l,k1,k2,k3⟩ := (local_iff P w' m _ _).1 ((h _).symm.trans ((local_iff P w n _ _).2 ⟨i,h1,rfl,rfl⟩))
    rw [← k3, rank_inj k1 h2 (k2.trans h3)]

theorem label_le (V : K13.Visit) (σ : K13.Slice) (i : ℕ) : V.label σ i ≤ 1 ∧ 0 ≤ V.label σ i := by
  unfold K13.Visit.label
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨(Int.fract_lt_one _).le,Int.fract_nonneg _⟩

section One
variable {w : Full} {V : Visits} {a : S12.Address} {p : S12.PrimaryNode}

/-- At the start every place on the rim is left. -/
theorem remains_zero (h : (V a).Shows w.2.1 a p) (hF : Finish w V) (i : ℕ) : remains p 0 i = offset p i := by
  have := remains_eq h hF (s := 0) (by rw [add_zero]; exact hF.starts a) i
  rw [add_zero] at this
  rw [this, offset_eq h hF]

theorem offset_some (h : (V a).Shows w.2.1 a p) (i : ℕ) : (offset p i).isSome = true ↔ (V a).label w.2.1 i < 1 := by
  unfold offset
  rw [h.labels i]
  dsimp only
  split_ifs with h1 <;> simp [h1]

theorem kept_at (h : (V a).Shows w.2.1 a p) (hF : Finish w V) (hK : Kept w V) {C : Set Sph} (hC : core .marks w.1.1 a = C) {i : ℕ}
    (hi : aim w.2 (V a).caller i ∈ C) : kept p 0 (Nat.count (fun i => aim w.2 (V a).caller i ∈ C) i) = offset p i := by
  have hs : ∀ i, (remains p 0 i).isSome = true ↔ aim w.2 (V a).caller i ∈ C := fun i => by
    rw [remains_zero h hF, offset_some h, hK a i, hC]
  unfold kept
  simp only [range_count, hs]
  have hx : ∃ j, aim w.2 (V a).caller j ∈ C ∧ Nat.count (fun i => aim w.2 (V a).caller i ∈ C) j = Nat.count (fun i => aim w.2 (V a).caller i ∈ C) i := ⟨i,hi,rfl⟩
  rw [dite_eq_left hx, rank_inj hx.choose_spec.1 hi hx.choose_spec.2, remains_zero h hF]
end One

section Two
variable {P O : Window} {w w' : Full} {V V' : Visits} {a b : S12.Address} {H : ℝ≥0}

/-- **Matched targets have the same label.** -/
theorem label_same (hr : Read P O w V w' V' a b H) (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hK : Kept w V) (hK' : Kept w' V')
    (hP : core .marks w.1.1 a ⊆ onSphere P) {p q : S12.PrimaryNode} (hp : nodeAt w.1.1 a = some p) (hq : nodeAt w'.1.1 b = some q)
    (hs : ∀ k t, sideOf p k t = sideOf q k t) (hk : ∀ i, kept p 0 i = kept q 0 i) (ho : sourceOf p = sourceOf q) {i j : ℕ}
    (hij : Rel (InP P w (V a).caller) (InP P w' (V' b).caller) i j) : (V a).label w.2.1 i = (V' b).label w'.2.1 j := by
  obtain ⟨p₀,hp₀,hsh⟩ := node_shows h.tour a
  obtain ⟨q₀,hq₀,hsh'⟩ := node_shows h'.tour b
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  obtain rfl := Option.some.inj (hq₀.symm.trans hq)
  have hc := hr.core h h' hF hF'
  obtain ⟨hE,hA⟩ := lists hr.targets
  have hR : ∀ i j, Rel (InP P w (V a).caller) (InP P w' (V' b).caller) i j →
      (aim w.2 (V a).caller i ∈ core .marks w.1.1 a ↔ aim w'.2 (V' b).caller j ∈ core .marks w.1.1 a) := fun i j h => by rw [hA i j h]
  by_cases hi : aim w.2 (V a).caller i ∈ core .marks w.1.1 a
  · have hj := (hR i j hij).1 hi
    have e := hij.sub (S' := fun i => aim w.2 (V a).caller i ∈ core .marks w.1.1 a) (T' := fun j => aim w'.2 (V' b).caller j ∈ core .marks w.1.1 a)
      hE (fun i h => hP h) (fun j h => hP h) hR hi
    have e1 := kept_at hsh hF hK rfl hi
    have e2 := kept_at hsh' hF' hK' hc.symm hj
    have e3 : offset p₀ i = offset q₀ j := by rw [← e1, ← e2, ← e.2.2]; exact hk _
    have l1 := (hK a i).2 hi
    have l2 := (hK' b j).2 (hc ▸ hj)
    have hpos := (perim_pos hsh hF).ne'
    have hpe : perimOf p₀ = perimOf q₀ := by unfold perimOf; rw [hs, hs]
    unfold offset at e3
    rw [hsh.labels i, hsh'.labels j] at e3
    dsimp only at e3
    rw [ite_eq_left l1, ite_eq_left l2, ho, hpe, hs] at e3
    rw [hpe] at hpos
    have e4 := mul_right_cancel₀ hpos (sub_left_injective (Option.some.inj e3))
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.1 e4
    have z1 := (label_le (V a) w.2.1 i).2
    have z2 := (label_le (V' b) w'.2.1 j).2
    have hz' : (V a).label w.2.1 i - (V' b).label w'.2.1 j = z := by linarith
    have : z = 0 := by
      have a1 : (z : ℝ) < 1 := by linarith
      have a2 : (-1 : ℝ) < z := by linarith
      have a3 : z < 1 := by exact_mod_cast a1
      have a4 : -1 < z := by exact_mod_cast a2
      omega
    rw [this, Int.cast_zero] at hz'
    linarith
  · have hj := fun x => hi ((hR i j hij).2 x)
    have l1 := fun x => hi ((hK a i).1 x)
    have l2 := fun x => hj (hc ▸ (hK' b j).1 x)
    rw [le_antisymm (label_le _ _ _).1 (not_lt.1 l1), le_antisymm (label_le _ _ _).1 (not_lt.1 l2)]

end Two
end CriticalFK.P2043
#print axioms CriticalFK.P2043.label_same
