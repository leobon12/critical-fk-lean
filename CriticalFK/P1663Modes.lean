import CriticalFK.P1663Defs
import CriticalFK.P1230Rank

/-! P1663: lists of slots: the first target, dead prefixes, and the list of a detached disk. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193

/-- A finite list in front of a sequence. -/
def put (p : List ℕ) (τ : ℕ → ℕ) : ℕ → ℕ := fun j => (p[j]?).getD (τ (j - p.length))

/-- A slot which is never a target: the source or outside. -/
def Dead (k s : ℕ) : Prop := s = 0 ∨ k ≤ s

theorem put_nil (τ : ℕ → ℕ) : put [] τ = τ := by funext j; simp [put]

theorem put_lt {p : List ℕ} {τ : ℕ → ℕ} {j : ℕ} (h : j < p.length) : put p τ j = p[j] := by simp [put, h]
theorem put_add (p : List ℕ) (τ : ℕ → ℕ) (j : ℕ) : put p τ (p.length + j) = τ j := by simp [put]

theorem put_snoc (p : List ℕ) (t : ℕ) (τ : ℕ → ℕ) (σ : ℕ → ℕ) (h0 : σ 0 = t) (h1 : ∀ n, σ (n+1) = τ n) :
    put p σ = put (p ++ [t]) τ := by
  funext j
  rcases lt_trichotomy j p.length with h | rfl | h
  · rw [put_lt h, put_lt (by simp; omega), List.getElem_append_left h]
  · rw [show p.length = p.length + 0 from rfl, put_add, h0, put_lt (by simp)]; simp
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show p.length + i + 1 = p.length + (i + 1) by omega, put_add, h1,
      show p.length + (i + 1) = (p ++ [t]).length + i by simp; omega, put_add]

theorem put_map (f : ℕ → ℕ) (p : List ℕ) (τ : ℕ → ℕ) : (fun j => f (put p τ j)) = put (p.map f) fun j => f (τ j) := by
  funext j
  by_cases h : j < p.length <;> simp [put, h]

theorem slotOf_mode {k : ℕ} (hk : 0 < k) (σ : ℕ → ℕ) (j : ℕ) : slotOf k ((slotMode k σ).2.2.1 j) = min (σ j) k := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  simp only [slotMode, slotOf]
  split_ifs with h
  · rw [div_mul_cancel₀ _ hk', Nat.floor_natCast]
  · rw [one_mul, Nat.floor_natCast]; omega

/-- After a dead prefix the first entry which is alive is the target. -/
theorem aim_put {k t : ℕ} (ht : 0 < t) (htk : t < k) {p : List ℕ} (hp : ∀ s ∈ p, Dead k s) (τ : ℕ → ℕ) :
    aim k (slotMode k (put (p ++ [t]) τ)) = t := by
  have hk : 0 < k := by omega
  have hv : put (p ++ [t]) τ p.length = t := by rw [put_lt (by simp)]; simp
  have hex : ∃ j, 0 < slotOf k ((slotMode k (put (p ++ [t]) τ)).2.2.1 j) ∧ slotOf k ((slotMode k (put (p ++ [t]) τ)).2.2.1 j) < k :=
    ⟨p.length, by rw [slotOf_mode hk, hv]; omega⟩
  unfold aim
  rw [dite_eq_left hex]
  have hf : Nat.find hex = p.length := by
    refine (Nat.find_eq_iff hex).2 ⟨by rw [slotOf_mode hk, hv]; omega, fun j hj => ?_⟩
    rw [slotOf_mode hk, put_lt (by simp; omega), List.getElem_append_left hj]
    rcases hp _ (List.getElem_mem hj) with h | h <;> omega
  rw [hf, slotOf_mode hk, hv]
  omega

theorem spot_dead {b : S08.SideLengths} {s : ℕ} (h : Dead b.perimeter s) : spot b s = none := by
  unfold spot
  rcases h with rfl | h
  · simp
  · unfold S08.SideLengths.perimeter at h ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem spot_target (b : S08.SideLengths) : spot b (b.left + 1) = none := by
  unfold spot
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem childSpot_none {q : Word} {e s : ℕ} (h : spot q.1 s = none) : childSpot q e s = none := by
  unfold childSpot; rw [h]

/-- The slot is one of the detached disk. -/
theorem childSpot_lt {q : Word} {e s s' : ℕ} (h : childSpot q e s = some s') : s' < P909.sizeAt q e := by
  unfold childSpot at h
  split at h
  · rename_i a h' a' j d h1 h2 h3
    split_ifs at h with h4
    obtain ⟨rfl, h5, h6⟩ := h4
    have hs := P1230.size_step h2 (by rw [h3]; rfl)
    have hk := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).2.1 e le_rfl d h3
    rw [hs]
    change s' < j
    cases a <;> simp only [Option.some.injEq, S08.SideLengths.get] at h h5 h6 hk <;> omega
  · cases h

theorem spot_inj {b : S08.SideLengths} {s t : ℕ} {z} (h1 : spot b s = some z) (h2 : spot b t = some z) : s = t := by
  unfold spot at h1 h2
  split_ifs at h1 h2 <;> simp only [Option.some.injEq] at h1 h2 <;> subst h1 <;> simp only [Prod.mk.injEq] at h2 <;>
    first | omega | (exfalso; exact absurd h2.1 (by decide))

theorem childSpot_inj {q : Word} {e s t s' : ℕ} (h1 : childSpot q e s = some s') (h2 : childSpot q e t = some s') : s = t := by
  cases hs : spot q.1 s with
  | none => rw [childSpot_none hs] at h1; cases h1
  | some z =>
    cases ht : spot q.1 t with
    | none => rw [childSpot_none ht] at h2; cases h2
    | some z' =>
      obtain ⟨a, h⟩ := z
      obtain ⟨a', h'⟩ := z'
      unfold childSpot at h1 h2
      rw [hs] at h1
      rw [ht] at h2
      split at h1
      · rename_i a1 b1 a2 j d g1 g2 g3
        cases g1
        simp only [g2, g3] at h2
        split_ifs at h1 h2 with h4 h5
        obtain ⟨rfl, h6, h7⟩ := h4
        obtain ⟨rfl, h8, h9⟩ := h5
        have hk := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a').2.1 e le_rfl d g3
        refine spot_inj hs (ht.trans ?_)
        congr 2
        cases a' <;> simp only [Option.some.injEq, S08.SideLengths.get] at h1 h2 h6 h7 h8 h9 hk <;> omega
      · cases h1

/-- The slot of a label in the detached disk `e` (its perimeter: outside). -/
def pass (k : ℕ) (q : Word) (e s : ℕ) : ℕ := (childSpot q e (min s k)).getD (P909.sizeAt q e)

/-- The entry data of a detached disk: a birth, or the list which is passed on. -/
theorem childMode_eq {k : ℕ} (hk : 0 < k) (σ : ℕ → ℕ) (q : Word) (e : ℕ) : childMode k (slotMode k σ) q e =
    if ∃ j, (childSpot q e (min (σ j) k)).isSome then slotMode (P909.sizeAt q e) fun j => pass k q e (σ j)
    else (true, signOf q e, freshMode.2.2) := by
  unfold childMode
  simp only [slotOf_mode hk]
  split_ifs with h
  · unfold slotMode pass
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · dsimp only
      rcases Option.eq_none_or_eq_some (childSpot q e (min (σ j) k)) with hs | ⟨s, hs⟩
      · simp [hs]
      · simp [hs, childSpot_lt hs]
    · have hm : ∀ i, min ((childSpot q e (min (σ i) k)).getD (P909.sizeAt q e)) (P909.sizeAt q e) =
          (childSpot q e (min (σ i) k)).getD (P909.sizeAt q e) := fun i => by
        cases hs : childSpot q e (min (σ i) k) with
        | none => simp
        | some s => simpa using (childSpot_lt hs).le
      dsimp only
      rw [hm, hm]
  · rfl

theorem pass_dead {k : ℕ} {q : Word} {e s : ℕ} (hk : q.1.perimeter = k) (h : Dead k s ∨ s = q.1.left + 1) :
    pass k q e s = P909.sizeAt q e := by
  unfold pass
  rw [childSpot_none, Option.getD_none]
  rcases h with h | rfl
  · refine spot_dead ?_
    rw [hk]
    unfold Dead at *
    omega
  · rw [min_eq_left (by rw [← hk]; unfold S08.SideLengths.perimeter; omega)]
    exact spot_target _

end CriticalFK.P1663
