import CriticalFK.P1158Lift
import CriticalFK.P659Located
import CriticalFK.P480Mass

/-! P1612: a filling D inside of a map is replaced by F. `Tw`: the two maps agree outside (ρ relates the darts
which are not inside of D); `Tw.lift`: the same after both maps are glued into a larger piece. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490

/-- The two maps on Y and Y' agree outside of the disks D and F. -/
structure Tw (D F : Filling) {Y Y' : Type} (fl nx : Y → Y) (cr : Y → Prop) (fl' nx' : Y' → Y') (cr' : Y' → Prop)
    (ι : DiskDart D.2 → Y) (ι' : DiskDart F.2 → Y') (ρ : Y → Y' → Prop) : Prop where
  left : ∀ a, (∃ a', ρ a a') ↔ ¬ ∃ b, ι b = a ∧ ¬ Slot D.2 b
  right : ∀ a', (∃ a, ρ a a') ↔ ¬ ∃ b, ι' b = a' ∧ ¬ Slot F.2 b
  one : ∀ a b a' b', ρ a a' → ρ b b' → (a = b ↔ a' = b')
  next : ∀ a a', ρ a a' → ρ (nx a) (nx' a')
  flip : ∀ a a', ρ a a' → a ∉ range ι → ρ (fl a) (fl' a')
  cross : ∀ a a', ρ a a' → (cr a ↔ cr' a')
  slots : ∀ i b b', boundaryDart D.2 i = some b → boundaryDart F.2 i = some b' → ρ (ι b) (ι' b')

variable {D F : Filling}

theorem Tw.map {Y Y' Z Z' : Type} {fl nx : Y → Y} {cr : Y → Prop} {fl' nx' : Y' → Y'} {cr' : Y' → Prop}
    {ι : DiskDart D.2 → Y} {ι' : DiskDart F.2 → Y'} {ρ : Y → Y' → Prop}
    (h : Tw D F fl nx cr fl' nx' cr' ι ι' ρ) (e : Y ≃ Z) (e' : Y' ≃ Z')
    {gl mx : Z → Z} {dr : Z → Prop} {gl' mx' : Z' → Z'} {dr' : Z' → Prop}
    (h1 : ∀ a, e (fl a) = gl (e a)) (h2 : ∀ a, e (nx a) = mx (e a)) (h3 : ∀ a, cr a ↔ dr (e a))
    (h1' : ∀ a, e' (fl' a) = gl' (e' a)) (h2' : ∀ a, e' (nx' a) = mx' (e' a)) (h3' : ∀ a, cr' a ↔ dr' (e' a)) :
    Tw D F gl mx dr gl' mx' dr' (fun b => e (ι b)) (fun b => e' (ι' b)) (fun a a' => ρ (e.symm a) (e'.symm a')) := by
  constructor
  · intro a
    obtain ⟨a, rfl⟩ := e.surjective a
    simp only [e.symm_apply_apply, e.apply_eq_iff_eq]
    rw [← h.left a]
    exact ⟨fun ⟨a', x⟩ => ⟨_, x⟩, fun ⟨a', x⟩ => ⟨e' a', by simpa using x⟩⟩
  · intro a
    obtain ⟨a, rfl⟩ := e'.surjective a
    simp only [e'.symm_apply_apply, e'.apply_eq_iff_eq]
    rw [← h.right a]
    exact ⟨fun ⟨a', x⟩ => ⟨_, x⟩, fun ⟨a', x⟩ => ⟨e a', by simpa using x⟩⟩
  · intro a b a' b' x y
    simpa using h.one _ _ _ _ x y
  · intro a a' x
    have := h.next _ _ x
    rwa [← e.symm_apply_apply (nx _), ← e'.symm_apply_apply (nx' _), h2, h2', e.apply_symm_apply,
      e'.apply_symm_apply] at this
  · intro a a' x hn
    have := h.flip _ _ x (by rintro ⟨b, hb⟩; exact hn ⟨b, by simp [hb]⟩)
    rwa [← e.symm_apply_apply (fl _), ← e'.symm_apply_apply (fl' _), h1, h1', e.apply_symm_apply,
      e'.apply_symm_apply] at this
  · intro a a' x
    have := h.cross _ _ x
    rwa [h3, h3', e.apply_symm_apply, e'.apply_symm_apply] at this
  · intro i b b' x y
    simpa using h.slots i b b' x y

/-- Gluing both maps into larger ones which agree outside. -/
theorem Tw.lift {C C' : Type} {fl nx : C → C} {cr : C → Prop} {fl' nx' : C' → C'} {cr' : C' → Prop}
    {ι : DiskDart D.2 → C} {ι' : DiskDart F.2 → C'} {ρ : C → C' → Prop}
    (h : Tw D F fl nx cr fl' nx' cr' ι ι' ρ) {Y Y' : Type}
    {gl mx : Y → Y} {dr : Y → Prop} {gl' mx' : Y' → Y'} {dr' : Y' → Prop}
    {j : C → Y} {j' : C' → Y'} {R : Y → Y' → Prop} (hj : j.Injective) (hj' : j'.Injective)
    (jf : ∀ c, j (fl c) = gl (j c)) (jf' : ∀ c, j' (fl' c) = gl' (j' c))
    (r1 : ∀ c y', R (j c) y' ↔ ∃ c', y' = j' c' ∧ ρ c c') (r2 : ∀ y c', R y (j' c') ↔ ∃ c, y = j c ∧ ρ c c')
    (r3 : ∀ y, y ∉ range j → ∃ y', R y y') (r4 : ∀ y', y' ∉ range j' → ∃ y, R y y')
    (one : ∀ a b a' b', R a a' → R b b' → (a = b ↔ a' = b'))
    (next : ∀ a a', R a a' → R (mx a) (mx' a'))
    (flip : ∀ a a', R a a' → a ∉ range j → R (gl a) (gl' a'))
    (cross : ∀ a a', R a a' → (dr a ↔ dr' a')) :
    Tw D F gl mx dr gl' mx' dr' (fun b => j (ι b)) (fun b => j' (ι' b)) R := by
  refine ⟨fun a => ?_, fun a => ?_, one, next, fun a a' x hn => ?_, cross, fun i b b' x y =>
    (r1 _ _).2 ⟨_, rfl, h.slots i b b' x y⟩⟩
  · by_cases ha : a ∈ range j
    · obtain ⟨c, rfl⟩ := ha
      simp only [r1, hj.eq_iff]
      rw [← h.left c]
      exact ⟨fun ⟨_, c', _, x⟩ => ⟨c', x⟩, fun ⟨c', x⟩ => ⟨_, c', rfl, x⟩⟩
    · exact iff_of_true (r3 a ha) fun ⟨b, hb, _⟩ => ha ⟨_, hb⟩
  · by_cases ha : a ∈ range j'
    · obtain ⟨c, rfl⟩ := ha
      simp only [r2, hj'.eq_iff]
      rw [← h.right c]
      exact ⟨fun ⟨_, c', _, x⟩ => ⟨c', x⟩, fun ⟨c', x⟩ => ⟨_, c', rfl, x⟩⟩
    · exact iff_of_true (r4 a ha) fun ⟨b, hb, _⟩ => ha ⟨_, hb⟩
  · by_cases ha : a ∈ range j
    · obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl, y⟩ := (r1 _ _).1 x
      rw [← jf, ← jf']
      exact (r1 _ _).2 ⟨_, rfl, h.flip _ _ y fun ⟨b, hb⟩ => hn ⟨b, congrArg j hb⟩⟩
    · exact flip a a' x ha

/-- A relation between the darts of two fillings which keeps the rim and the triangles. -/
structure Good (A A' : Filling) (ρ : DiskDart A.2 → DiskDart A'.2 → Prop) : Prop where
  per : A'.1 = A.1
  one : ∀ a b a' b', ρ a a' → ρ b b' → (a = b ↔ a' = b')
  next : ∀ a a', ρ a a' → ρ (diskNext A.2 a) (diskNext A'.2 a')
  rim : ∀ i b b', boundaryDart A.2 i = some b → boundaryDart A'.2 i = some b' → ρ b b'

theorem Good.eq (A : Filling) : Good A A Eq :=
  ⟨rfl, fun _ _ _ _ h h' => by rw [h, h'], fun _ _ h => by rw [h], fun _ _ _ h h' =>
    Option.some.inj (h.symm.trans h')⟩

theorem bd_none {A : Filling} (h : A.1 = 0) (i : ℕ) : boundaryDart A.2 i = none := by
  cases hb : boundaryDart A.2 i with
  | none => rfl
  | some a => exact absurd (pos_of_dart a) (by omega)

theorem Good.bd {A A' : Filling} {ρ} (h : Good A A' ρ) (i : ℕ) :
    (boundaryDart A.2 i = none ∧ boundaryDart A'.2 i = none) ∨
      ∃ a a', boundaryDart A.2 i = some a ∧ boundaryDart A'.2 i = some a' ∧ ρ a a' := by
  rcases Nat.eq_zero_or_pos A.1 with hp | hp
  · exact .inl ⟨bd_none hp i, bd_none (h.per.trans hp) i⟩
  · obtain ⟨a, ha⟩ := bd_exists A.2 hp i
    obtain ⟨a', ha'⟩ := bd_exists A'.2 (by rw [h.per]; exact hp) i
    exact .inr ⟨a, a', ha, ha', h.rim i a a' ha ha'⟩

theorem Good.bd_iff {A A' : Filling} {ρ} (h : Good A A' ρ) {a a'} (ha : ρ a a') (i : ℕ) :
    boundaryDart A.2 i = some a ↔ boundaryDart A'.2 i = some a' := by
  rcases h.bd i with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
  · simp [h1, h2]
  · rw [h1, h2, Option.some_inj, Option.some_inj]
    exact h.one _ _ _ _ h3 ha

/-- The filling D of G is replaced by F, which gives G'. -/
structure DT (D F G G' : Filling) (ι : DiskDart D.2 → DiskDart G.2) (ι' : DiskDart F.2 → DiskDart G'.2)
    (ρ : DiskDart G.2 → DiskDart G'.2 → Prop) : Prop where
  tw : Tw D F (diskFlip G.2) (diskNext G.2) (diskCrossed G.2) (diskFlip G'.2) (diskNext G'.2) (diskCrossed G'.2) ι ι' ρ
  good : Good G G' ρ
  sub : Sub G ⟨D,ι⟩
  sub' : Sub G' ⟨F,ι'⟩
  turn : ∀ {β : Type} (v : DiskDart G'.2 → β), Turn G' v → Turn F (fun b => v (ι' b))
  weight : P480.fWeight G' * P480.fWeight D = P480.fWeight G * P480.fWeight F

/-- The rims of D and F. -/
def Rim (D F : Filling) (a : DiskDart D.2) (a' : DiskDart F.2) : Prop :=
  ∃ i, boundaryDart D.2 i = some a ∧ boundaryDart F.2 i = some a'

theorem bd_mod_iff {A : Filling} (hp : 0 < A.1) (i j : ℕ) :
    boundaryDart A.2 i = boundaryDart A.2 j ↔ i % A.1 = j % A.1 := by
  rw [← P160.boundary_mod A.2 i, ← P160.boundary_mod A.2 j]
  exact ⟨fun h => bd_inj A.2 (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h, fun h => by rw [h]⟩

theorem rim_good (h : F.1 = D.1) : Good D F (Rim D F) := by
  refine ⟨h, ?_, ?_, fun i b b' h1 h2 => ⟨i, h1, h2⟩⟩
  · rintro a b a' b' ⟨i, h1, h2⟩ ⟨m, h3, h4⟩
    have hp := pos_of_dart a
    have e1 := bd_mod_iff hp i m
    have e2 := (bd_mod_iff (A := F) (by rw [h]; exact hp) i m).trans (show _ ↔ i % D.1 = m % D.1 by rw [h])
    rw [h1, h3, Option.some_inj] at e1
    rw [h2, h4, Option.some_inj] at e2
    exact e1.trans e2.symm
  · rintro a a' ⟨i, h1, h2⟩
    exact ⟨i + 1, bd_next _ h1, bd_next _ h2⟩

theorem DT.refl (h : F.1 = D.1) : DT D F D F id id (Rim D F) where
  good := rim_good h
  sub := Sub.whole D
  sub' := Sub.whole F
  turn _ hv := hv
  weight := mul_comm _ _
  tw := by
    refine ⟨fun a => ?_, fun a => ?_, (rim_good h).one, (rim_good h).next, fun a a' _ hn => absurd ⟨a, rfl⟩ hn,
      ?_, fun i b b' h1 h2 => ⟨i, h1, h2⟩⟩
    · constructor
      · rintro ⟨a', i, h1, -⟩ ⟨b, rfl, hb⟩
        exact hb ⟨i, h1⟩
      · intro hn
        obtain ⟨i, hi⟩ : Slot D.2 a := by_contra fun hs => hn ⟨a, rfl, hs⟩
        obtain ⟨a', ha'⟩ := bd_exists F.2 (by rw [h]; exact pos_of_dart a) i
        exact ⟨a', i, hi, ha'⟩
    · constructor
      · rintro ⟨a', i, -, h1⟩ ⟨b, rfl, hb⟩
        exact hb ⟨i, h1⟩
      · intro hn
        obtain ⟨i, hi⟩ : Slot F.2 a := by_contra fun hs => hn ⟨a, rfl, hs⟩
        obtain ⟨a', ha'⟩ := bd_exists D.2 (by rw [← h]; exact pos_of_dart a) i
        exact ⟨a', i, ha', hi⟩
    · rintro a a' ⟨i, h1, h2⟩
      exact iff_of_false (Slot.uncrossed ⟨i, h1⟩) (Slot.uncrossed ⟨i, h2⟩)

theorem DT.per {G G' : Filling} {ι ι' ρ} (h : DT D F G G' ι ι' ρ) : G'.1 = G.1 := h.good.per

/-- Both maps are assembled from pieces in the same way. -/
theorem DT.join {C C' G G' : Filling} {ι ι' ρ} (h : DT D F C C' ι ι' ρ) {Y Y' : Type}
    {fl nx : Y → Y} {cr : Y → Prop} {rt : Y} {fl' nx' : Y' → Y'} {cr' : Y' → Prop} {rt' : Y'}
    {e : Y ≃ DiskDart G.2} {e' : Y' ≃ DiskDart G'.2} (J : IsJoin G fl nx cr rt e) (J' : IsJoin G' fl' nx' cr' rt' e')
    (per : G'.1 = G.1) {j : DiskDart C.2 → Y} {j' : DiskDart C'.2 → Y'} {R : Y → Y' → Prop}
    (t : Tw D F fl nx cr fl' nx' cr' (fun b => j (ι b)) (fun b => j' (ι' b)) R) (hr : R rt rt')
    (sub : Sub G ⟨C,fun b => e (j b)⟩) (sub' : Sub G' ⟨C',fun b => e' (j' b)⟩)
    (turn : ∀ {β : Type} (v : DiskDart G'.2 → β), Turn G' v → Turn C' (fun b => v (e' (j' b)))) {u : ℝ≥0∞}
    (w : P480.fWeight G = u * P480.fWeight C) (w' : P480.fWeight G' = u * P480.fWeight C') :
    DT D F G G' (fun b => e (j (ι b))) (fun b => e' (j' (ι' b))) (fun a a' => R (e.symm a) (e'.symm a')) := by
  have t' := t.map e e' J.1 J.2.1 J.2.2.1 J'.1 J'.2.1 J'.2.2.1
  refine ⟨t', ⟨per, t'.one, t'.next, ?_⟩, sub.under h.sub, sub'.under h.sub', fun v hv => h.turn _ (turn v hv), ?_⟩
  · intro i b b' h1 h2
    have hp := pos_of_dart b
    rw [← P160.boundary_mod, J.2.2.2 _ (Nat.mod_lt _ hp)] at h1
    rw [← P160.boundary_mod, J'.2.2.2 _ (Nat.mod_lt _ (by rw [per]; exact hp)),
      show i % G'.1 = i % G.1 by rw [per]] at h2
    rw [← Option.some.inj h1, ← Option.some.inj h2, e.symm_apply_apply, e'.symm_apply_apply]
    generalize i % G.1 = n
    induction n with
    | zero => exact hr
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact t.next _ _ ih
  · rw [w, w', mul_assoc, mul_assoc, h.weight]

theorem DT.reroot {G G' H H' : Filling} {ι ι' ρ} (h : DT D F G G' ι ι' ρ) {i : ℕ} {r r'}
    (hr : IsReroot G H i r) (hr' : IsReroot G' H' i r') :
    DT D F H H' (fun b => r (ι b)) (fun b => r' (ι' b)) (fun a a' => ρ (r.symm a) (r'.symm a')) := by
  have t' := h.tw.map r r' hr.2.1 hr.2.2.1 hr.2.2.2.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2.1
  have per : H'.1 = H.1 := hr'.1.symm.trans (h.per.trans hr.1)
  refine ⟨t', ⟨per, t'.one, t'.next, ?_⟩, ((Sub.whole H).reroot hr).under h.sub,
    ((Sub.whole H').reroot hr').under h.sub', fun v hv => h.turn _ (hv.reroot hr'), ?_⟩
  · intro n b b' h1 h2
    have hp := pos_of_dart b
    obtain ⟨m, hm, hmn⟩ : ∃ m < H.1, (m + i) % H.1 = n % H.1 := by
      refine ⟨(n + (H.1 - i % H.1)) % H.1, Nat.mod_lt _ hp, ?_⟩
      have h2 := Nat.mod_lt i hp
      have h3 := Nat.div_add_mod i H.1
      rw [Nat.mod_add_mod, show n + (H.1 - i % H.1) + i = n + H.1 * (i / H.1 + 1) by
        rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left]
    have e1 := hr.2.2.2.2 m (by rw [hr.1]; exact hm)
    have e2 := hr'.2.2.2.2 m (by rw [hr'.1, per]; exact hm)
    rw [hmn, P160.boundary_mod, h1] at e1
    rw [show (m + i) % H'.1 = n % H'.1 by rw [per]; exact hmn, P160.boundary_mod, h2] at e2
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 e2
    rw [r.symm_apply_apply, r'.symm_apply_apply]
    exact h.good.rim m a a' ha ha'
  · rw [← P480.Rer.weight ⟨r, hr⟩, ← P480.Rer.weight ⟨r', hr'⟩]
    exact h.weight

end CriticalFK.P1612
