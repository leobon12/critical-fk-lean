import CriticalFK.P1972Make

/-! P1972: the common names of two pairs of disks with the same fillings, and the agreement of the coins and seeds. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659

variable {x y : PalmSample}

/-- Two pairs of disks with the same fillings. -/
structure Pairs (x y : PalmSample) (F : Bool → Filling) where
  f : ∀ s, DiskDart (F s).2 → TutteSide (Mp x)
  g : ∀ s, DiskDart (F s).2 → TutteSide (Mp y)
  t : Bool → ST1.Flag (ST4.size x.1)
  u : Bool → ST1.Flag (ST4.size y.1)
  inj : ∀ s, Function.Injective (f s)
  inj' : ∀ s, Function.Injective (g s)
  apart : ∀ a b, f false a ≠ f true b
  apart' : ∀ a b, g false a ≠ g true b
  loc : ∀ s, Located (⟨F s, f s, t s, !s⟩ : Dk x)
  loc' : ∀ s, Located (⟨F s, g s, u s, !s⟩ : Dk y)
  coin : ∀ s a, sideCoin x.2.1 (f s a) = sideCoin y.2.1 (g s a)
  seeds : ∀ s (D : Dk x) (E : Dk y), DiskRel (fun a b => ∃ i, f s i = a ∧ g s i = b) D E → E.blue = D.blue →
    0 < D.filling.1 → sourceSeed x.2.1.2 D.key = sourceSeed y.2.1.2 E.key ∧
      ∀ j, targetSeed x.2.1.2 D.key j = targetSeed y.2.1.2 E.key j

namespace Pairs
variable {F : Bool → Filling} (K : Pairs x y F)

theorem names_exist : ∃ φ : Equiv.Perm ℕ, ∀ s a, φ (sideNumber (K.f s a)) = sideNumber (K.g s a) := by
  have key : ∀ {n : ℕ+} {M : ST1.Decorated n} (f : ∀ s, DiskDart (F s).2 → TutteSide M), (∀ s, Function.Injective (f s)) →
      (∀ a b, f false a ≠ f true b) → Function.Injective fun p : Σ s, DiskDart (F s).2 => f p.1 p.2 := by
    rintro n M f h1 h2 ⟨s, a⟩ ⟨s', b⟩ h
    dsimp only at h
    cases s <;> cases s'
    · rw [h1 _ h]
    · exact absurd h (h2 a b)
    · exact absurd h.symm (h2 b a)
    · rw [h1 _ h]
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_extending_pair (fun p : Σ s, DiskDart (F s).2 => sideNumber (K.f p.1 p.2))
    (fun p : Σ s, DiskDart (F s).2 => sideNumber (K.g p.1 p.2)) (sideNumber_injective.comp (key K.f K.inj K.apart))
    (sideNumber_injective.comp (key K.g K.inj' K.apart'))
  exact ⟨φ, fun s a => hφ ⟨s, a⟩⟩

/-- The correspondence on one side. -/
def side (s : Bool) : Across x.2.1 y.2.1 where
  rel a b := ∃ i, K.f s i = a ∧ K.g s i = b
  names := K.names_exist.choose
  number := by rintro _ _ ⟨i, rfl, rfl⟩; exact (K.names_exist.choose_spec s i).symm
  coin := by rintro _ _ ⟨i, rfl, rfl⟩; exact K.coin s i

/-- The correspondence on both sides. -/
def both : Across x.2.1 y.2.1 where
  rel a b := ∃ s i, K.f s i = a ∧ K.g s i = b
  names := K.names_exist.choose
  number := by rintro _ _ ⟨s, i, rfl, rfl⟩; exact (K.names_exist.choose_spec s i).symm
  coin := by rintro _ _ ⟨s, i, rfl, rfl⟩; exact K.coin s i

theorem marked (s : Bool) : Marked (K.side s) false :=
  ⟨fun D E h hb hp => K.seeds s D E h (by simpa using hb) hp⟩

theorem right {a b b'} (h : K.both.rel a b) (h' : K.both.rel a b') : b = b' := by
  obtain ⟨s, i, rfl, rfl⟩ := h
  obtain ⟨s', i', h1, rfl⟩ := h'
  cases s <;> cases s'
  · rw [K.inj _ h1]
  · exact absurd h1.symm (K.apart _ _)
  · exact absurd h1 (K.apart _ _)
  · rw [K.inj _ h1]

theorem left {a a' b} (h : K.both.rel a b) (h' : K.both.rel a' b) : a = a' := by
  obtain ⟨s, i, rfl, rfl⟩ := h
  obtain ⟨s', i', rfl, h1⟩ := h'
  cases s <;> cases s'
  · rw [K.inj' _ h1]
  · exact absurd h1.symm (K.apart' _ _)
  · exact absurd h1 (K.apart' _ _)
  · rw [K.inj' _ h1]

theorem cross {a b} (h : K.both.rel a b) : (∃ t, a = .inl t) ↔ ∃ t, b = .inl t := by
  obtain ⟨s, i, rfl, rfl⟩ := h
  exact ((K.loc s).cross i).symm.trans ((K.loc' s).cross i)

theorem seam {t t'} (h : K.both.rel (.inl t) (.inl t')) : K.both.rel (.inl (seam (Mp x) t)) (.inl (seam (Mp y) t')) := by
  obtain ⟨s, a, h1, h2⟩ := h
  have hc : diskCrossed (F s).2 a := ((K.loc s).cross a).2 ⟨t, h1⟩
  have hs : ¬ P490.Slot (F s).2 a := fun h => h.uncrossed hc
  have nx (b : DiskDart (F s).2) (hb : diskCrossed (F s).2 b) := (K.loc s).next b fun h => h.uncrossed hb
  have ny (b : DiskDart (F s).2) (hb : diskCrossed (F s).2 b) := (K.loc' s).next b fun h => h.uncrossed hb
  dsimp only at nx ny
  obtain ⟨h3, h | h | h⟩ := P490.triangle hs
  · obtain ⟨v, hv⟩ := ((K.loc s).cross _).1 h.2.1
    obtain ⟨v', hv'⟩ := ((K.loc' s).cross _).1 h.2.1
    dsimp only at hv hv'
    refine ⟨s, _, hv.trans ?_, hv'.trans ?_⟩
    · rw [P874.next_flag (M := Mp x) (t := v) (u := t) (by rw [← h1, ← nx a hc, hv])]
    · rw [P874.next_flag (M := Mp y) (t := v') (u := t') (by rw [← h2, ← ny a hc, hv'])]
  · obtain ⟨v, hv⟩ := ((K.loc s).cross _).1 h.2.2
    obtain ⟨v', hv'⟩ := ((K.loc' s).cross _).1 h.2.2
    dsimp only at hv hv'
    refine ⟨s, _, hv.trans ?_, hv'.trans ?_⟩
    · rw [P874.next_flag (M := Mp x) (t := t) (u := v) (by rw [← hv, ← nx _ h.2.2, h3, h1]), P70.seam_involutive (Mp x) v]
    · rw [P874.next_flag (M := Mp y) (t := t') (u := v') (by rw [← hv', ← ny _ h.2.2, h3, h2]), P70.seam_involutive (Mp y) v']
  · exact absurd hc h.1

/-- The roots correspond. -/
theorem root_pal (s : Bool) (hp : 0 < (F s).1) : Pal (K.side s) (freshCaller x.2.1 ⟨F s, K.f s, K.t s, !s⟩ true)
    (freshCaller y.2.1 ⟨F s, K.g s, K.u s, !s⟩ true) := by
  have hr : DiskRel (K.side s).rel (⟨F s, K.f s, K.t s, !s⟩ : Dk x) (⟨F s, K.g s, K.u s, !s⟩ : Dk y) :=
    ⟨rfl, fun a => ⟨a, rfl, rfl⟩⟩
  have h := fresh_related (K.marked s) hr (by simp) true
  exact ⟨h, P656.fresh_valid _ (K.inj s) true, P656.fresh_valid _ (K.inj' s) true, K.loc s, K.loc' s,
    fun _ => .of h hp, fun _ => ((K.marked s).seeds _ _ hr (by simp) hp).1⟩

theorem callers (hb : palmBlue y = palmBlue x) (hp : ∀ s, 0 < (F s).1)
    (hx : embeddedCut (markedLoop x) = some (⟨F false, K.f false, K.t false, true⟩, ⟨F true, K.f true, K.t true, false⟩))
    (hy : embeddedCut (markedLoop y) = some (⟨F false, K.g false, K.u false, true⟩, ⟨F true, K.g true, K.u true, false⟩))
    (a : S12.Address) : Option.Rel (Pal K.both) (mosaicCaller x a) (mosaicCaller y a) := by
  have hw : ∀ s, ∀ {o o'}, Option.Rel (Pal (K.side s)) o o' → Option.Rel (Pal K.both) o o' := by
    intro s o o' h
    cases h with
    | none => exact .none
    | some h => exact .some (h.weak (S := K.side s) (W := K.both) (by rintro a b ⟨i, h⟩; exact ⟨s, i, h⟩) rfl)
  unfold mosaicCaller
  rw [hx, hy]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases a with _ | ⟨_ | i, a⟩
  · exact hw false (.some (K.root_pal false (hp _)))
  · exact hw true (descend_pal (K.marked true) hb a (K.root_pal true (hp _)))
  · exact hw false (descend_pal (K.marked false) hb (i :: a) (K.root_pal false (hp _)))
end Pairs
end CriticalFK.P1972
