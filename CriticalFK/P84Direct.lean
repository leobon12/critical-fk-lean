import CriticalFK.P84Unique
import CriticalFK.P84CutDisks

/-! Ring cuts stated on an abstract carrier: uniqueness, and transport of the
gluing along isomorphisms. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem base_blue {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k+l)}
    {x : DiskDart D ⊕ DiskDart E} (h : ringBase w D E i = some (.inl x)) (hi : w.val i = true) :
    ∃ d, boundaryDart D (rk w.val i.val true) = some d ∧ x = .inl d := by
  unfold ringBase at h
  rw [ite_eq_left hi, Option.map_eq_some_iff] at h
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1, (Sum.inl.inj h2).symm⟩

theorem base_red {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k+l)}
    {x : DiskDart D ⊕ DiskDart E} (h : ringBase w D E i = some (.inl x)) (hi : w.val i = false) :
    ∃ d, boundaryDart E ((l - rk w.val i.val false) % l) = some d ∧ x = .inr d := by
  unfold ringBase at h
  rw [ite_eq_right (by simp [hi]), Option.map_eq_some_iff] at h
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1, (Sum.inl.inj h2).symm⟩

theorem base_uncrossed {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k+l)}
    {x : DiskDart D ⊕ DiskDart E} (h : ringBase w D E i = some (.inl x)) :
    ¬ ringCrossed D E (.inl x) := by
  obtain ⟨cD, -, hD⟩ := disk_color D
  obtain ⟨cE, -, hE⟩ := disk_color E
  cases hi : w.val i
  · obtain ⟨d, h1, rfl⟩ := base_red h hi; exact (hE _ d h1).2
  · obtain ⟨d, h1, rfl⟩ := base_blue h hi; exact (hD _ d h1).2

/-- Isomorphism of a carrier with the glued map, with the marked link at the start. -/
def Cut {Y : Type} (al ph : Y → Y) (cr : Y → Prop) (y₀ : Y) {k l : ℕ} (w : RingWord k l)
    (D : Disk k) (E : Disk l) : Prop :=
  ∃ g : Y ≃ RingDart D E, Iso al ph cr (ringFlip D E) (ringNext w D E) (ringCrossed D E) g ∧
    ∃ i : Fin (k+l), i.val = 0 ∧ g y₀ = .inr (i, true)

/-- An isomorphism preserving the first summand restricts to it. -/
theorem restrict_left {A B A' B' : Type} (f : A ⊕ B ≃ A' ⊕ B') (h1 : ∀ a, ∃ a', f (.inl a) = .inl a')
    (h2 : ∀ b, ∃ b', f (.inr b) = .inr b') : ∃ e : A ≃ A', ∀ a, f (.inl a) = .inl (e a) := by
  choose e he using h1
  refine ⟨Equiv.ofBijective e ⟨fun a b hab => ?_, fun a' => ?_⟩, he⟩
  · have : f (.inl a) = f (.inl b) := by rw [he, he, hab]
    exact Sum.inl.inj (f.injective this)
  · obtain ⟨a | b, h⟩ := f.surjective (.inl a')
    · exact ⟨a, Sum.inl.inj ((he a).symm.trans h)⟩
    · obtain ⟨b', hb⟩ := h2 b
      rw [hb] at h; cases h

theorem side_left {k : ℕ} (D : Disk k)
    (S : DiskDart D → Prop) (hS : ∀ d, S (dA D d) ↔ S d) (hS' : ∀ d, S (dP D d) ↔ S d)
    (h0 : 0 < k → ∃ d, S d) (d : DiskDart D) : S d := by
  rcases disk_cases D with ⟨-, h⟩ | ⟨r, c, h, -⟩
  · exact isEmptyElim d
  · obtain ⟨d₀, h1⟩ := h0 h.pos
    exact (h.conn d₀ d S (fun z => ⟨hS z, hS' z⟩)).mp h1

theorem cut_unique {Y : Type} {al ph : Y → Y} {cr : Y → Prop} {y₀ : Y} {k l : ℕ}
    {w w' : RingWord k l} {D D' : Disk k} {E E' : Disk l}
    (h : Cut al ph cr y₀ w D E) (h' : Cut al ph cr y₀ w' D' E') : w = w' ∧ D = D' ∧ E = E' := by
  obtain ⟨g, hg, i₀, hi, h0⟩ := h
  obtain ⟨g', hg', i₀', hi', h0'⟩ := h'
  have hii : i₀' = i₀ := Fin.ext (hi'.trans hi.symm)
  subst hii
  have hkl : 0 < k + l := by have := i₀'.isLt; omega
  obtain ⟨G, ha, hp, hw, hs, hb, hf, hn⟩ := glue_exists hkl w D E
  obtain ⟨G', ha', hp', hw', hs', hb', hf', hn'⟩ := glue_exists hkl w' D' E'
  have hiso := hg.symm.trans hg'
  have hiso' : Iso G.gFlip G.gNext (ringCrossed D E) G'.gFlip G'.gNext (ringCrossed D' E')
      (g.symm.trans g') := by
    refine ⟨fun x => ?_, fun x => ?_, hiso.cross⟩
    · rw [hf, hf']; exact hiso.flip x
    · rw [hn, hn']; exact hiso.face x
  obtain ⟨hww, f, f1, f2, f3, f4⟩ := outer_iso G G' (hs.trans hs'.symm) _ _ (fun _ _ => trivial)
    (fun i => base_uncrossed (hb i)) (fun _ _ => trivial) (fun i => base_uncrossed (hb' i))
    (g.symm.trans g') hiso' i₀' (by
      change g' (g.symm _) = _
      rw [← h0, Equiv.symm_apply_apply, h0'])
  have hww' : w = w' := Subtype.ext (hw.symm.trans (hww.trans hw'))
  subst hww'
  refine ⟨rfl, ?_⟩
  have a1 : ∀ x, f (.inl (dA D x)) = Equiv.sumCongr (dA D') (dA E') (f (.inl x)) := fun x => by
    rw [← ha', ← f1, ha]; rfl
  have a2 : ∀ x, f (.inr (dA E x)) = Equiv.sumCongr (dA D') (dA E') (f (.inr x)) := fun x => by
    rw [← ha', ← f1, ha]; rfl
  have p1 : ∀ x, f (.inl (dP D x)) = Equiv.sumCongr (dP D') (dP E') (f (.inl x)) := fun x => by
    rw [← hp', ← f2, hp]; rfl
  have p2 : ∀ x, f (.inr (dP E x)) = Equiv.sumCongr (dP D') (dP E') (f (.inr x)) := fun x => by
    rw [← hp', ← f2, hp]; rfl
  have bl : 0 < k → ∃ m d d', boundaryDart D m = some d ∧ boundaryDart D' m = some d' ∧
      f (.inl d) = .inl d' := by
    intro hk
    obtain ⟨i, hi⟩ := (word_blue w).mpr hk
    obtain ⟨d, h1, h2⟩ := base_blue (hb i) hi
    obtain ⟨d', h1', h2'⟩ := base_blue (hb' i) hi
    exact ⟨_, d, d', h1, h1', by rw [← h2, ← h2', f4]⟩
  have br : 0 < l → ∃ m d d', boundaryDart E m = some d ∧ boundaryDart E' m = some d' ∧
      f (.inr d) = .inr d' := by
    intro hk
    obtain ⟨i, hi⟩ := (word_red w).mpr hk
    obtain ⟨d, h1, h2⟩ := base_red (hb i) hi
    obtain ⟨d', h1', h2'⟩ := base_red (hb' i) hi
    exact ⟨_, d, d', h1, h1', by rw [← h2, ← h2', f4]⟩
  have leftS : ∀ x, ∃ x', f (.inl x) = .inl x' := by
    have key : ∀ (q : Perm (DiskDart D')) (q' : Perm (DiskDart E')) z,
        (∃ x', Equiv.sumCongr q q' z = .inl x') ↔ ∃ x', z = .inl x' := by
      rintro q q' (z | z) <;> simp
    refine side_left D _ (fun d => ?_) (fun d => ?_) (fun hk => ?_)
    · rw [a1]; exact key _ _ _
    · rw [p1]; exact key _ _ _
    · obtain ⟨m, d, d', -, -, h⟩ := bl hk; exact ⟨d, d', h⟩
  have rightS : ∀ x, ∃ x', f (.inr x) = .inr x' := by
    have key : ∀ (q : Perm (DiskDart D')) (q' : Perm (DiskDart E')) z,
        (∃ x', Equiv.sumCongr q q' z = .inr x') ↔ ∃ x', z = .inr x' := by
      rintro q q' (z | z) <;> simp
    refine side_left E _ (fun d => ?_) (fun d => ?_) (fun hk => ?_)
    · rw [a2]; exact key _ _ _
    · rw [p2]; exact key _ _ _
    · obtain ⟨m, d, d', -, -, h⟩ := br hk; exact ⟨d, d', h⟩
  obtain ⟨e, he⟩ := restrict_left f leftS rightS
  let f' := ((Equiv.sumComm _ _).trans f).trans (Equiv.sumComm _ _)
  obtain ⟨e', he'⟩ := restrict_left f' (fun a => by
      obtain ⟨x, hx⟩ := rightS a; exact ⟨x, congrArg Sum.swap hx⟩) (fun a => by
      obtain ⟨x, hx⟩ := leftS a; exact ⟨x, congrArg Sum.swap hx⟩)
  have he'' : ∀ x, f (.inr x) = .inr (e' x) := by
    intro x
    have := congrArg Sum.swap (he' x)
    change Sum.swap (Sum.swap (f (.inr x))) = _ at this
    rwa [Sum.swap_swap] at this
  constructor
  · refine disk_unique D D' e ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ (fun hk => ?_)
    · apply Sum.inl_injective (β := DiskDart E'); rw [← he, a1, he]; rfl
    · apply Sum.inl_injective (β := DiskDart E'); rw [← he, p1, he]; rfl
    · have := f3 (.inl x); rw [he] at this; exact this
    · obtain ⟨m, d, d', h1, h2, h3⟩ := bl hk
      exact ⟨m, d, d', h1, h2, Sum.inl.inj ((he d).symm.trans h3)⟩
  · refine disk_unique E E' e' ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ (fun hk => ?_)
    · apply Sum.inr_injective (α := DiskDart D'); rw [← he'', a2, he'']; rfl
    · apply Sum.inr_injective (α := DiskDart D'); rw [← he'', p2, he'']; rfl
    · have := f3 (.inr x); rw [he''] at this; exact this
    · obtain ⟨m, d, d', h1, h2, h3⟩ := br hk
      exact ⟨m, d, d', h1, h2, Sum.inr.inj ((he'' d).symm.trans h3)⟩

/-- Ring gluings of isomorphic outer maps are isomorphic. -/
theorem ring_map {R R' I : Type} (G : RingData R I) (G' : RingData R' I) (f : R' ≃ R)
    (ha : ∀ x, f (G'.a x) = G.a (f x)) (hp : ∀ x, f (G'.p x) = G.p (f x))
    (hb : ∀ i, f (G'.base i) = G.base i) (hw : G'.w = G.w) (hs : G'.s = G.s)
    (cr' : G'.Y → Prop) (cr : G.Y → Prop) (hc : ∀ x, cr' (.inl x) ↔ cr (.inl (f x)))
    (hr : ∀ y, cr' (.inr y) ↔ cr (.inr y)) :
    Iso G'.gFlip G'.gNext cr' G.gFlip G.gNext cr (Equiv.sumCongr f (Equiv.refl _)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | ⟨i, _ | _⟩)
    · exact congrArg Sum.inl (ha x)
    · change (Sum.inr (G'.s⁻¹ i, true) : R ⊕ (I × Bool)) = .inr (G.s⁻¹ i, true)
      rw [hs]
    · change (Sum.inr (G'.s i, false) : R ⊕ (I × Bool)) = .inr (G.s i, false)
      rw [hs]
  · rintro (x | ⟨i, b⟩)
    · by_cases hx : ∃ i, G'.base i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [G'.gNext_base]
        change (Sum.inr (i, G'.w i) : G.Y) = G.gNext (.inl (f (G'.base i)))
        rw [hb, G.gNext_base, hw]
      · rw [G'.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
        change (Sum.inl (f (G'.p x)) : G.Y) = G.gNext (.inl (f x))
        rw [G.gNext_out _ (fun i hi => hx ⟨i, f.injective ((hb i).trans hi)⟩), hp]
    · by_cases hc : b = G'.w i
      · subst hc
        rw [G'.gNext_same]
        change (Sum.inr (i, !G'.w i) : G.Y) = G.gNext (.inr (i, G'.w i))
        rw [hw, G.gNext_same]
      · have : b = !G'.w i := by revert hc; cases b <;> cases G'.w i <;> simp
        subst this
        rw [G'.gNext_diff]
        change (Sum.inl (f (G'.base i)) : G.Y) = G.gNext (.inr (i, !G'.w i))
        rw [hw, G.gNext_diff, hb]
  · rintro (x | y)
    · exact hc x
    · exact hr y

#print axioms cut_unique
#print axioms ring_map
end CriticalFK.P84
