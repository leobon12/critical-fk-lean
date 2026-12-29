import CriticalFK.P1616Ring

/-! P1616: the two sides of the central ring of x and of x', if D lies in one of them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 S48 P1158

theorem cutting_of {x : PalmSample} {c : P191.CutCode} {e}
    (h : CutDarts ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 c e) :
    Cutting x.2.2 c.2.1 c.2.2.1 c.2.2.2 e := by
  obtain ⟨-, hp, -, -, hf, hn, hc, i, hi, h0⟩ := h
  refine ⟨hp, hf, hn, hc, fun h => ?_⟩
  rw [h0]
  exact congrArg (fun i => (Sum.inr (i, true) : RingDart c.2.2.1 c.2.2.2)) (Fin.ext hi)

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- Every dart lies on the ring or in one of the two disks. -/
theorem trichotomy {c : P191.CutCode} (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) (t) (h : 0 < c.1.1 + c.1.2) (a : Sd x) :
    (∃ m b, a = ps e h m b) ∨ ∃ s, a ∈ rg (P659.ringDisk e t s) := by
  rcases ha : e a with (d | d) | ⟨i, b⟩
  · exact .inr ⟨false, d, by rw [← e.symm_apply_apply a, ha]; rfl⟩
  · exact .inr ⟨true, d, by rw [← e.symm_apply_apply a, ha]; rfl⟩
  · refine .inl ⟨i.val, b, ?_⟩
    rw [ps, show idx h i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2), ← ha, e.symm_apply_apply]

theorem side_off {c : P191.CutCode} (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) (t) (h : 0 < c.1.1 + c.1.2) (m b s) :
    ps e h m b ∉ rg (P659.ringDisk e t s) := by
  rintro ⟨d, hd⟩
  have := e.symm.injective hd
  cases s <;> cases this

theorem sides_apart {c : P191.CutCode} (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) (t) {s s' : Bool} (h : s ≠ s') :
    Disjoint (rg (P659.ringDisk e t s)) (rg (P659.ringDisk e t s')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have := e.symm.injective hb
  cases s <;> cases s' <;> first | exact h rfl | cases this

theorem side_inj {c : P191.CutCode} (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) (t) (s : Bool) :
    Function.Injective (P659.ringDisk e t s).dart := by
  intro a b h
  have := e.symm.injective h
  cases s
  · exact Sum.inl.inj (Sum.inl.inj this)
  · exact Sum.inr.inj (Sum.inl.inj this)

theorem sides_lift (h : Outside x x' D D' ρ) {c c' : P191.CutCode} {e : Sd x ≃ RingDart c.2.2.1 c.2.2.2}
    {e' : Sd x' ≃ RingDart c'.2.2.1 c'.2.2.2} (H : Cutting x.2.2 c.2.1 c.2.2.1 c.2.2.2 e)
    (H' : Cutting x'.2.2 c'.2.1 c'.2.2.1 c'.2.2.2 e')
    (hL : ∀ s, P659.Located (P659.ringDisk e x.2.2 s)) (hL' : ∀ s, P659.Located (P659.ringDisk e' x'.2.2 s))
    {s : Bool} (hs : rg D ⊆ rg (P659.ringDisk e x.2.2 s)) :
    c'.1 = c.1 ∧ ∀ s', DiskLift D D' ρ (P659.ringDisk e x.2.2 s') (P659.ringDisk e' x'.2.2 s') := by
  have hD : ∀ m b, ps e H.pos m b ∉ rg D := fun m b hm => side_off e x.2.2 H.pos m b s (hs hm)
  have hR := ring_related h H H' hD
  have hN := ring_length h H H' hD
  have hk := ring_first h H H' hD
  have hc : c'.1 = c.1 := Prod.ext hk (by omega)
  have hsl : ∀ s' m b b', boundaryDart (P659.ringDisk e x.2.2 s').filling.2 m = some b →
      boundaryDart (P659.ringDisk e' x'.2.2 s').filling.2 m = some b' →
      ρ ((P659.ringDisk e x.2.2 s').dart b) ((P659.ringDisk e' x'.2.2 s').dart b') := by
    clear hs hL hL'
    obtain ⟨⟨k,l⟩,w,F,G⟩ := c
    obtain ⟨⟨k',l'⟩,w',F',G'⟩ := c'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
    dsimp only at e e' H H' hD
    obtain rfl := ring_word h H H' hD
    intro s' m b b' hb hb'
    cases s'
    · exact blue_slots h H H' hD m b b' hb hb'
    · exact red_slots h H H' hD m b b' hb hb'
  have hper : ∀ s', (P659.ringDisk e' x'.2.2 s').filling.1 = (P659.ringDisk e x.2.2 s').filling.1 := by
    intro s'
    cases s'
    · exact congrArg Prod.fst hc
    · exact congrArg Prod.snd hc
  -- the other side
  have hd : Disjoint (rg (P659.ringDisk e x.2.2 (!s))) (rg D) :=
    (sides_apart e x.2.2 (by cases s <;> simp)).mono_right hs
  have hrel : P659.DiskRel ρ (P659.ringDisk e x.2.2 (!s)) (P659.ringDisk e' x'.2.2 (!s)) :=
    disk_unique (moves h hd) (hL _) (hL' _) (side_inj e _ _) (side_inj e' _ _) (hper (!s)) (hsl (!s))
  have hsurj : ∀ b' ∈ rg (P659.ringDisk e' x'.2.2 (!s)), ∃ b ∈ rg (P659.ringDisk e x.2.2 (!s)), ρ b b' := by
    obtain ⟨hf, hr⟩ := hrel
    rintro _ ⟨u, rfl⟩
    have : ∀ {F G : S08.Filling} (hf : F = G) (u : DiskDart G.2), ∃ v, P659.castDart hf v = u := by
      rintro F _ rfl u; exact ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := this hf u
    exact ⟨_, ⟨v, rfl⟩, hr v⟩
  have hmem1 : ∀ a a', ρ a a' → (a ∈ rg (P659.ringDisk e x.2.2 (!s)) ↔ a' ∈ rg (P659.ringDisk e' x'.2.2 (!s))) := by
    intro a a' ha
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨hf, hr⟩ := hrel
      exact ⟨_, ((h.one _ _ _ _ (hr u) ha).1 rfl)⟩
    · intro ha'
      obtain ⟨b, hb, hr⟩ := hsurj a' ha'
      rwa [(h.one _ _ _ _ ha hr).2 rfl]
  have hd' : Disjoint (rg (P659.ringDisk e' x'.2.2 (!s))) (rg D') := by
    refine disjoint_left.2 fun a' ha' hD' => ?_
    obtain ⟨b, hb, hr⟩ := hsurj a' ha'
    exact disjoint_left.1 hd hb ((h.mem hr).2 hD')
  have two : ∀ {y : PalmSample} {q : P191.CutCode} (g : Sd y ≃ RingDart q.2.2.1 q.2.2.2) (hp : 0 < q.1.1 + q.1.2) (a),
      a ∈ rg (P659.ringDisk g y.2.2 s) ↔ (∀ m b, a ≠ ps g hp m b) ∧ a ∉ rg (P659.ringDisk g y.2.2 (!s)) := by
    intro y q g hp a
    constructor
    · intro ha
      exact ⟨fun m b hab => side_off g y.2.2 hp m b s (hab ▸ ha),
        fun h2 => disjoint_left.1 (sides_apart g y.2.2 (by cases s <;> simp)) ha h2⟩
    · rintro ⟨h1, h2⟩
      rcases trichotomy g y.2.2 hp a with ⟨m, b, hh⟩ | ⟨s', hs'⟩
      · exact absurd hh (h1 m b)
      · by_cases he : s' = s
        · rwa [← he]
        · exact absurd (show a ∈ rg (P659.ringDisk g y.2.2 (!s)) by
            rwa [show (!s) = s' by cases s <;> cases s' <;> simp_all]) h2
  have hmem2 : ∀ a a', ρ a a' → (a ∈ rg (P659.ringDisk e x.2.2 s) ↔ a' ∈ rg (P659.ringDisk e' x'.2.2 s)) := by
    intro a a' ha
    refine (two e H.pos a).trans (Iff.trans ?_ (two e' H'.pos a').symm)
    refine and_congr ⟨fun h1 m b hh => h1 m b ?_, fun h1 m b hh => h1 m b ?_⟩ (not_congr (hmem1 a a' ha))
    · exact (h.one _ _ _ _ ha (hR m b)).2 hh
    · exact (h.one _ _ _ _ ha (hR m b)).1 hh
  have hs' : rg D' ⊆ rg (P659.ringDisk e' x'.2.2 s) := by
    intro a' ha'
    refine (two e' H'.pos a').2 ⟨fun m b hh => hD m b ((h.mem (hR m b)).2 (hh ▸ ha')), fun h2 => disjoint_left.1 hd' h2 ha'⟩
  have hv := volume_lift h (hL s) (hL' s) (side_inj e _ s) (side_inj e' _ s) hmem2 hs hs'
  have g1 : DiskLift D D' ρ (P659.ringDisk e x.2.2 s) (P659.ringDisk e' x'.2.2 s) :=
    { per := hper s, blue := rfl, slots := hsl s, mem := hmem2, cases := Or.inr ⟨hs, hs', hv⟩ }
  have g2 : DiskLift D D' ρ (P659.ringDisk e x.2.2 (!s)) (P659.ringDisk e' x'.2.2 (!s)) :=
    { per := hper (!s), blue := rfl, slots := hsl (!s), mem := hmem1, cases := Or.inl ⟨hd, hd', hrel⟩ }
  refine ⟨hc, fun s' => ?_⟩
  rcases Bool.eq_or_eq_not s' s with he | he
  · rw [he]; exact g1
  · rw [he]; exact g2

end CriticalFK.P1616
