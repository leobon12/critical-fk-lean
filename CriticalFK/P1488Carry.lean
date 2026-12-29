import CriticalFK.P1488Fat

/-! P1488: from a `P1492.Match` with filled sets to the clauses of `H19.Carried`. The far side is one star
larger than in `P1492.FSet`: the tip path of the ring step runs through flags one star from the far set. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P490 P506 P579 P1492 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

section General
variable {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {A B B' : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop}

theorem Match.mono_far (h : Match D D' A B rel gap out) (hB : B ⊆ B') : Match D D' A B' rel gap out where
  right := h.right
  left := h.left
  bit := h.bit
  cases := h.cases
  relGap := h.relGap
  relOut := h.relOut
  gapOut := h.gapOut
  first u := (h.first u).imp_right fun h1 => h1.imp_left fun h2 => h2.trans hB
  cell := h.cell
  flags := h.flags
  stepGap := h.stepGap
  stepOut h1 h2 h3 := ⟨(h.stepOut h1 h2 h3).1, fun w hw => hB ((h.stepOut h1 h2 h3).2 w hw)⟩
  step h1 h2 h3 := (h.step h1 h2 h3).imp_right fun h4 => h4.imp_right fun h5 => ⟨hB h5.1, h5.2.1, fun w hw => hB (h5.2.2 w hw)⟩

theorem mem_two {C : Set (FlagSphere M.1.val)} : (starHull D)^[2] C = starHull D (starHull D C) := rfl

/-- Three free stars are one star on the near side and two on the far side. -/
theorem apart_three (hd : Disjoint ((starHull D)^[3] A) B) : Disjoint (starHull D A) (starHull D (starHull D B)) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨z, hz, h3⟩ := star_swap h1 h2
  obtain ⟨w, hw, h4⟩ := star_swap h3 hz
  exact disjoint_left.1 hd h4 hw

/-- A point which is read in an omitted flag, or in a retained one at a place of `B`. -/
def Core (B : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (g : Flag n' → Prop) (q : Flag n' × Triangle) : Prop :=
  g q.1 ∨ ∃ u, rel u q.1 ∧ flagInclusion M.1.val u q.2 ∈ B

theorem core_all (h : Match D D' A B rel gap out) (hd : Disjoint A B) {u' w' : Flag n'} {p q : Triangle}
    (he : flagInclusion M'.1.val u' p = flagInclusion M'.1.val w' q)
    (hc : flagInclusion M'.1.val u' p ∈ D'.cell) (hs : Core B rel out (u',p)) : Core B rel out (w',q) := by
  refine (P84.glue_lift M' (Q := fun q => flagInclusion M'.1.val q.1 q.2 ∈ D'.cell → Core B rel out q)
    (fun u p i hi hq hc => ?_) (Quotient.exact he)).mp (fun _ => hs) (he ▸ hc)
  have hg : flagInclusion M'.1.val (across M'.1.val i u) p = flagInclusion M'.1.val u p := glue_eq M' u i hi
  dsimp only at hc hq
  rw [hg] at hc
  have fin : ¬ gap (across M'.1.val i u) ∧ (∀ w, rel w (across M'.1.val i u) → flagInclusion M.1.val w p ∈ B) →
      Core B rel out (across M'.1.val i u, p) := fun ⟨h1, h2⟩ => by
    rcases h.cases (across M'.1.val i u) with h3 | h3 | ⟨w, h3⟩
    exacts [(h1 h3).elim, .inl h3, .inr ⟨w, h3, h2 w h3⟩]
  rcases hq hc with hs | ⟨v, hv, hx⟩
  · exact fin (h.stepOut hs hi hc)
  · rcases h.step hv hi hc with h1 | h1 | h1
    · exact .inr ⟨_, h1, mem_of_eq_of_mem (glue_eq M v i hi) hx⟩
    · exact (disjoint_left.1 hd h1.1 hx).elim
    · exact fin h1.2

theorem rim_outside (hD' : DiskGeometry D') {i : ℕ} (hi : i < D'.filling.1) {x} (hx : x ∈ D'.slotTrace i) :
    ∃ t, t ∉ D'.flags ∧ x ∈ range (flagInclusion M'.1.val t) := by
  obtain ⟨a, ha⟩ := bd_exists D'.filling.2 (by omega) i
  obtain ⟨q, hq, -⟩ := hD'.colour i a ha
  rw [slotTrace_some ha, hq] at hx
  obtain ⟨t, ht, hx⟩ := P872.trace_flags hx
  refine ⟨t, fun h => inner_of_has hD' hq ?_ ⟨i, ha⟩, hx⟩
  exact tri_has hD' (ht.trans (P70.triangleOf_triangleFlag M' q).symm) (((good hD').flags_iff t).1 h)

end General

section Carry
variable {red : Bool} {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop}

/-- The near side in the completion. -/
abbrev NN (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (near : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (gap : Flag n' → Prop) := SideSet D D' (fat D near) rel gap
/-- The far side in the completion, with one more star. -/
abbrev FF (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (far : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (out : Flag n' → Prop) := SideSet D D' (starHull D far) rel out

theorem fat_star : fat D far ⊆ starHull D far := star_fat (D := D) (A := far) ▸ subset_starHull D (fat D far)

theorem ff_of (h : ∀ {u u'}, rel u u' → u ∈ D.flags) {u' : Flag n'} {p : Triangle} (hc : flagInclusion M'.1.val u' p ∈ D'.cell)
    {q : Triangle} (hq : Core (starHull D far) rel out (u',q)) : flagInclusion M'.1.val u' p ∈ FF D D' far rel out := by
  refine ⟨hc, u', p, rfl, hq.imp_right fun ⟨u, hu, hx⟩ => ⟨u, hu, ?_⟩⟩
  exact star_flag (h hu) ⟨_, ⟨q, rfl⟩, hx⟩ ⟨p, rfl⟩

theorem ff_super : SideSet D D' (fat D far) rel out ⊆ FF D D' far rel out := by
  rintro x ⟨hc, u', p, rfl, h⟩
  refine ⟨hc, u', p, rfl, h.imp_right fun ⟨u, hu, hx⟩ => ⟨u, hu, ?_⟩⟩
  rw [star_fat] at hx
  exact subset_starHull D _ hx

variable (h : Match D D' (fat D near) (fat D far) rel gap out) (hd : Disjoint ((starHull D)^[3] near) far)
include h hd

theorem near_far : Disjoint (starHull D (fat D near)) (starHull D (starHull D far)) := by rw [star_fat]; exact apart_three hd

theorem two_disjoint : Disjoint (NN D D' near rel gap) (FF D D' far rel out) := by
  have hf := Match.mono_far h (fat_star (D := D) (far := far))
  have h0 := near_far h hd
  rw [disjoint_left]
  rintro x ⟨hc, u', p, rfl, h1⟩ ⟨-, w', q, he, h2⟩
  have h3 := hf.side_all (fun x hx hy => disjoint_left.1 h0 hx (subset_starHull D _ hy)) he hc h1
  rcases h2 with h2 | ⟨u, hu, hx⟩ <;> rcases h3 with h3 | ⟨w, hw, hy⟩
  · exact h.gapOut h3 h2
  · exact h.relOut hw h2
  · exact h.relGap hu h3
  · cases h.left hu hw
    exact disjoint_left.1 h0 hy hx

theorem carry_near {x} (hx : x ∈ quiet red D (near ∪ far)) (h1 : phi M' rel x ∈ NN D D' near rel gap) :
    x ∈ (starHull D)^[2] near := by
  rw [← quiet_fat] at hx
  have := h.pair_side (fun x hx hy => disjoint_left.1 (near_far h hd) hx (subset_starHull D _ (fat_star hy))) (h.phi_pair hx) h1
  rw [star_fat] at this
  exact star_two this

theorem carry_far {x} (hx : x ∈ quiet red D (near ∪ far)) (h1 : phi M' rel x ∈ FF D D' far rel out) :
    x ∈ (starHull D)^[2] far := by
  rw [← quiet_fat] at hx
  exact (Match.mono_far h fat_star).symm.pair_side
    (fun x hx hy => disjoint_left.1 (near_far h hd) (subset_starHull D _ hy) hx) (h.phi_pair hx) h1

/-- The path of the ring step: two flags in a row from a point of the far set. -/
theorem two_flags (hD : ∀ {u u'}, rel u u' → u ∈ D.flags) {f g : Flag n'} {p : Triangle}
    (hc : flagInclusion M'.1.val f p ∈ D'.cell) (h1 : Core (fat D far) rel out (f,p))
    (hfg : (range (flagInclusion M'.1.val f) ∩ range (flagInclusion M'.1.val g) ∩ D'.cell).Nonempty) :
    (range (flagInclusion M'.1.val f) ∪ range (flagInclusion M'.1.val g)) ∩ D'.cell ⊆ FF D D' far rel out := by
  have hf := Match.mono_far h (fat_star (D := D) (far := far))
  have h0 : Disjoint (fat D near) (starHull D far) := (near_far h hd).mono (subset_starHull D _) (subset_starHull D _)
  have key : ∀ q, Core (starHull D far) rel out (f,q) := fun q => h1.imp_right fun ⟨u, hu, hx⟩ => ⟨u, hu, by
    rw [← star_fat]; exact star_flag (hD hu) ⟨_, ⟨p, rfl⟩, hx⟩ ⟨q, rfl⟩⟩
  obtain ⟨_, ⟨⟨a, rfl⟩, b, hb⟩, hab⟩ := hfg
  have h2 := core_all hf h0 hb.symm hab (key a)
  rintro _ ⟨⟨q, rfl⟩ | ⟨q, rfl⟩, hq⟩
  · exact ff_of hD hq (key q)
  · exact ff_of hD hq h2

theorem four_flags (hD : ∀ {u u'}, rel u u' → u ∈ D.flags) {f : Fin 4 → Flag n'} {p q : Triangle}
    (hp : flagInclusion M'.1.val (f 0) p ∈ D'.cell) (h1 : Core (fat D far) rel out (f 0,p))
    (h01 : (range (flagInclusion M'.1.val (f 0)) ∩ range (flagInclusion M'.1.val (f 1)) ∩ D'.cell).Nonempty)
    (h23 : (range (flagInclusion M'.1.val (f 3)) ∩ range (flagInclusion M'.1.val (f 2)) ∩ D'.cell).Nonempty)
    (hq : flagInclusion M'.1.val (f 3) q ∈ D'.cell) (h4 : Core (fat D far) rel out (f 3,q)) :
    (⋃ i, range (flagInclusion M'.1.val (f i))) ∩ D'.cell ⊆ FF D D' far rel out := by
  rintro x ⟨hx, hc⟩
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  have a := two_flags h hd hD hp h1 h01
  have b := two_flags h hd hD hq h4 h23
  fin_cases i
  exacts [a ⟨.inl hx, hc⟩, a ⟨.inr hx, hc⟩, b ⟨.inr hx, hc⟩, b ⟨.inl hx, hc⟩]

omit hd in
theorem carry_cover (hD : DiskGeometry D) (hb : D.blue = !red) (h0 : 0 < D.filling.1) :
    NN D D' near rel gap ∪ phi M' rel '' quiet red D (near ∪ far) ∪ FF D D' far rel out = D'.cell := by
  have := h.cover hD hb h0
  rw [quiet_fat] at this
  refine Subset.antisymm (union_subset ?_ fun _ h => h.1) ?_
  · exact subset_union_left.trans this.subset
  · exact this.symm.subset.trans (union_subset_union_right _ ff_super)

omit hd in
/-- Two points with one place: `x` in the ordinary sample, `x'` in the completion. -/
theorem carry_point (hD : DiskGeometry D) (hb : D.blue = !red) (h0 : 0 < D.filling.1) {x x'} (hx : x ∈ D.cell)
    (hp : Pair (M := M) (M' := M') rel x x' ∨ (x ∈ starHull D near ∧ x' ∈ NN D D' near rel gap) ∨
      (x ∈ starHull D far ∧ x' ∈ FF D D' far rel out)) :
    (x ∈ quiet red D (near ∪ far) ∧ x' = phi M' rel x) ∨ (x ∈ starHull D near ∧ x' ∈ NN D D' near rel gap) ∨
      (x ∈ starHull D far ∧ x' ∈ FF D D' far rel out) := by
  rcases hp with hp | hp
  · have := h.pair_cases hD hb h0 hx hp
    rw [quiet_fat, star_fat, star_fat] at this
    exact this.imp_right fun h => h.imp_right fun h => ⟨h.1, ff_super h.2⟩
  · exact .inr hp

omit hd in
theorem carry_rim (hD' : DiskGeometry D') (hr : ∀ {u u'}, rel u u' → u' ∈ D'.flags) (hg : ∀ {u'}, gap u' → u' ∈ D'.flags)
    {i : ℕ} (hi : i < D'.filling.1) : D'.slotTrace i ⊆ FF D D' far rel out := by
  intro x hx
  obtain ⟨t, ht, p, rfl⟩ := rim_outside hD' hi hx
  refine ⟨slotTrace_cell D' i hx, t, p, rfl, .inl ?_⟩
  rcases h.cases t with h1 | h1 | ⟨u, h1⟩
  exacts [(ht (hg h1)).elim, h1, (ht (hr h1)).elim]

end Carry
end CriticalFK.P1488
