import CriticalFK.P1780Walk
import CriticalFK.P84Labels

/-! P1780: the same disk inside of two spheres: colors, loops, perimeters and components in front agree. -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P1780
open I01 S03 P490 P1335

variable {x x' : PalmSample} {k : ℕ} {D : Disk k} {c : Bool} {L : Loop x} {L' : Loop x'} {j : DiskDart D → T x} {j' : DiskDart D → T x'}

/-- A function on the disk, continued by a constant. -/
def ext {β : Type} (j : DiskDart D → T x) (g : DiskDart D → β) (z : β) (y : T x) : β := if h : ∃ a, j a = y then g h.choose else z

theorem ext_at {β : Type} (h : Injective j) (g : DiskDart D → β) (z : β) (a) : ext j g z (j a) = g a := by
  have H : ∃ b, j b = j a := ⟨a, rfl⟩
  exact (dite_eq_left H).trans (congrArg g (h H.choose_spec))

theorem ext_off {β : Type} (g : DiskDart D → β) (z : β) {y} (h : ¬ ∃ a, j a = y) : ext j g z y = z := dite_eq_right h

/-- The loop of a side. -/
def lp (x : PalmSample) : T x → Option (Loop x)
  | .inl t => some (loopAt x t)
  | .inr _ => none

theorem lp_flip (y : T x) : lp x (tutteFlip _ y) = lp x y := by
  rcases y with t | q
  · exact congrArg some (loop_flip t)
  · rfl

theorem Half.crossed_iff (h : Half x D c L j) (h' : Half x' D c L' j') (a) : (∃ t, j a = .inl t) ↔ ∃ t, j' a = .inl t :=
  (h.cross a).symm.trans (h'.cross a)

/-- The other flag of a triangle, read in the disk. -/
theorem Half.seam_at (h : Half x D c L j) {a t} (ha : j a = .inl t) :
    j (diskNext D a) = .inl (seam (P1177.sphere x) t) ∨ (∃ q, j (diskNext D a) = .inr q) ∧ j (diskNext D (diskNext D a)) = .inl (seam (P1177.sphere x) t) := by
  have hn : ¬ Slot D a := fun hs => h.slot_base hs _ ha
  have e1 := h.next a hn
  rw [h.next _ (fun hs => hn (slot_of_next hs)), e1, ha]
  exact seam_cases t

theorem Half.same_loop (h : Half x D c L j) (h' : Half x' D c L' j') {a b t u t' u'} (ha : j a = .inl t) (hb : j b = .inl u)
    (ha' : j' a = .inl t') (hb' : j' b = .inl u') (he : loopAt x t = loopAt x u) : loopAt x' t' = loopAt x' u' := by
  let f : T x → Option (Loop x') := ext j (fun a => lp x' (j' a)) none
  have hf : ∀ a, f (j a) = lp x' (j' a) := ext_at h.inj _ _
  have hs : ∀ t, (∃ a, j a = .inl t) → f (.inl (seam (P1177.sphere x) t)) = f (.inl t) := by
    rintro t ⟨a, ha⟩
    obtain ⟨t', ha'⟩ := (h.crossed_iff h' a).1 ⟨t, ha⟩
    rcases h.seam_at ha with h1 | ⟨⟨q, hq⟩, h1⟩
    · rw [← h1, ← ha, hf, hf]
      rcases h'.seam_at ha' with h2 | ⟨⟨q, hq⟩, -⟩
      · rw [h2, ha']; exact congrArg some (loop_seam t')
      · obtain ⟨s, hs⟩ := (h.crossed_iff h' _).1 ⟨_, h1⟩
        rw [hq] at hs; cases hs
    · rw [← h1, ← ha, hf, hf]
      rcases h'.seam_at ha' with h2 | ⟨-, h2⟩
      · obtain ⟨s, hs⟩ := (h.crossed_iff h' _).2 ⟨_, h2⟩
        rw [hq] at hs; cases hs
      · rw [h2, ha']; exact congrArg some (loop_seam t')
  have key : f (.inl t) = f (.inl u) := by
    refine loop_const (fun t => f (.inl t)) (fun t => ?_) (fun t => ?_) he
    · change f (tutteFlip _ (.inl t)) = f (.inl t)
      by_cases hr : ∃ a, j a = .inl t
      · obtain ⟨a, ha⟩ := hr
        rw [← ha, ← h.flip, hf, hf, h'.flip, lp_flip]
      · have hr' : ¬ ∃ a, j a = tutteFlip _ (.inl t) := fun ⟨a, ha⟩ => hr ⟨_, by rw [h.flip, ha, flip_flip']⟩
        exact (ext_off _ _ hr').trans (ext_off _ _ hr).symm
    · by_cases hr : ∃ a, j a = .inl t
      · exact hs t hr
      · have hr' : ¬ ∃ a, j a = .inl (seam (P1177.sphere x) t) := fun h1 => hr (h.stay (loop_seam t) h1)
        exact (ext_off _ _ hr').trans (ext_off _ _ hr).symm
  rw [← ha, ← hb, hf, hf, ha', hb'] at key
  exact Option.some.inj key

theorem color_flip (y : T x) : P70.sideColor _ (tutteFlip _ y) = (P70.sideColor _ y ^^ decide (∃ t, y = .inl t)) := by
  have := P70.sideColor_flip _ y
  by_cases h : ∃ t, y = .inl t
  · have := this.2 h
    rw [decide_eq_true h]; revert this
    generalize P70.sideColor _ y = a; generalize P70.sideColor _ (tutteFlip _ y) = b
    cases a <;> cases b <;> simp
  · have := not_not.1 (fun h1 => h (this.1 h1))
    rw [decide_eq_false h, ← this]; simp

theorem Half.same_color (h : Half x D c L j) (h' : Half x' D c L' j') (a) : P70.sideColor _ (j a) = P70.sideColor _ (j' a) := by
  have hf : ∀ a, P70.sideColor _ (j a) = P70.sideColor _ (j' a) → P70.sideColor _ (j (diskFlip D a)) = P70.sideColor _ (j' (diskFlip D a)) := by
    intro a ha
    rw [h.flip, h'.flip, color_flip, color_flip, ha]
    congr 2
    exact propext (h.crossed_iff h' a)
  refine connected D (S := fun a => P70.sideColor _ (j a) = P70.sideColor _ (j' a)) (fun a ha => ?_) (fun a ha => ?_) hf a
  · exact (h.color a ⟨0, ha⟩).trans (h'.color a ⟨0, ha⟩).symm
  · rw [h.turn _ P1253.color_end, h'.turn _ P1253.color_end]; exact hf a ha

/-- A flag belongs to a blue triangle: read in the disk. -/
theorem Half.edge (h : Half x D c L j) {a t} (ha : j a = .inl t) :
    t.1.1 ∈ (P1177.sphere x).2 ↔ (diskCrossed D (diskNext D a) ↔ P70.sideColor _ (j a) = true) := by
  have h1 : diskCrossed D (diskNext D a) ↔ P70.firstFlag (P1177.sphere x) t := by
    rw [h.cross, h.next a fun hs => h.slot_base hs _ ha, ha]
    by_cases ht : P70.firstFlag (P1177.sphere x) t
    · exact iff_of_true ⟨_, P70.tutteNext_first _ t ht⟩ ht
    · refine iff_of_false ?_ ht
      rw [P70.tutteNext_second _ t ht]; rintro ⟨_, h⟩; cases h
  rw [h1, ha]
  change _ ↔ ((t.2 = decide (t.1.1 ∉ (P1177.sphere x).2)) ↔ (!t.2) = true)
  by_cases hm : t.1.1 ∈ (P1177.sphere x).2 <;> cases t.2 <;> simp [hm]

/-- Flags in the disk are counted by its darts. -/
theorem Half.count (h : Injective j) (p : ST1.Flag (ST4.size x.1) → Prop) [DecidablePred p] (hp : ∀ t, p t → ∃ a, j a = .inl t) :
    (Finset.univ.filter p).card = (Finset.univ.filter fun a => ∃ t, j a = .inl t ∧ p t).card := by
  refine Finset.card_bij (fun t ht => (hp t (Finset.mem_filter.1 ht).2).choose) (fun t ht => ?_) (fun t ht u hu he => ?_) fun a ha => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, t, (hp t (Finset.mem_filter.1 ht).2).choose_spec, (Finset.mem_filter.1 ht).2⟩
  · have e1 := (hp t (Finset.mem_filter.1 ht).2).choose_spec
    have e2 := (hp u (Finset.mem_filter.1 hu).2).choose_spec
    rw [he, e2] at e1
    exact (Sum.inl.inj e1).symm
  · obtain ⟨-, t, h1, h2⟩ := Finset.mem_filter.1 ha
    refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h ?_⟩
    rw [(hp t h2).choose_spec, h1]

theorem Half.same_count (h : Half x D c L j) (h' : Half x' D c L' j') {a t t'} (ha : j a = .inl t) (ha' : j' a = .inl t')
    (q : Prop → Prop) :
    (Finset.univ.filter fun u => loopAt x u = loopAt x t ∧ q (u.1.1 ∈ (P1177.sphere x).2)).card =
      (Finset.univ.filter fun u => loopAt x' u = loopAt x' t' ∧ q (u.1.1 ∈ (P1177.sphere x').2)).card := by
  rw [Half.count h.inj _ fun u hu => h.stay hu.1.symm ⟨a, ha⟩, Half.count h'.inj _ fun u hu => h'.stay hu.1.symm ⟨a, ha'⟩]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    obtain ⟨u', hu'⟩ := (h.crossed_iff h' b).1 ⟨u, hu⟩
    refine ⟨u', hu', h.same_loop h' hu ha hu' ha' h1, ?_⟩
    have := h'.edge hu'
    rw [← h.same_color h', ← h.edge hu] at this
    rwa [propext this]
  · rintro ⟨u, hu, h1, h2⟩
    obtain ⟨u', hu'⟩ := (h.crossed_iff h' b).2 ⟨u, hu⟩
    refine ⟨u', hu', h'.same_loop h hu ha' hu' ha h1, ?_⟩
    have := h.edge hu'
    rw [h.same_color h', ← h'.edge hu] at this
    rwa [propext this]

theorem Half.same_blue (h : Half x D c L j) (h' : Half x' D c L' j') {a t t'} (ha : j a = .inl t) (ha' : j' a = .inl t') :
    blue x (loopAt x t) = blue x' (loopAt x' t') := by
  unfold blue bluePerimeter
  congr 1
  convert h.same_count h' ha ha' fun p => p <;> rfl

theorem Half.same_red (h : Half x D c L j) (h' : Half x' D c L' j') {a t t'} (ha : j a = .inl t) (ha' : j' a = .inl t') :
    red x (loopAt x t) = red x' (loopAt x' t') := by
  unfold red redPerimeter
  congr 1
  convert h.same_count h' ha ha' fun p => ¬ p <;> rfl

theorem Half.stay_flip (h : Half x D c L j) {y : T x} (hy : ¬ ∃ a, j a = y) : ¬ ∃ a, j a = tutteFlip _ y :=
  fun ⟨a, ha⟩ => hy ⟨diskFlip D a, by rw [h.flip, ha, flip_flip']⟩

/-- One enters the disk only through its boundary. -/
theorem Half.enter (h : Half x D c L j) {y : T x} (hy : ¬ ∃ a, j a = y) {b} (hb : tutteNext _ y = j b) : Slot D b := by
  by_contra hs
  obtain ⟨a, rfl⟩ : ∃ a, diskNext D a = b := ⟨P84.dP D |>.symm b, by rw [← P84.dP_apply]; exact Equiv.apply_symm_apply _ _⟩
  rw [h.next a fun h1 => hs h1.next] at hb
  exact hy ⟨a, ((P70.tutteNextPerm _).injective hb).symm⟩

/-- **Components in front are those of the disk alone.** -/
theorem Half.same_rc (h : Half x D c L j) (h' : Half x' D c L' j') {e t t'} (he : j e = .inl t) (he' : j' e = .inl t') {a b}
    (hab : rc x (loopAt x t) (j a) = rc x (loopAt x t) (j b)) : rc x' (loopAt x' t') (j' a) = rc x' (loopAt x' t') (j' b) := by
  set R := rc x' (loopAt x' t') with hR
  obtain ⟨r, hr⟩ := bd_exists D (pos_of_dart a) 0
  have hfl : ∀ a, (∀ u, j' a = .inl u → loopAt x' u ≠ loopAt x' t') → R (j' (diskFlip D a)) = R (j' a) := fun a ha => by
    rw [h'.flip]; exact rc_flip ha
  have hsl : ∀ m a, boundaryDart D m = some a → R (j' a) = R (j' r) := by
    intro m
    induction m with
    | zero => intro a ha; rw [Option.some.inj (hr.symm.trans ha)]
    | succ m ih =>
      intro a ha
      obtain ⟨b, hb⟩ := bd_exists D (pos_of_dart a) m
      obtain rfl : diskNext D b = a := Option.some.inj ((bd_next D hb).symm.trans ha)
      rw [h'.turn R (rc_rot _), hfl b fun u hu => absurd hu (h'.slot_base ⟨m, hb⟩ u), ih b hb]
  have hsl' : ∀ {a}, Slot D a → R (j' a) = R (j' r) := fun ⟨m, hm⟩ => hsl m _ hm
  let f := ext j (fun a => R (j' a)) (R (j' r))
  have hf : ∀ a, f (j a) = R (j' a) := ext_at h.inj _ _
  have h1 : ∀ y, f (tutteNext _ y) = f (tutteFlip _ y) := by
    intro y
    by_cases hy : ∃ a, j a = y
    · obtain ⟨a, rfl⟩ := hy
      rw [← h.flip, hf]
      by_cases hs : Slot D a
      · obtain ⟨u, hu, hl⟩ := h.out a hs
        rw [hu, hfl a fun u hu => absurd hu (h'.slot_base hs u), hsl' hs]
        exact ext_off _ _ fun ⟨b, hb⟩ => h.off u hl b hb
      · rw [← h.next a hs, hf, h'.turn R (rc_rot _)]
    · refine Eq.trans ?_ (ext_off _ _ (h.stay_flip hy)).symm
      by_cases hz : ∃ b, j b = tutteNext _ y
      · obtain ⟨b, hb⟩ := hz
        rw [← hb, hf, hsl' (h.enter hy hb.symm)]
      · exact ext_off _ _ hz
  have h2 : ∀ y, (∀ u, y = .inl u → loopAt x u ≠ loopAt x t) → f (tutteFlip _ y) = f y := by
    intro y hl
    by_cases hy : ∃ a, j a = y
    · obtain ⟨a, rfl⟩ := hy
      rw [← h.flip, hf, hf]
      refine hfl a fun u hu hc => ?_
      obtain ⟨u', hu'⟩ := (h.crossed_iff h' a).2 ⟨u, hu⟩
      exact hl u' hu' (h'.same_loop h hu he' hu' he hc)
    · exact (ext_off _ _ (h.stay_flip hy)).trans (ext_off _ _ hy).symm
  have := rc_const f h1 h2 hab
  rwa [hf, hf] at this

end CriticalFK.P1780
