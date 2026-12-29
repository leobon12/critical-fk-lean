import CriticalFK.P1616Sides
import CriticalFK.P1616Fan

/-! P1616: `P1158.Gap5`. Both fans correspond outside of the address of the disk which is replaced. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 S08 S48 P656 P1158

/-- The cut of a sample along its marked loop. -/
structure Cuts (x : PalmSample) (c : P191.CutCode) (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) : Prop where
  ring : Cutting x.2.2 c.2.1 c.2.2.1 c.2.2.2 e
  embed : embeddedCut (markedLoop x) = some (P659.ringDisk e x.2.2 false,P659.ringDisk e x.2.2 true)
  loc : ∀ s, P659.Located (P659.ringDisk e x.2.2 s)
  code : c.1 = (palmBlue x,palmRed x)

theorem cuts_exist (x : PalmSample) (hx : x.2.2.2 = false) : ∃ c e, Cuts x c e := by
  obtain ⟨e, h, he⟩ := P659.chosen_cut P660.ring_law x hx
  have h' := h
  obtain ⟨-, hp, h1, -, hf, hn, hcr, i, -, h0⟩ := h'
  exact ⟨_, e, cutting_of h, he, (P659.ringSides_of_cut e hp hx hf hn hcr h0).located, h1⟩

theorem nil_or_snoc (q : List ℕ) : q = [] ∨ ∃ p i, q = p ++ [i] := by
  rcases List.eq_nil_or_concat q with h | ⟨p, i, h⟩
  · exact .inl h
  · exact .inr ⟨p, i, by simpa using h⟩

/-- The first caller on a side. -/
abbrev root {x : PalmSample} {c : P191.CutCode} (e : Sd x ≃ RingDart c.2.2.1 c.2.2.2) (s : Bool) : FC x :=
  freshCaller x.2.1 (P659.ringDisk e x.2.2 s) true

theorem address_side (a : S12.Address) : ∃ s q, a = sideAddress s q := by
  rcases a with _ | ⟨_ | i, a⟩
  · exact ⟨false, [], rfl⟩
  · exact ⟨true, a, rfl⟩
  · exact ⟨false, i :: a, rfl⟩

theorem side_prefix (s : Bool) {b q : List ℕ} (h : b <+: q) : sideAddress s b <+: sideAddress s q := by
  obtain ⟨r, rfl⟩ := h
  cases s
  · rcases b with _ | ⟨i, b⟩
    · exact List.nil_prefix
    · exact ⟨r, rfl⟩
  · exact ⟨r, rfl⟩

theorem side_injective (s : Bool) {b q : List ℕ} (h : sideAddress s b = sideAddress s q) : b = q := by
  cases s
  · rcases b with _ | ⟨i, b⟩ <;> rcases q with _ | ⟨j, q⟩ <;> simp_all [sideAddress]
  · simpa [sideAddress] using h

theorem side_dropLast (s : Bool) (p : List ℕ) (i : ℕ) : (sideAddress s (p ++ [i])).dropLast = sideAddress s p := by
  cases s
  · rcases p with _ | ⟨j, p⟩
    · rfl
    · change ((j+1) :: (p ++ [i])).dropLast = (j+1) :: p
      rw [← List.cons_append, List.dropLast_concat]
  · change (0 :: (p ++ [i])).dropLast = 0 :: p
    rw [← List.cons_append, List.dropLast_concat]

section one
variable {x : PalmSample} {c : P191.CutCode} {e : Sd x ≃ RingDart c.2.2.1 c.2.2.2}

theorem Cuts.finite (H : Cuts x c e) (s : Bool) (a : List ℕ) :
    finiteCaller x (sideAddress s a) = descendCaller x.2.1 (root e s) a := P659.finiteCaller_cut H.embed s a

theorem Cuts.finite_last (H : Cuts x c e) (s : Bool) (p : List ℕ) (i : ℕ) :
    finiteCaller x (sideAddress s (p ++ [i])) =
      (descendCaller x.2.1 (root e s) p).bind fun g => (callerChildren x.2.1 g)[i]? := by
  rw [H.finite, descend_append]
  congr 1
  funext g
  simp only [descendCaller]
  cases (callerChildren x.2.1 g)[i]? <;> rfl

theorem Cuts.mosaic (H : Cuts x c e) (s : Bool) (a : List ℕ) :
    mosaicCaller x (sideAddress s a) = descendMosaicCaller x (root e s) a := by
  cases s <;> cases a <;> simp [sideAddress, mosaicCaller, H.embed, descendMosaicCaller, bind, Option.bind]

theorem Cuts.root_loc (H : Cuts x c e) {s : Bool} {q : List ℕ} {d : FC x}
    (hd : descendCaller x.2.1 (root e s) q = some d) : P659.Located d.disk :=
  P1311.descend_located q (H.loc s) hd

/-- The two first callers were not cut off by a step. -/
theorem Cuts.root_not_cut (H : Cuts x c e) (s : Bool) : ¬ Cut x (sideAddress s []) := by
  rintro ⟨d, g, hd, hg, a, ha, hda⟩
  rw [H.finite] at hd
  obtain rfl : root e s = d := Option.some.inj hd
  have hg : finiteCaller x (sideAddress false []) = some g := by cases s <;> exact hg
  rw [H.finite] at hg
  obtain rfl : root e false = g := Option.some.inj hg
  have hdisk : P659.ringDisk e x.2.2 s = a.child := by
    have := congrArg FanCaller.disk hda
    rwa [P505.detachedCaller_disk] at this
  obtain ⟨z, hz, hza, hsub⟩ := caller_state (H.loc false) ha
  cases s with
  | false => exact child_smaller hza (hsub.trans (by rw [← hdisk]; exact subset_rfl))
  | true =>
    rcases Nat.eq_zero_or_pos a.child.filling.1 with hp | hp
    · cases hs : a.step with
      | bridge s j =>
        have h1 := congrArg FanCaller.positive hda
        simp only [detachedCaller, hs, freshCaller] at h1
        split_ifs at h1
      | face s runs =>
        have h1 := hsub (face_anchor hz hza hs hp).1
        rw [← hdisk] at h1
        have h2 := side_off e x.2.2 H.ring.pos 0 true false
        rw [H.ring.ps_zero] at h2
        exact h2 h1
    · obtain ⟨b, -⟩ := P490.bd_exists a.child.filling.2 hp 0
      have h1 : a.child.dart b ∈ range (P659.ringDisk e x.2.2 false).dart :=
        hsub ((P913.event_split hza).1 ⟨b, rfl⟩)
      have h2 : a.child.dart b ∈ range (P659.ringDisk e x.2.2 true).dart := by rw [hdisk]; exact ⟨b, rfl⟩
      exact disjoint_left.1 (sides_apart e x.2.2 (by simp)) h1 h2

theorem Cuts.cut_iff (H : Cuts x c e) (s : Bool) (p : List ℕ) (i : ℕ) : Cut x (sideAddress s (p ++ [i])) ↔
    ∃ g d, descendCaller x.2.1 (root e s) p = some g ∧ (callerChildren x.2.1 g)[i]? = some d ∧ IsDet x.2.1 g d := by
  unfold P1158.Cut
  rw [side_dropLast, H.finite_last, H.finite]
  constructor
  · rintro ⟨d, g, hd, hg, he⟩
    rw [hg] at hd
    exact ⟨g, d, hg, hd, he⟩
  · rintro ⟨g, d, hg, hd, he⟩
    exact ⟨d, g, by rw [hg]; exact hd, hg, he⟩

variable {D : ED x} {l : S12.Address}

/-- The place of D: it is the disk of a child which was cut off by a step. -/
theorem Cuts.place (H : Cuts x c e) (hl : HoleDisk l x D) (hcut : Cut x l) :
    ∃ s p i g a, l = sideAddress s (p ++ [i]) ∧ descendCaller x.2.1 (root e s) p = some g ∧
      a ∈ callerTrace x.2.1 g ∧ core a.child = core D := by
  obtain ⟨s, q, rfl⟩ := address_side l
  rcases nil_or_snoc q with rfl | ⟨p, i, rfl⟩
  · exact absurd hcut (H.root_not_cut s)
  obtain ⟨g, d, hg, hd, a, ha, hda⟩ := (H.cut_iff s p i).1 hcut
  obtain ⟨d', hd', hc⟩ := hl
  rw [H.finite_last, hg] at hd'
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  refine ⟨s, p, i, g, a, rfl, hg, ha, ?_⟩
  rwa [hda, P505.detachedCaller_disk] at hc

/-- A caller with the disk D lies at l or below. -/
theorem Cuts.core_below (H : Cuts x c e) (hD : 0 < D.filling.1) (hl : HoleDisk l x D) (hcut : Cut x l)
    {A : S12.Address} {d} (hd : finiteCaller x A = some d) (hc : core d.disk = core D) : l <+: A := by
  by_contra hA
  obtain ⟨dl, hdl, hcl⟩ := id hl
  obtain ⟨u, hu⟩ := disk_nonempty hD
  by_cases hab : Above A l
  · obtain ⟨s, p, i, g, a, rfl, hg, ha, hca⟩ := H.place hl hcut
    refine det_smaller (H.root_loc hg) ha ?_
    change rg g.disk ⊆ rg a.child
    rw [core_range hca, ← core_range hc]
    have hg' : finiteCaller x (sideAddress s p) = some g := (H.finite s p).trans hg
    by_cases he : A = sideAddress s p
    · subst he
      obtain rfl := Option.some.inj (hd.symm.trans hg')
      exact subset_rfl
    have hab' : Above A (sideAddress s p) := by
      rcases hab with ⟨rfl, -, h2⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨rfl, fun h => he h.symm, ?_⟩
        cases s
        · rcases p with _ | ⟨j, p⟩
          · exact absurd rfl he
          · simp [sideAddress]
        · exact absurd rfl h2
      · refine .inr ⟨h1, ?_, he⟩
        rw [← side_dropLast s p i]
        obtain ⟨r, hr⟩ := h2
        rcases nil_or_snoc r with rfl | ⟨r, j, rfl⟩
        · exact absurd (by simpa using hr) h3
        · rw [← hr, ← List.append_assoc, List.dropLast_concat]
          exact ⟨r, rfl⟩
    obtain ⟨c0, hc0, hsub⟩ := above_subset hab' hg'
    obtain rfl := Option.some.inj (hd.symm.trans hc0)
    exact hsub
  · exact disjoint_left.1 (callers_apart hd hdl hA hab) ((core_range hc).symm.subset hu)
      ((core_range hcl).symm.subset hu)
end one

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

section two
variable {c c' : P191.CutCode} {e : Sd x ≃ RingDart c.2.2.1 c.2.2.2} {e' : Sd x' ≃ RingDart c'.2.2.1 c'.2.2.2}

/-- The first callers on both sides correspond. -/
theorem roots (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (H : Cuts x c e) (H' : Cuts x' c' e')
    (hl : HoleDisk l x D) (hcut : Cut x l) :
    palmBlue x' = palmBlue x ∧ ∀ s, Pair D D' ρ (root e s) (root e' s) ∧ St D (root e s) := by
  obtain ⟨s, p, i, g, a, -, hg, ha, hca⟩ := H.place hl hcut
  have hsub : rg D ⊆ rg (P659.ringDisk e x.2.2 s) := by
    rw [← core_range hca]
    obtain ⟨z, -, hz, hs⟩ := caller_state (H.root_loc hg) ha
    exact ((P913.event_split hz).1.trans hs).trans (P913.descend_subset (x := x.2.1) p hg)
  obtain ⟨hc, hS⟩ := sides_lift h H.ring H'.ring H.loc H'.loc hsub
  refine ⟨?_, fun s' => ⟨⟨?_, ?_, ?_, H.loc s', H'.loc s'⟩, ?_⟩⟩
  · rw [H.code, H'.code] at hc
    exact congrArg Prod.fst hc
  · refine fresh_lift h ht (hS s') (H.loc s') (H'.loc s') true fun hp _ => ?_
    rw [outer_zero hp, outer_zero ((hS s').per.trans hp)]
    exact same_direction ht h.start
  · exact fresh_valid (x := x.2.1) _ (side_inj e _ s') true
  · exact fresh_valid (x := x'.2.1) _ (side_inj e' _ s') true
  · by_cases he : s' = s
    · subst he
      exact .inr ⟨p, g, hg, a, ha, hca⟩
    · exact .inl ((sides_apart e x.2.2 he).mono_right hsub)

/-- All callers outside of l. -/
theorem fan_pair (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (H : Cuts x c e) (H' : Cuts x' c' e')
    (hl : HoleDisk l x D) (hcut : Cut x l) (s : Bool) (q : List ℕ)
    (hq : l <+: sideAddress s q → sideAddress s q = l) :
    Option.Rel (fun d d' => Pair D D' ρ d d' ∧ (St D d ∨ core d.disk = core D))
      (descendCaller x.2.1 (root e s) q) (descendCaller x'.2.1 (root e' s) q) := by
  obtain ⟨-, hR⟩ := roots h ht H H' hl hcut
  refine descend_pair T h ht q (hR s).1 (.inl (hR s).2) fun b hb hne d hd hcd => hne ?_
  have h1 := H.core_below h.pos hl hcut ((H.finite s b).trans hd) hcd
  have h2 := side_prefix s hb
  have h3 := hq (h1.trans h2)
  refine side_injective s (h2.eq_of_length_le ?_)
  rw [h3]; exact h1.length_le

theorem half (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (H : Cuts x c e) (H' : Cuts x' c' e')
    (hl : HoleDisk l x D) (hcut : Cut x l) :
    HoleDisk l x' D' ∧
    (∀ a, (l <+: a → a = l) →
      Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a) ∧ (Cut x a ↔ Cut x' a)) ∧
    (∀ a, ¬ l <+: a → ∀ c c', finiteCaller x a = some c → finiteCaller x' a = some c' →
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) ∧
    ∀ b e, mosaicCaller x b = some e → ¬ rg e.disk ⊆ rg D →
      ∃ e', mosaicCaller x' b = some e' ∧ CallerLift D D' ρ e e' ∧
        List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 e) (callerTrace x'.2.1 e') := by
  refine ⟨?_, fun a ha => ?_, fun a ha u u' hu hu' => ?_, fun b u hu hn => ?_⟩
  · obtain ⟨d, hd, hc⟩ := id hl
    obtain ⟨s, q, rfl⟩ := address_side l
    have hr := fan_pair T h ht H H' hl hcut s q fun _ => rfl
    rw [← H.finite, ← H'.finite, hd] at hr
    cases hd' : finiteCaller x' (sideAddress s q) with
    | none => rw [hd'] at hr; cases hr
    | some d' =>
      rw [hd'] at hr
      cases hr with
      | some hr => exact ⟨d', hd', core_lift h hr.1.lift.disk hr.1.loc' hr.1.valid'.1 hc⟩
  · obtain ⟨s, q, rfl⟩ := address_side a
    have hr := fan_pair T h ht H H' hl hcut s q ha
    refine ⟨?_, ?_⟩
    · rw [H.finite, H'.finite]
      exact P659.option_rel_enrich hr fun _ _ _ _ hr => hr.1.lift
    rcases nil_or_snoc q with rfl | ⟨p, i, rfl⟩
    · exact iff_of_false (H.root_not_cut s) (H'.root_not_cut s)
    rw [H.cut_iff, H'.cut_iff]
    have hp : ¬ l <+: sideAddress s p := by
      intro h1
      have h2 := side_prefix s (List.prefix_append p [i])
      have h3 := ha (h1.trans h2)
      have h4 := side_injective s (h2.eq_of_length_le (by rw [h3]; exact h1.length_le))
      simpa using congrArg List.length h4
    have hr := fan_pair T h ht H H' hl hcut s p fun h => absurd h hp
    cases hg : descendCaller x.2.1 (root e s) p with
    | none =>
      cases hg' : descendCaller x'.2.1 (root e' s) p with
      | none => simp
      | some g' => rw [hg, hg'] at hr; cases hr
    | some g =>
      cases hg' : descendCaller x'.2.1 (root e' s) p with
      | none => rw [hg, hg'] at hr; cases hr
      | some g' =>
        rw [hg, hg'] at hr
        cases hr with
        | some hr =>
          have hs := hr.2.resolve_right fun hc => hp (H.core_below h.pos hl hcut ((H.finite s p).trans hg) hc)
          have hch := children_pair T h ht hr.1 hs i
          constructor
          · rintro ⟨_, d, h0, hd, hdet⟩
            obtain rfl := Option.some.inj h0
            rw [hd] at hch
            cases hd' : (callerChildren x'.2.1 g')[i]? with
            | none => rw [hd'] at hch; cases hch
            | some d' => rw [hd'] at hch; cases hch with | some hch => exact ⟨g', d', rfl, hd', hch.2.1 hdet⟩
          · rintro ⟨_, d', h0, hd', hdet⟩
            obtain rfl := Option.some.inj h0
            rw [hd'] at hch
            cases hd : (callerChildren x.2.1 g)[i]? with
            | none => rw [hd] at hch; cases hch
            | some d => rw [hd] at hch; cases hch with | some hch => exact ⟨g, d, rfl, hd, hch.2.2 hdet⟩
  · obtain ⟨s, q, rfl⟩ := address_side a
    have hr := fan_pair T h ht H H' hl hcut s q fun h => absurd h ha
    rw [← H.finite, ← H'.finite, hu, hu'] at hr
    cases hr with
    | some hr => exact hr.1.trace T h ht (hr.2.resolve_right fun hc => ha (H.core_below h.pos hl hcut hu hc))
  · obtain ⟨hP, hR⟩ := roots h ht H H' hl hcut
    obtain ⟨s, q, rfl⟩ := address_side b
    rw [H.mosaic] at hu
    obtain ⟨u', hu', hp, hs⟩ := mosaic_pair T h ht hP q (hR s).1 (.inl (hR s).2) u hu hn
    exact ⟨u', (H'.mosaic s q).trans hu', hp.lift, hp.trace T h ht hs⟩
end two

theorem Gap5_of : CriticalFK.P1158.Gap5 := by
  intro T l x x' D D' ρ h ht hl hcut
  obtain ⟨c, e, H⟩ := cuts_exist x h.bit
  obtain ⟨c', e', H'⟩ := cuts_exist x' h.bit'
  obtain ⟨h1, h2, h3, h4⟩ := half T h ht H H' hl hcut
  have hcut' : Cut x' l := (h2 l fun _ => rfl).2.1 hcut
  obtain ⟨-, -, -, g4⟩ := half T h.symm ht.symm H' H h1 hcut'
  refine ⟨h1, h2, h3, h4, fun b u' hu' hn => ?_⟩
  obtain ⟨u, hu, hl', hr⟩ := g4 b u' hu' hn
  exact ⟨u, hu, callerLift_symm hl', forall₂_flip hr fun _ _ => eventLift_symm⟩

end CriticalFK.P1616

#print axioms CriticalFK.P1616.Gap5_of
