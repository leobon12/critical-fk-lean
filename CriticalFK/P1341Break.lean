import CriticalFK.P1291Events

/-! P1341: the first step after which the target of a second route is no longer on the side of the
first route. The two survivors are then the two different pieces of this step, and the lengths of
their sides are bounded by the height of the second target. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1341
open I01 S03 S08 S48 P656 P659 P1291

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- Two steps with the same pieces: equal, or two bridges with the pieces exchanged. -/
def Compare (n : ℕ) : F14.Step → F14.Step → Prop
  | .bridge s j, .bridge s' j' => (s' = s ∧ j' = j) ∨ (s' = s.other ∧ j + j' + 2 = n)
  | .face s runs, .face s' runs' => s' = s ∧ runs' = runs
  | _, _ => False

/-- The two steps out of one rooted disk have the same pieces, perhaps with roles exchanged. -/
theorem raw_compare {D : Filling} {a a' : F14.Step} {C R C' R' : Piece D}
    (h : Raw D a C R) (h' : Raw D a' C' R') {c : Side} (hs : P480.Fits c a) (hs' : P480.Fits c a') :
    Compare D.1 a a' := by
  obtain ⟨E, hE⟩ := h.attach
  obtain ⟨E', hE'⟩ := h'.attach
  have h1 : P480.FAttach D a C.filling E.filling := ⟨C, E, rfl, rfl, hE⟩
  have h2 : P480.FAttach D a' C'.filling E'.filling := ⟨C', E', rfl, rfl, hE'⟩
  generalize C.filling = C, E.filling = E, C'.filling = C', E'.filling = E' at h1 h2
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩ <;> rcases a' with ⟨_ | _, j'⟩ | ⟨t', runs'⟩ <;> dsimp only [Compare]
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_left D C E j).mp h1
    obtain ⟨h1', E₀', _, h3', h4'⟩ := (P480.fatt_left D C' E' j').mp h2
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    exact .inl ⟨rfl, h1'.symm.trans h1⟩
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_left D C E j).mp h1
    obtain ⟨h1', E₀', _, h3', h4'⟩ := (P480.fatt_right D C' E' j').mp h2
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    exact .inr ⟨rfl, by omega⟩
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_left D C E j).mp h1
    obtain ⟨h0', h1', E₀', _, h3', h4'⟩ := (P480.fatt_face D C' E' t' runs').mp h2
    obtain ⟨w, hw⟩ := P480.reads_runs t' runs' h0' _ h1'
    exact P480.not_both h4 h4' h0' (h4'.bound h3') hw
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_right D C E j).mp h1
    obtain ⟨h1', E₀', _, h3', h4'⟩ := (P480.fatt_left D C' E' j').mp h2
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    exact .inr ⟨rfl, by omega⟩
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_right D C E j).mp h1
    obtain ⟨h1', E₀', _, h3', h4'⟩ := (P480.fatt_right D C' E' j').mp h2
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    exact .inl ⟨rfl, h1'.symm.trans h1⟩
  · obtain ⟨h1, E₀, _, h3, h4⟩ := (P480.fatt_right D C E j).mp h1
    obtain ⟨h0', h1', E₀', _, h3', h4'⟩ := (P480.fatt_face D C' E' t' runs').mp h2
    obtain ⟨w, hw⟩ := P480.reads_runs t' runs' h0' _ h1'
    exact P480.not_both h4 h4' h0' (h4'.bound h3') hw
  · obtain ⟨-, E₀, _, h3, h4⟩ := (P480.fatt_left D C' E' j').mp h2
    obtain ⟨h0', h1', E₀', _, h3', h4'⟩ := (P480.fatt_face D C E t runs).mp h1
    obtain ⟨w, hw⟩ := P480.reads_runs t runs h0' _ h1'
    exact P480.not_both h4 h4' h0' (h4'.bound h3') hw
  · obtain ⟨-, E₀, _, h3, h4⟩ := (P480.fatt_right D C' E' j').mp h2
    obtain ⟨h0', h1', E₀', _, h3', h4'⟩ := (P480.fatt_face D C E t runs).mp h1
    obtain ⟨w, hw⟩ := P480.reads_runs t runs h0' _ h1'
    exact P480.not_both h4 h4' h0' (h4'.bound h3') hw
  · obtain rfl : t = c := hs
    obtain rfl : t' = t := hs'
    obtain ⟨h0, h1, E₀, _, h3, h4⟩ := (P480.fatt_face D C E t' runs).mp h1
    obtain ⟨h0', h1', E₀', _, h3', h4'⟩ := (P480.fatt_face D C' E' t' runs').mp h2
    obtain ⟨w, hw⟩ := P480.reads_runs t' runs h0 _ h1
    obtain ⟨w', hw'⟩ := P480.reads_runs t' runs' h0' _ h1'
    obtain ⟨h5, -, -⟩ := h4.pieces_unique h4' h0 (h4.bound h3) hw h0' (h4'.bound h3') hw'
    exact ⟨rfl, (P480.runWord_inj h5).symm⟩

/-- **The separating step.** The first route leaves the second target behind, the second goes on. -/
theorem fork_break {s : Side} {h : ℕ} {g : SlotFrame} {z : PeelState (ST1.representative x.1.1)}
    (H : Fork s h z.frame g) (hz : Located z.disk)
    {a b : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) (hb : IsPeelEvent x ⟨z.disk, g⟩ b)
    (hh : a.after.frame.lengths.get s ≤ h) :
    b.after.frame.lengths.get s.other + a.after.frame.lengths.get s < h ∧
      a.after.frame.lengths.get s.other = z.frame.lengths.get s.other := by
  obtain ⟨D, r, hr⟩ := valid_rooted ha.1
  have hr' : Rooted ⟨z.disk, g⟩ D r := ⟨hr.1, by
    show _ = some g.active
    rw [H.active]; exact hr.2⟩
  obtain ⟨f, u, hraw, -, -⟩ := event_raw hr ha
  obtain ⟨f', u', hraw', -, -⟩ := event_raw hr' hb
  have hcmp := raw_compare hraw hraw' (event_fits_root hz hr ha) (event_fits_root (z := ⟨z.disk, g⟩) hz hr' hb)
  have hp : D.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter ha.1)
  have hp' : z.frame.lengths.perimeter = z.frame.lengths.get s + z.frame.lengths.get s.other + 2 := by
    cases s <;> simp only [SideLengths.perimeter, SideLengths.get, F14.Side.other] <;> omega
  have n1 := H.near_length; have n2 := H.far_length; have n3 := H.lt
  simp only [← lengths_side] at n1 n2 n3
  have sa := ha.2.2.2.1
  have sb := hb.2.2.2.1
  dsimp only at sb
  generalize a.after.frame.lengths = A at *
  generalize b.after.frame.lengths = B at *
  generalize z.frame.lengths = Z at *
  generalize g.lengths = G at *
  generalize a.step = p at *
  generalize b.step = q at *
  cases p with
  | bridge t j =>
    simp only [S08.lengthStep] at sa
    split_ifs at sa with c1
    obtain rfl := Option.some.inj sa
    rcases side_cases s t with rfl | rfl
    · rw [(get_other _ _ _).1] at hh ⊢
      rw [(get_other _ _ _).2.1]
      cases q with
      | face => exact hcmp.elim
      | bridge t' j' =>
        simp only [S08.lengthStep] at sb
        split_ifs at sb with c2
        obtain rfl := Option.some.inj sb
        rcases hcmp with ⟨rfl, rfl⟩ | ⟨rfl, hj⟩
        · omega
        · rw [(get_other _ _ _).2.2.2]
          exact ⟨by omega, rfl⟩
    · rw [(get_other _ _ _).2.2.1] at hh
      omega
  | face t runs =>
    simp only [S08.lengthStep] at sa
    split_ifs at sa with c1
    obtain rfl := Option.some.inj sa
    rcases side_cases s t with rfl | rfl
    · rw [(get_other _ _ _).1] at hh
      cases q with
      | bridge => exact hcmp.elim
      | face t' runs' =>
        obtain ⟨rfl, rfl⟩ := hcmp
        simp only [S08.lengthStep] at sb
        split_ifs at sb with c2
        omega
    · rw [(get_other _ _ _).2.2.1] at hh
      omega

/-- The lengths before step `n` of a trace which starts at `z`. -/
def lengthsAt (z : PeelState (ST1.representative x.1.1))
    (L : List (PeelEvent (ST1.representative x.1.1))) (n : ℕ) : SideLengths :=
  match n with
  | 0 => z.frame.lengths
  | n + 1 => ((L[n]?).map (·.after.frame.lengths)).getD z.frame.lengths

/-- **The separation of two traces** in related maps. -/
theorem trace_break (S : Across x y) {s : Side} {h : ℕ} (fuel : ℕ) :
    ∀ (fuel' : ℕ) (z : PeelState (ST1.representative x.1.1)) (g : SlotFrame)
      (z' : PeelState (ST1.representative y.1.1)), z.Valid → z'.Valid →
      Located z.disk → Located z'.disk → Fork s h z.frame g → StateRel S ⟨z.disk, g⟩ z' → ∀ n : ℕ,
      (∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a →
        h < a.after.frame.lengths.get s) →
      ∀ (a : PeelEvent (ST1.representative x.1.1)) (b : PeelEvent (ST1.representative y.1.1)),
        (peelTrace x fuel z)[n]? = some a → (peelTrace y fuel' z')[n]? = some b →
        a.after.frame.lengths.get s ≤ h →
        b.after.frame.lengths.get s.other + a.after.frame.lengths.get s < h ∧
          a.after.frame.lengths.get s.other =
            (lengthsAt z (peelTrace x fuel z) n).get s.other := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ n _ a _ ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro fuel' z g z' hv hv' hz hz' H hS n hn a b ha hb hh
    cases fuel' with
    | zero => simp [peelTrace] at hb
    | succ fuel' =>
      cases hp : nextPeel x z with
      | none => simp [peelTrace, hp] at ha
      | some c =>
        cases hq : nextPeel y z' with
        | none => simp [peelTrace, hq] at hb
        | some c' =>
          have hc := nextPeel_some hp
          have hc' := nextPeel_some hq
          simp only [peelTrace, hp, hq] at ha hb hn ⊢
          cases n with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha hb
            have hgv : (PeelState.mk z.disk g).Valid := H.valid hv
            obtain ⟨d, hd⟩ := event_exists_transfer S.symm (z := z') (z' := ⟨z.disk, g⟩) hz'
              hz.toPlaced hgv (hS.symm (S := S)) hc'
            obtain ⟨-, -, e3⟩ := events_related S (z := ⟨z.disk, g⟩) hz hz' hS hd hc'
            have hl : c'.after.frame.lengths = d.after.frame.lengths := by
              rw [e3.2]; exact frameMap_lengths _ _
            rw [hl]
            exact fork_break H hz hc hd hh
          | succ n =>
            simp only [List.getElem?_cons_succ] at ha hb
            have h0 := hn 0 (by omega) c (by simp)
            rw [lengths_side] at h0
            obtain ⟨g', hd, H'⟩ := fork_event H hc h0
            obtain ⟨-, -, e3⟩ := events_related S (z := ⟨z.disk, g⟩) hz hz' hS hd hc'
            have := ih fuel' c.after g' c'.after hc.2.1 hc'.2.1 (event_located hz hc).2
              (event_located hz' hc').2 H' e3 n
              (fun i hi a ha => hn (i + 1) (by omega) a (by simpa using ha)) a b ha hb hh
            refine ⟨this.1, this.2.trans ?_⟩
            cases n with
            | zero => rfl
            | succ n =>
              have hlt := (List.getElem?_eq_some_iff.1 ha).1
              simp only [lengthsAt, List.getElem?_cons_succ]
              rw [List.getElem?_eq_getElem (by omega)]
              rfl

#print axioms trace_break
end CriticalFK.P1341
