import CriticalFK.P490Flag
import CriticalFK.P490Disk
import CriticalFK.P191Disjoint

/-! P490: the closed side of a capped disk, flag by flag: all flags of the disk, and of each ring flag the part
`p.2 ≤ 1/3`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)

abbrev mp : Decorated (ST4.size J.index) := representative J.sample.1

/-- Flags of the ring. -/
def Ring (t : Flag (ST4.size J.index)) : Prop := ∃ y, J.darts (.inl t) = .inr y

variable {J}

theorem cap_next {i : Fin (D.1+0)} : ringNext (capWord D.1) D.2 pointDisk (.inr (i, true)) = .inr (i, false) := by
  simp [ringNext, capWord]

theorem flag_cases (t : Flag (ST4.size J.index)) (h : J.Exact) : Ring J t ∨ ∃ a, J.darts (.inl t) = .inl (.inl a) ∧ diskCrossed D.2 a := by
  have h1 := (h.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
  rcases h2 : J.darts (.inl t) with (a | a) | y
  · rw [h2] at h1; exact .inr ⟨a, rfl, h1⟩
  · exact Fin.elim0 a
  · exact .inl ⟨y, h2⟩

theorem ring_flag (h : J.Exact) (y : Fin (D.1+0) × Bool) : ∃ t, J.darts (.inl t) = .inr y := by
  obtain ⟨t, ht⟩ := (h.2.2.2.1 (J.darts.symm (.inr y))).2 (by rw [Equiv.apply_symm_apply]; trivial)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

/-- The two flags of one ring triangle. -/
theorem ring_seam (h : J.Exact) {t : Flag (ST4.size J.index)} {i : Fin (D.1+0)} (ht : J.darts (.inl t) = .inr (i, true)) :
    P70.firstFlag (mp J) t ∧ J.darts (.inl (seam (mp J) t)) = .inr (i, false) := by
  have h1 := h.2.2.1 (.inl t)
  rw [ht, cap_next] at h1
  by_cases h2 : P70.firstFlag (mp J) t
  · refine ⟨h2, ?_⟩
    rw [← h1]; exact congrArg J.darts (ite_eq_left h2).symm
  · have h3 : tutteNext (mp J) (.inl t) = .inr (triangleOf (mp J) t) := ite_eq_right h2
    rw [h3] at h1
    obtain ⟨u, hu⟩ := (h.2.2.2.1 (.inr (triangleOf (mp J) t))).2 (by rw [h1]; trivial)
    cases hu

theorem ring_seam' (h : J.Exact) {t : Flag (ST4.size J.index)} {i : Fin (D.1+0)} (ht : J.darts (.inl t) = .inr (i, false)) :
    J.darts (.inl (seam (mp J) t)) = .inr (i, true) := by
  obtain ⟨u, hu⟩ := ring_flag h (i, true)
  have h1 := (ring_seam h hu).2
  have : t = seam (mp J) u := Sum.inl.inj (J.darts.injective (ht.trans h1.symm))
  rw [this, P70.seam_involutive]; exact hu

theorem ring_seam_iff (h : J.Exact) (t : Flag (ST4.size J.index)) : Ring J (seam (mp J) t) ↔ Ring J t := by
  have key : ∀ t, Ring J t → Ring J (seam (mp J) t) := by
    rintro t ⟨⟨i, _ | _⟩, ht⟩
    · exact ⟨_, ring_seam' h ht⟩
    · exact ⟨_, (ring_seam h ht).2⟩
  exact ⟨fun h1 => by have := key _ h1; rwa [P70.seam_involutive] at this, key t⟩

theorem ring_one_iff (h : J.Exact) (t : Flag (ST4.size J.index)) : Ring J (across (mp J).1.val 1 t) ↔ Ring J t := by
  have key : ∀ t, Ring J t → Ring J (across (mp J).1.val 1 t) := by
    rintro t ⟨⟨i, b⟩, ht⟩
    have h1 := h.2.1 (.inl t)
    rw [ht] at h1
    cases b
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  exact ⟨fun h1 => by have := key _ h1; rwa [P70.across_involutive] at this, key t⟩

theorem cyclic_ind {k : ℕ} {Q : Fin k → Prop} {i₀ : Fin k} (hi : i₀.val = 0) (h0 : Q i₀)
    (hs : ∀ i, Q i → Q (cyclicNext i)) (i : Fin k) : Q i := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact (Fin.ext hi : i₀ = ⟨0, hm⟩) ▸ h0
  | succ m ih =>
    have h1 := hs _ (ih (by omega))
    have : cyclicNext (⟨m, by omega⟩ : Fin k) = ⟨m+1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
    rwa [this] at h1

/-- Induction over the flags of the ring from the anchor. -/
theorem ring_ind (h : J.Exact) {Q : Flag (ST4.size J.index) → Prop} (h0 : Q J.anchor)
    (h1 : ∀ t, Ring J t → Q t → Q (across (mp J).1.val 1 t)) (h2 : ∀ t, Ring J t → Q t → Q (seam (mp J) t))
    {t : Flag (ST4.size J.index)} (ht : Ring J t) : Q t := by
  obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
  have key : ∀ i, ∀ t, J.darts (.inl t) = .inr (i, true) → Q t := by
    refine cyclic_ind hi (fun t ht => ?_) fun i ih t ht => ?_
    · obtain rfl := Sum.inl.inj (J.darts.injective (ht.trans ha.symm)); exact h0
    · obtain ⟨u, hu⟩ := ring_flag h (i, true)
      have h3 : J.darts (.inl (across (mp J).1.val 1 u)) = .inr (cyclicNext i, false) := by
        have := h.2.1 (.inl u); rw [hu] at this; exact this
      have h4 := ring_seam' h h3
      obtain rfl := Sum.inl.inj (J.darts.injective (ht.trans h4.symm))
      exact h2 _ ⟨_, h3⟩ (h1 _ ⟨_, hu⟩ (ih u hu))
  obtain ⟨⟨i, _ | _⟩, ht⟩ := ht
  · have h4 := ring_seam' h ht
    have := h2 _ ⟨_, h4⟩ (key i _ h4)
    rwa [P70.seam_involutive] at this
  · exact key i t ht

/-- Ring flags lie at occupied edges; the first one has bit `false`. -/
theorem ring_occ (h : J.Exact) {t : Flag (ST4.size J.index)} (ht : Ring J t) : Occ (mp J) t := by
  obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
  have h3 : ∀ {t}, Ring J t → (Occ (mp J) t ∧ (P70.firstFlag (mp J) t → t.2 = false)) := by
    intro t ht
    have key : (t.2 = false ↔ P70.firstFlag (mp J) t) := by
      refine ring_ind h (Q := fun t => (t.2 = false ↔ P70.firstFlag (mp J) t)) ?_ ?_ ?_ ht
      · exact iff_of_true h.1 (ring_seam h ha).1
      · rintro t ⟨⟨i, b⟩, ht⟩ hq
        have h5 := h.2.1 (.inl t)
        rw [ht] at h5
        rw [P70.across_bit]
        have hfirst : ∀ {u : Flag (ST4.size J.index)} {i b}, J.darts (.inl u) = .inr (i, b) →
            (P70.firstFlag (mp J) u ↔ b = true) := by
          intro u i b hu
          cases b
          · have h6 := (ring_seam h (ring_seam' h hu)).1
            rw [P70.firstFlag_seam] at h6
            simpa using h6
          · simpa using (ring_seam h hu).1
        rw [hfirst ht] at hq
        cases b
        · rw [hfirst (show J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicPrev i, true) from h5)]
          cases h7 : t.2 <;> simp_all
        · rw [hfirst (show J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicNext i, false) from h5)]
          cases h7 : t.2 <;> simp_all
      · intro t _ hq
        rw [P70.seam_bit, P70.firstFlag_seam, ← hq]
        cases t.2 <;> simp
    have h5 := first_iff (mp J) t
    refine ⟨?_, key.2⟩
    change t.1.1 ∈ (mp J).2
    by_cases h6 : t.2 = false
    · exact (h5.1 (key.1 h6)).1 h6
    · by_contra h7
      exact h6 (key.2 (h5.2 (iff_of_false h6 h7)))
  exact (h3 ht).1

/-- The interface of the anchor consists of the ring flags. -/
theorem ring_comp (h : J.Exact) (t : Flag (ST4.size J.index)) : comp (mp J) t = capLoop J ↔ Ring J t := by
  obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
  constructor
  · intro ht
    have h3 := P70.reachable_invariant (interfaceGraph (mp J).1.val (mp J).2) (fun a => Ring J a)
      (fun a b hab => ?_) (SimpleGraph.ConnectedComponent.exact ht)
    · rw [h3]; exact ⟨_, ha⟩
    · rcases hab.2 with (hh | hh) | (hh | hh)
      · rw [← hh]; exact propext (ring_one_iff h a).symm
      · rw [← hh]; exact propext (ring_seam_iff h a).symm
      · rw [← hh]; exact propext (ring_one_iff h b)
      · rw [← hh]; exact propext (ring_seam_iff h b)
  · refine ring_ind h (Q := fun t => comp (mp J) t = capLoop J) rfl (fun t _ h1 => ?_) fun t _ h1 => ?_
    · exact (comp_one _ t).trans h1
    · exact (P70.seam_component _ t).trans h1

theorem spot_two (h : J.Exact) {t : Flag (ST4.size J.index)} (ht : Ring J t) : spot J t (triangleCorner 2) = redPoint J := by
  have hS : ∀ t, Occ (mp J) t → spot J (seam (mp J) t) (triangleCorner 2) = spot J t (triangleCorner 2) := by
    intro t ho
    unfold seam
    rw [ite_eq_left ho]; exact corner_eq (mp J) t (by decide)
  refine ring_ind h (Q := fun t => spot J t (triangleCorner 2) = redPoint J) rfl (fun t _ h1 => ?_) (fun t h0 h1 => ?_) ht
  · exact (corner_eq (mp J) t (by decide)).trans h1
  · exact (hS t (ring_occ h h0)).trans h1

/-- One step of the gluing between ring flags and others: only across the base. -/
theorem ring_step (h : J.Exact) {u : Flag (ST4.size J.index)} {i : Fin 3}
    (h1 : ¬ (Ring J (across (mp J).1.val i u) ↔ Ring J u)) : i = 2 ∧ Occ (mp J) u ∧ across (mp J).1.val i u = P70.otherSeam (mp J) u := by
  rcases side_cases (mp J) u i with rfl | ⟨he, -⟩ | ⟨he, ho, hi⟩
  · exact (h1 (ring_one_iff h u)).elim
  · rw [he] at h1; exact (h1 (ring_seam_iff h u)).elim
  · have h2 : Occ (mp J) u := by
      by_cases h3 : Ring J u
      · exact ring_occ h h3
      · exact ho.1 (ring_occ h (by by_contra h4; exact h1 (iff_of_false h4 h3)))
    rcases hi with ⟨-, rfl⟩ | ⟨h3, -⟩
    · exact ⟨rfl, h2, he⟩
    · exact (h3 h2).elim

/-- **The closed side**, flag by flag. -/
theorem mem_capSide (h : J.Exact) (t : Flag (ST4.size J.index)) (p : Triangle) :
    spot J t p ∈ capSide J ↔ (Ring J t → p.val.2 ≤ 1/3) := by
  obtain ⟨S, hS, hS'⟩ := region_exists (mp J) (fun x => Ring J x.1 ∧ 1/3 < x.2.val.2) (fun u p i hp h1 => by
      refine ⟨?_, h1.2⟩
      by_contra h2
      obtain ⟨rfl, -⟩ := ring_step h (u := u) (i := i) fun h3 => h2 (h3.2 h1.1)
      rw [bary_two] at hp; simp only [hp] at h1; norm_num at h1)
    (fun u => by
      have e : {p : Triangle | Ring J u ∧ 1/3 < p.val.2} = {_p | Ring J u} ∩ {p | 1/3 < p.val.2} := rfl
      change IsOpen {p : Triangle | Ring J u ∧ 1/3 < p.val.2}
      rw [e]; exact isOpen_const.inter (isOpen_lt continuous_const (by fun_prop)))
  obtain ⟨R, hR, hR'⟩ := region_exists (mp J) (fun x => Ring J x.1 → x.2.val.2 < 1/3) (fun u p i hp h1 h2 => by
      by_cases h3 : Ring J u
      · exact h1 h3
      · obtain ⟨rfl, -⟩ := ring_step h (u := u) (i := i) fun h4 => h3 (h4.1 h2)
        rw [bary_two] at hp; change p.val.2 < 1/3; rw [hp]; norm_num)
    (fun u => by
      by_cases h1 : Ring J u
      · simp only [h1, true_imp_iff]; exact isOpen_lt (by fun_prop) continuous_const
      · simp only [h1, false_imp_iff, ofPred_true]; exact isOpen_univ)
  let X := interfaceTrace (mp J).1.val (mp J).2 (capLoop J)
  have hX : ∀ u q, spot J u q ∈ X ↔ Ring J u ∧ q.val.2 = 1/3 := by
    intro u q
    constructor
    · rintro ⟨v, hv, s, e⟩
      have h1 := glue_lift (mp J) (Q := fun q => comp (mp J) q.1 = capLoop J ∧ P191.OnSegment (mp J) q.1 q.2)
        (fun u p i hp hq => P191.segment_step (mp J) _ u p i hp hq) (Quotient.exact e)
      obtain ⟨h2, h3⟩ := h1.mpr ⟨hv, P191.onSegment_point (mp J) v s⟩
      have h4 := (ring_comp h u).1 h2
      refine ⟨h4, ?_⟩
      unfold P191.OnSegment at h3
      rwa [ite_eq_left (ring_occ h h4)] at h3
    · rintro ⟨h1, h2⟩
      have h3 := ring_occ h h1
      obtain ⟨s, hs⟩ := on_segment (mp J) u q (by unfold BlueP; rw [ite_eq_left h3, h2]; exact lt_irrefl _)
        (by unfold RedP; rw [ite_eq_left h3, h2]; exact lt_irrefl _)
      exact ⟨u, (ring_comp h u).2 h1, s, congrArg (flagInclusion (mp J).1.val u) hs⟩
  have hred : redPoint J ∈ S := by
    obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
    exact (hS' _ _).2 ⟨⟨_, ha⟩, by norm_num [triangleCorner]⟩
  have hSX : S ⊆ Xᶜ := by
    intro x hx
    induction x using Quotient.inductionOn with | _ x =>
    intro h1
    have h2 := (hX x.1 x.2).1 h1
    have h3 := (hS' x.1 x.2).1 hx
    simp only at h3; linarith [h3.2, h2.2]
  have hcov : Xᶜ ⊆ S ∪ R := by
    intro x hx
    induction x using Quotient.inductionOn with | _ x =>
    by_cases h1 : Ring J x.1
    · rcases lt_trichotomy x.2.val.2 (1/3) with h2 | h2 | h2
      · exact .inr ((hR' x.1 x.2).2 fun _ => h2)
      · exact (hx ((hX x.1 x.2).2 ⟨h1, h2⟩)).elim
      · exact .inl ((hS' x.1 x.2).2 ⟨h1, h2⟩)
    · exact .inr ((hR' x.1 x.2).2 fun h2 => (h1 h2).elim)
  have hdis : Disjoint S R := by
    rw [Set.disjoint_left]
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    intro h1 h2
    have h3 := (hS' x.1 x.2).1 h1
    have h4 := (hR' x.1 x.2).1 h2 h3.1
    simp only at h3 h4; linarith [h3.2]
  have hcomp : connectedComponentIn Xᶜ (redPoint J) = S := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hS hR hdis
        ((connectedComponentIn_subset _ _).trans hcov) ⟨_, mem_connectedComponentIn (hSX hred), hred⟩
    · intro x hx
      induction x using Quotient.inductionOn with | _ x =>
      obtain ⟨h1, h2⟩ := (hS' x.1 x.2).1 hx
      have h3 : JoinedIn S (pt (mp J) x.1 (triangleCorner 2)) (pt (mp J) x.1 x.2) := by
        refine pt_joined (mp J) fun r hr => (hS' _ _).2 ⟨h1, ?_⟩
        obtain ⟨a, b, ha, hb, hab, e⟩ := hr
        have e' : r.val.2 = a * 1 + b * x.2.val.2 := by rw [← e]; simp [triangleCorner]
        simp only at h2 ⊢
        rw [e']
        rcases eq_or_lt_of_le ha with h4 | h4
        · have : b = 1 := by linarith
          rw [← h4, this]; linarith
        · nlinarith
      have h4 : redPoint J = pt (mp J) x.1 (triangleCorner 2) := (spot_two h h1).symm
      rw [← h4] at h3
      exact joined_component h3 hSX
  change spot J t p ∈ (connectedComponentIn Xᶜ (redPoint J))ᶜ ↔ _
  rw [hcomp, mem_compl_iff, show (spot J t p ∈ S) ↔ _ from hS' t p]
  simp only [not_and, not_lt]

end CriticalFK.P490
