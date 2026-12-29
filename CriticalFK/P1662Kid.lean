import CriticalFK.P1662Start

/-! P1662: a hit below a child is a hit of the start caller of its cap. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959

theorem match_kept' {n kk : ℕ} {x : FiniteSample n} {rim : List ℕ} (hkk : rim.length = kk) (hnd : rim.Nodup) (hD : 0 < kk)
    {ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r) (hx : DenseSeeds x.2) {E : EmbeddedDisk (ST1.representative x.1.1)}
    {e : FanCaller (ST1.representative x.1.1)} (A : SideData E) (heE : e.disk = E)
    (hv : CallerValid e) (hat : ∀ j, e.targetAt x j = rim[named kk ρ r j]?)
    (hrim : ∀ t ∈ e.eligible, t ∈ e.originalRim) (hf : e.fresh = false)
    (hne : e.eligible ≠ []) (hned : e.eligible.Nodup)
    (hmem : ∀ t, t ∈ e.eligible ↔ t ∈ rim ∧ rim.idxOf t ∈ Z ∧ t ∈ E.boundary)
    {L : List ℕ} (hL : L = E.boundary.map (lab rim)) {v : Seeds} (hdv : DenseSeeds v)
    (hc : Copies A (put A.cap.interior.key (listOf kk ρ Z r L) v)) :
    SeedMatch x (seeded A.cap (put A.cap.interior.key (listOf kk ρ Z r L) v)) e
      (start A.cap 0 e.sourceIndex (zone L Z)) A.names := by
  subst hkk
  exact match_kept hnd hD hr hx A heE hv hat hrim hf hne hned hmem hL hdv hc

/-- Tapes of a filling for which a birth hits. -/
def VF (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) (F : Filling) : Set Seeds :=
  {v | DenseSeeds v → ∃ J, joinedDisk F.2 = some J ∧ Hit M A (seeded J v) (freshCaller (seeded J v) J.interior true) a}

/-- Tapes of a filling for which a start caller hits. -/
def VS (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) (ρ s : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (F : Filling) : Set Seeds :=
  {v | DenseSeeds v → ∃ J, joinedDisk F.2 = some J ∧ Hit M A (seeded J (put J.interior.key r v)) (start J ρ s Z) a}

variable {D : Filling} {J : JoinedDisk D.1 D.2} {ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} {u : Seeds}
  {l : List (PeelEvent (ST1.representative J.sample.1))} {z : PeelState (ST1.representative J.sample.1)}
  {M : ℕ} {A : Set (SideLengths × List Step)} {a : List ℕ}

theorem state0_valid (J : JoinedDisk D.1 D.2) (hs : s < D.1) (hg : g < D.1) (h : s ≠ g) : (state0 J s g).Valid := by
  have h1 : s < J.interior.boundary.length := by rwa [bd_length]
  have h2 : g < J.interior.boundary.length := by rwa [bd_length]
  exact ⟨cap_injective J,frameAt_valid _ (bd_nodup J) h1 h2 h,_,frameAt_reverse _ h1 h2 h⟩

theorem state0_old (J : JoinedDisk D.1 D.2) : P799.OldBoundary J.interior.boundary (state0 J s g).disk :=
  P799.oldBoundary_of_subset (D := J.interior) (cap_injective J) (fun _ h => h)

theorem lost_avoids {E : EmbeddedDisk (ST1.representative J.sample.1)} (B : SideData E) (hD : 0 < D.1)
    (h : P843.Lost J.interior E) (b : List ℕ) : B.births b ≠ some J.interior.key :=
  P804.birth_avoids (R := J.interior) B hD h b

/-- A hit below a child which keeps the list. -/
theorem kept_hit (hD : 0 < D.1) (hr : DenseList r) (hu : DenseSeeds u) {E : EmbeddedDisk (ST1.representative J.sample.1)}
    (B : SideData E) {el L : List ℕ} {src : ℕ} (hsrc : src < E.filling.1 ∨ E.filling.1 = 0) (hne : el ≠ []) (hned : el.Nodup)
    (hmem : ∀ t, t ∈ el ↔ t ∈ J.interior.boundary ∧ J.interior.boundary.idxOf t ∈ Z ∧ t ∈ E.boundary)
    (hL : L = E.boundary.map (lab J.interior.boundary)) (hav : ∀ b, b ≠ B.cap.interior.key → B.births b ≠ some J.interior.key)
    (τ : Tapes) (hdv : DenseSeeds (tapeOf B (u,τ)))
    (hh : Hit M A (seeded J (put J.interior.key r u))
      ⟨E,J.interior.key,J.interior.boundary.rotate ρ,el,src,false,false⟩ a) :
    Hit M A (seeded B.cap (put B.cap.interior.key (listOf D.1 ρ Z r L) (tapeOf B (u,τ)))) (start B.cap 0 src (zone L Z)) a := by
  let e : FanCaller (ST1.representative J.sample.1) := ⟨E,J.interior.key,J.interior.boundary.rotate ρ,el,src,false,false⟩
  have hat : ∀ j, e.targetAt (seeded J (put J.interior.key r u)) j = J.interior.boundary[named D.1 ρ r j]? :=
    fun j => start_at hD r u (c := e) rfl rfl j
  have hv : CallerValid (x := seeded J (put J.interior.key r u)) e := ⟨B.injective,fun t ht => ((hmem t).1 ht).2.2,hsrc⟩
  have hrim : ∀ t ∈ e.eligible, t ∈ e.originalRim := fun t ht => List.mem_rotate.2 ((hmem t).1 ht).1
  have hc : Copies (x := seeded J (put J.interior.key r u)) B
      (put B.cap.interior.key (listOf D.1 ρ Z r L) (tapeOf B (u,τ))) := copies_tape B hav τ _
  have hx : DenseSeeds (seeded J (put J.interior.key r u)).2 := put_dense hr hu
  have hm := match_kept' (x := seeded J (put J.interior.key r u)) (e := e) (bd_length J) (bd_nodup J) hD hr hx B rfl
    hv hat hrim rfl hne hned hmem hL hdv hc
  exact hit_transfer hm hh

theorem cover_detached (R : Run J ρ s g Z r u l z) (hs : s < D.1) (hr : DenseList r) (hu : DenseSeeds u) {i : ℕ}
    {ev : PeelEvent (ST1.representative J.sample.1)} (hi : l[i]? = some ev)
    {d : FanCaller (ST1.representative J.sample.1)}
    (hd : (kids (seeded J (put J.interior.key r u)) (start J ρ s Z))[i]? = some d)
    (hh : Hit M A (seeded J (put J.interior.key r u)) d a) (B : SideData ev.child)
    (hB : joinedDisk ev.child.filling.2 = some B.cap) (τ : Tapes) :
    tapeOf B (u,τ) ∈ VF M A a ev.child.filling ∪ VS M A a 0 0
      (zone (symChild (frame0 D.1 s g) (l.map (·.step)) i) Z)
      (listOf D.1 ρ Z r (symChild (frame0 D.1 s g) (l.map (·.step)) i)) ev.child.filling := by
  have hD : 0 < D.1 := by omega
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hev : ev ∈ callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z) := R.trace ▸ List.mem_of_getElem? hi
  have hd' : d = detachedCaller (seeded J (put J.interior.key r u)) (start J ρ s Z) ev := by
    unfold kids at hd
    rw [R.trace,List.getElem?_append_left (by simpa),List.getElem?_map,hi] at hd
    exact (Option.some.inj hd).symm
  subst hd'
  have hp : 0 < ev.child.filling.1 := by
    have h := hit_perimeter (detached_valid hev) hh
    rwa [P843.detached_disk] at h
  have hav := lost_avoids B hD (P843.caller_trace_lost (D := J.interior) (.inl rfl) hev).1
  have hbirth (pos : Bool) (h : Hit M A (seeded J (put J.interior.key r u))
      (freshCaller (seeded J (put J.interior.key r u)) ev.child pos) a) : tapeOf B (u,τ) ∈ VF M A a ev.child.filling := by
    intro hdv
    obtain ⟨h1,h2⟩ := copies_birth (r := r) (u := u) B hav τ
    exact ⟨B.cap,hB,hit_transfer (match_fresh h1 hp (put_dense hr hu) hdv (h2 hp) pos true) h⟩
  cases hst : ev.step with
  | face sd runs =>
    simp only [detachedCaller,hst] at hh
    exact .inl (hbirth _ hh)
  | bridge sd j =>
    by_cases hne : (start J ρ s Z).eligible.filter (· ∈ ev.child.boundary) = []
    · simp only [detachedCaller,hst,hne,ite_true] at hh
      exact .inl (hbirth _ hh)
    · simp only [detachedCaller,hst,hne,ite_false] at hh
      have hL := child_sym R.chain (state0_old J) hi hst
      rw [lab_rim J s g hD] at hL
      exact .inr fun hdv => ⟨B.cap,hB,kept_hit hD hr hu B (.inl hp) hne (((bd_nodup J).filter _).filter _)
        (fun t => by simp only [List.mem_filter,mem_start,decide_eq_true_eq,and_assoc]) hL.symm (fun b _ => hav b) τ hdv hh⟩

theorem last_disk (R : Run J ρ s g Z r u l z) :
    (((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).getLast?).map (·.after.disk)).getD J.interior = z.disk ∧
    (((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).getLast?).map (·.after.frame.active)).getD
      ((state0 J s g).frame.active) = z.frame.active ∧
    (z.disk = J.interior ∨ P843.Lost J.interior z.disk) := by
  have h := chain_last R.chain
  have ht := R.trace
  cases hl : l.getLast? with
  | none =>
    rw [hl] at h
    rw [ht,hl]
    have h : z = state0 J s g := h
    rw [h]
    exact ⟨rfl,rfl,.inl rfl⟩
  | some e =>
    rw [hl] at h
    rw [ht,hl]
    have h : z = e.after := h
    rw [h]
    refine ⟨rfl,rfl,.inr ?_⟩
    exact (P843.caller_trace_lost (x := seeded J (put J.interior.key r u)) (D := J.interior) (c := start J ρ s Z)
      (.inl rfl) (ht ▸ last_event hl)).2

theorem cover_last (R : Run J ρ s g Z r u l z) (hs : s < D.1) (hg : g < D.1)
    (hr : DenseList r) (hu : DenseSeeds u) {t : ℕ}
    (ht : J.interior.boundary[g]? = some t) (htar : (start J ρ s Z).target (seeded J (put J.interior.key r u)) = some t)
    {d : FanCaller (ST1.representative J.sample.1)}
    (hd : (kids (seeded J (put J.interior.key r u)) (start J ρ s Z))[l.length]? = some d)
    (hh : Hit M A (seeded J (put J.interior.key r u)) d a) (B : SideData z.disk)
    (hB : joinedDisk z.disk.filling.2 = some B.cap) (hzv : z.Valid) (τ : Tapes) :
    tapeOf B (u,τ) ∈ VS M A a 0 (z.disk.boundary.idxOf z.frame.active)
      (zone (lastLabels D.1 s g (l.map (·.step)) (z.disk.boundary.idxOf z.frame.active)) (Z \ {g}))
      (listOf D.1 ρ (Z \ {g}) r (lastLabels D.1 s g (l.map (·.step)) (z.disk.boundary.idxOf z.frame.active)))
      z.disk.filling := by
  have hD : 0 < D.1 := by omega
  obtain ⟨h1,h2,h3⟩ := last_disk R
  have hterm : terminalCaller (seeded J (put J.interior.key r u)) (start J ρ s Z) = some d := by
    unfold kids at hd
    rw [R.trace,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self] at hd
    cases h : terminalCaller (seeded J (put J.interior.key r u)) (start J ρ s Z) with
    | none => rw [h] at hd; simp at hd
    | some e => rw [h] at hd; simpa using hd
  have hs' : s < J.interior.boundary.length := by rwa [bd_length]
  have e1 : (((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).getLast?).map (·.after.disk)).getD (start J ρ s Z).disk = z.disk := h1
  have e2 : (((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).getLast?).map (·.after.frame.active)).getD (start J ρ s Z).active =
      z.frame.active := by
    rw [← h2]; congr 1; exact (frameAt_active _ hs').symm
  unfold terminalCaller at hterm
  rw [htar] at hterm
  simp only [bind,Option.bind,e1,e2] at hterm
  split_ifs at hterm with hne
  obtain rfl := Option.some.inj hterm
  intro hdv
  refine ⟨B.cap,hB,?_⟩
  obtain ⟨h4,h5⟩ := rim_back hzv
  have hL : lastLabels D.1 s g (l.map (·.step)) (z.disk.boundary.idxOf z.frame.active) =
      z.disk.boundary.map (lab J.interior.boundary) := by
    conv_rhs => rw [h5]
    rw [lastLabels,← lab_rim J s g hD,← chain_sym R.chain (state0_old J),frameMap_rim,List.length_map,List.map_rotate]
  have hzk : ∀ b, b ≠ B.cap.interior.key → B.births b ≠ some J.interior.key := by
    intro b hb he
    rcases h3 with h3 | h3
    · have hp : 0 < z.disk.filling.1 := by omega
      have hk := root_key (x := seeded J u) B hp
      exact hb (B.births_injective he (hk.trans (congrArg (fun E : EmbeddedDisk _ => some E.key) h3)))
    · exact lost_avoids B hD h3 b he
  have hidx : J.interior.boundary.idxOf t = g := by
    obtain ⟨h6,h7⟩ := List.getElem?_eq_some_iff.1 ht
    rw [← h7,(bd_nodup J).idxOf_getElem]
  refine kept_hit (Z := Z \ {g}) hD hr hu B (.inl h4) hne (((bd_nodup J).filter _).filter _)
    (fun v => by
      simp only [List.mem_filter,mem_start,decide_eq_true_eq,Set.mem_sdiff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨a1,a2⟩,a3,a4⟩
        refine ⟨a1,⟨a2,fun h => a3 ?_⟩,a4⟩
        have h8 := List.getElem?_idxOf a1
        rw [h,ht] at h8
        exact (Option.some.inj h8).symm
      · rintro ⟨a1,⟨a2,a3⟩,a4⟩
        exact ⟨⟨a1,a2⟩,fun h => a3 (h ▸ hidx),a4⟩) hL hzk τ hdv hh

end CriticalFK.P1662
