import CriticalFK.P1612Joins
import CriticalFK.P1158Volume

/-! P1612: the replacement goes up along the steps of all routes, from a caller to the first disk of its side. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490

section
variable {D F C C' R G : Filling} {ι : DiskDart D.2 → DiskDart C.2} {ι' : DiskDart F.2 → DiskDart C'.2}
  {ρ : DiskDart C.2 → DiskDart C'.2 → Prop}

theorem up_bridge_left (h : DT D F C C' ι ι' ρ) {e} (J : BJoin C.2 R.2 G e) (hT : C.1 + R.1 + 2 = G.1) :
    ∃ G' ι'' ρ'', DT D F G G' (fun b => e (.inl (.inl (ι b)))) ι'' ρ'' := by
  obtain ⟨G', h1, e', J'⟩ := P480.brJ_exists C' R
  have hT' : C'.1 + R.1 + 2 = G'.1 := h1.symm
  refine ⟨G', _, _, h.join J J' (by rw [← hT, ← hT', h.per]) (tw_bridge_left h R) (.inr rfl)
    (bridge_sub_left J hT) (bridge_sub_left J' hT') (fun v hv => bridge_turn_left J' hv) (u := P480.fWeight R) ?_ ?_⟩
  · rw [P480.BrJ.weight ⟨e, J⟩, mul_comm]
  · rw [P480.BrJ.weight ⟨e', J'⟩, mul_comm]

theorem up_bridge_right (h : DT D F C C' ι ι' ρ) {e} (J : BJoin R.2 C.2 G e) (hT : R.1 + C.1 + 2 = G.1) :
    ∃ G' ι'' ρ'', DT D F G G' (fun b => e (.inl (.inr (ι b)))) ι'' ρ'' := by
  obtain ⟨G', h1, e', J'⟩ := P480.brJ_exists R C'
  have hT' : R.1 + C'.1 + 2 = G'.1 := h1.symm
  refine ⟨G', _, _, h.join J J' (by rw [← hT, ← hT', h.per]) (tw_bridge_right h R) (.inr rfl)
    (bridge_sub_right J hT) (bridge_sub_right J' hT') (fun v hv => bridge_turn_right J' hv) (u := P480.fWeight R) ?_ ?_⟩
  · rw [P480.BrJ.weight ⟨e, J⟩]
  · rw [P480.BrJ.weight ⟨e', J'⟩]

variable {s : F14.Side} {runs : List ℕ}

theorem up_face_inner (h : DT D F C C' ι ι' ρ) (hk : 0 < runs.length) (hs : C.1 = runs.sum)
    (hle : runs.length ≤ R.1) {e} (J : FJoin C.2 R.2 (runWord s runs) G e) (hT : R.1 + 2 = G.1 + runs.length) :
    ∃ G' ι'' ρ'', DT D F G G' (fun b => e (.inl (.inl (.inl (ι b))))) ι'' ρ'' := by
  have hs' : C'.1 = runs.sum := h.per.trans hs
  obtain ⟨w, hw⟩ := P480.reads_runs s runs hk _ hs
  obtain ⟨w', hw'⟩ := P480.reads_runs s runs hk _ hs'
  obtain ⟨G', h1, e', J'⟩ := P480.fcJ_exists C' R hk (by omega) w' hw'
  have hT' : R.1 + 2 = G'.1 + runs.length := by omega
  have H := run_RW C.2 R.2 s hk hs hle
  have H' := run_RW C'.2 R.2 s hk hs' hle
  refine ⟨G', _, _, h.join J J' (by omega) (tw_face_inner h R _) (.inl (.inr rfl))
    (face_sub_inner H J (by rw [run_true]; exact hT)) (face_sub_inner H' J' (by rw [run_true]; exact hT'))
    (fun v hv => P656.face_turn_inner H' J' hv)
    (u := 2 * ENNReal.ofReal X ^ (runs.length + C.1) * P480.fWeight R) ?_ ?_⟩
  · rw [P480.FcJ.weight ⟨e, J⟩ hk (by omega) hw]; ring
  · rw [P480.FcJ.weight ⟨e', J'⟩ hk (by omega) hw', h.per]; ring

theorem up_face_outer (h : DT D F C C' ι ι' ρ) (hk : 0 < runs.length) (hs : R.1 = runs.sum)
    (hle : runs.length ≤ C.1) {e} (J : FJoin R.2 C.2 (runWord s runs) G e) (hT : C.1 + 2 = G.1 + runs.length) :
    ∃ G' ι'' ρ'', DT D F G G' (fun b => e (.inl (.inl (.inr (ι b))))) ι'' ρ'' := by
  have hp := h.per
  obtain ⟨w, hw⟩ := P480.reads_runs s runs hk _ hs
  obtain ⟨G', h1, e', J'⟩ := P480.fcJ_exists R C' hk (by omega) w hw
  have hT' : C'.1 + 2 = G'.1 + runs.length := by omega
  have H := run_RW R.2 C.2 s hk hs hle
  have H' := run_RW R.2 C'.2 s hk hs (by omega)
  refine ⟨G', _, _, h.join J J' (by omega) (tw_face_outer h R _) (.inl (.inr rfl))
    (face_sub_outer H J (by rw [run_true]; exact hT)) (face_sub_outer H' J' (by rw [run_true]; exact hT'))
    (fun v hv => face_turn_outer H' J' hv)
    (u := 2 * ENNReal.ofReal X ^ (runs.length + R.1) * P480.fWeight R) ?_ ?_⟩
  · rw [P480.FcJ.weight ⟨e, J⟩ hk (by omega) hw]; ring
  · rw [P480.FcJ.weight ⟨e', J'⟩ hk (by omega) hw]; ring

theorem up_reroot {H : Filling} {G'} {j : DiskDart D.2 → DiskDart G.2} {j' ρ'} (h : DT D F G G' j j' ρ') {i r}
    (hr : S48.IsReroot G H i r) : ∃ H' ι'' ρ'', DT D F H H' (fun b => r (j b)) ι'' ρ'' := by
  obtain ⟨H', r', hr'⟩ := P480.rer_source i G'
  exact ⟨H', _, _, h.reroot hr hr'⟩
end

/-- Whatever is replaced in the disk E can be replaced in the disk A. -/
def Up {n : ℕ+} {M : ST1.Decorated n} (A E : EmbeddedDisk M) : Prop :=
  ∀ (D F C' : Filling) (ι : DiskDart D.2 → DiskDart E.filling.2) (ι' : DiskDart F.2 → DiskDart C'.2) ρ,
    DT D F E.filling C' ι ι' ρ → ∃ G' j j' ρ', DT D F A.filling G' j j' ρ' ∧ ∀ b, A.dart (j b) = E.dart (ι b)

theorem Up.refl {n : ℕ+} {M : ST1.Decorated n} (A : EmbeddedDisk M) : Up A A :=
  fun _ _ C' ι ι' ρ h => ⟨C', ι, ι', ρ, h, fun _ => rfl⟩

theorem Up.trans {n : ℕ+} {M : ST1.Decorated n} {A B E : EmbeddedDisk M} (h : Up A B) (h' : Up B E) : Up A E := by
  intro D F C' ι ι' ρ h1
  obtain ⟨G', j, j', ρ', h2, h3⟩ := h' D F C' ι ι' ρ h1
  obtain ⟨H', m, m', σ, h4, h5⟩ := h D F G' j j' ρ' h2
  exact ⟨H', m, m', σ, h4, fun b => (h5 b).trans (h3 b)⟩

variable {k : ℕ} {x : FiniteSample k}

theorem event_up {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Up z.disk a.child ∧ Up z.disk a.after.disk := by
  obtain ⟨E, r, hr⟩ := P656.valid_rooted ha.1
  obtain ⟨i, hi⟩ := hr.1
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (P656.valid_perimeter hz)
  have hq := P656.valid_perimeter hZ
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl, rfl, hj, hm, _⟩ := hm
      have hh := P480.step_perimeter hl
      have hper : C.filling.1 + Z.disk.filling.1 + 2 = E.1 := by
        dsimp only at hj hh hq
        rw [← hj, hq, hp]
        omega
      cases s with
      | left =>
        obtain ⟨e, he, hC, hR, _⟩ := hm
        have hJ := hr.join hz.1 he
        constructor
        · intro D F C' ι ι' ρ h
          obtain ⟨G', _, _, h1⟩ := up_bridge_left h hJ hper
          obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
          exact ⟨H', _, _, _, h2, fun b => by simp [hC]⟩
        · intro D F C' ι ι' ρ h
          obtain ⟨G', _, _, h1⟩ := up_bridge_right h hJ hper
          obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
          exact ⟨H', _, _, _, h2, fun b => by simp [hR]⟩
      | right =>
        obtain ⟨e, he, hR, hC, _⟩ := hm
        have hJ := hr.join hz.1 he
        have hper' : Z.disk.filling.1 + C.filling.1 + 2 = E.1 := by omega
        constructor
        · intro D F C' ι ι' ρ h
          obtain ⟨G', _, _, h1⟩ := up_bridge_right h hJ hper'
          obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
          exact ⟨H', _, _, _, h2, fun b => by simp [hC]⟩
        · intro D F C' ι ι' ρ h
          obtain ⟨G', _, _, h1⟩ := up_bridge_left h hJ hper'
          obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
          exact ⟨H', _, _, _, h2, fun b => by simp [hR]⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl, rfl, hm, _⟩ := hm
      obtain ⟨hk, hsum, hper, e, he, hC, hR, _⟩ := hm
      have hJ := hr.join hz.1 he
      have hper' : Z.disk.filling.1 + 2 = E.1 + runs.length := by rw [hr.per]; exact hper
      have hle : runs.length ≤ Z.disk.filling.1 := by
        dsimp [SlotFrame.lengths, SideLengths.perimeter] at hp
        omega
      constructor
      · intro D F C' ι ι' ρ h
        obtain ⟨G', _, _, h1⟩ := up_face_inner h hk hsum.symm hle hJ hper'
        obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
        exact ⟨H', _, _, _, h2, fun b => by simp [hC]⟩
      · intro D F C' ι ι' ρ h
        obtain ⟨G', _, _, h1⟩ := up_face_outer h hk hsum.symm hle hJ hper'
        obtain ⟨H', _, _, h2⟩ := up_reroot h1 hi
        exact ⟨H', _, _, _, h2, fun b => by simp [hR]⟩

theorem trace_up (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) {a}
    (ha : a ∈ peelTrace x fuel z) : Up z.disk a.child ∧ Up z.disk a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      simp only [peelTrace, hn, List.mem_cons] at ha
      have hb := event_up (P656.nextPeel_some hn)
      rcases ha with rfl | ha
      · exact hb
      · exact ⟨hb.2.trans (ih _ ha).1, hb.2.trans (ih _ ha).2⟩

theorem caller_trace_up (c : FanCaller (ST1.representative x.1.1)) {a}
    (ha : a ∈ callerTrace x c) : Up c.disk a.child ∧ Up c.disk a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_up _ _ ha

theorem child_up {c : FanCaller (ST1.representative x.1.1)} {e} (he : e ∈ callerChildren x c) :
    Up c.disk e.disk := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at he
  rcases he with ⟨a, ha, rfl⟩ | he
  · rw [P505.detachedCaller_disk]; exact (caller_trace_up c ha).1
  · unfold terminalCaller at he
    cases ht : c.target x with
    | none => simp [ht] at he
    | some t =>
      simp only [ht, bind, Option.bind] at he
      cases hl : (callerTrace x c).getLast? with
      | none =>
        simp only [hl, Option.map_none, Option.getD_none] at he
        split_ifs at he; cases he; exact Up.refl _
      | some a =>
        simp only [hl, Option.map_some, Option.getD_some] at he
        split_ifs at he; cases he
        exact (caller_trace_up c (List.mem_of_getLast? hl)).2

theorem descend_up (a : List ℕ) {c d : FanCaller (ST1.representative x.1.1)}
    (h : descendCaller x c a = some d) : Up c.disk d.disk := by
  induction a generalizing c with
  | nil => cases h; exact Up.refl _
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact (child_up (List.mem_of_getElem? he)).trans (ih h)

/-- Every caller lies below one of the two sides of the ring. -/
theorem caller_up {y : PalmSample} {l : S12.Address} {d} (h : finiteCaller y l = some d) {f : Bool → P1158.ED y}
    (hf : embeddedCut (markedLoop y) = some (f false,f true)) : ∃ s, Up (f s) d.disk := by
  unfold finiteCaller at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨pair, hp, h⟩ := h
  obtain rfl := Option.some.inj (hf.symm.trans hp)
  rcases l with _ | ⟨_ | i, l⟩
  · cases h; exact ⟨false, Up.refl _⟩
  · exact ⟨true, descend_up (x := y.2.1) l h⟩
  · exact ⟨false, descend_up (x := y.2.1) (i :: l) h⟩

end CriticalFK.P1612
