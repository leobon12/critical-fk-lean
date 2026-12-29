import CriticalFK.P1825Defs
import CriticalFK.P1291Finite
import CriticalFK.P1558Chain
import CriticalFK.P1589Tree
import CriticalFK.P1825Arc

/-! P1825: two callers of the same disk in one map, both from slot 0, with targets close to each other. As long as the first
route keeps both sides long, the two routes make the same steps and cut off the same disks. -/
noncomputable section
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 S03 S08 P656 P659
open P1558 (Twin same_boundary run_step)
open P1291 (Fork Ready sideOf heightOf)

variable {k : ℕ} {x : FiniteSample k}

/-- Equal disks of one map have the same key, hence the same seeds. -/
theorem same_marked : Marked (P955.sameAcross x) false := by
  refine ⟨fun D E h hb hp => ?_⟩
  have hbl : E.blue = D.blue := by simpa using hb
  have hper : E.filling.1 = D.filling.1 := (congrArg Sigma.fst h.choose).symm
  have hk : E.key = D.key := by
    unfold EmbeddedDisk.key
    rw [hbl, hper, ← same_boundary h, ite_eq_right hp.ne', ite_eq_right hp.ne']
  rw [hk]
  exact ⟨rfl, fun _ => rfl⟩

/-- The second target on one side of the first route: the same steps while this side is long. -/
theorem twin_fork {T : List (PeelEvent (ST1.representative x.1.1))} {g : ℕ} {s : F14.Side} {h : ℕ} (fuel : ℕ) :
    ∀ (z : PeelState (ST1.representative x.1.1)) (f : SlotFrame), Located z.disk → Fork s h z.frame f → f.target = g →
      P1558.Run T z.disk z.frame.active g → ∀ n : ℕ,
      (∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a →
        h < (a.after.frame.sideList s).length) →
      ∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a → ∃ a' ∈ T, Twin a a' := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ i _ a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z f hz H hf hR n hn i hi a ha
    cases hp : nextPeel x z with
    | none => simp [peelTrace, hp] at ha
    | some b =>
      have hb := nextPeel_some hp
      obtain ⟨g', hb', H'⟩ := P1291.fork_event H hb (hn 0 (by omega) b (by simp [peelTrace, hp]))
      obtain ⟨b', h1, h2, h3⟩ := run_step hR hz hb' hf H.active
      simp only [peelTrace, hp] at ha hn
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact ⟨b', h1, h2⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha
        dsimp only at h3
        rw [H'.active] at h3
        exact ih b.after g' (event_located hz hb).2 H' ((P656.applySlot_target hb'.2.2.1).trans hf) h3 (n - 1)
          (fun i hi a ha => hn (i + 1) (by omega) a (by simpa using ha)) i (by omega) a ha

/-- The same target: the same steps. -/
theorem twin_same {T : List (PeelEvent (ST1.representative x.1.1))} {g : ℕ} (fuel : ℕ) :
    ∀ z : PeelState (ST1.representative x.1.1), Located z.disk → z.frame.target = g →
      P1558.Run T z.disk z.frame.active g → ∀ a ∈ peelTrace x fuel z, ∃ a' ∈ T, Twin a a' := by
  induction fuel with
  | zero => intro _ _ _ _ a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z hz hf hR a ha
    cases hp : nextPeel x z with
    | none => simp [peelTrace, hp] at ha
    | some b =>
      have hb := nextPeel_some hp
      obtain ⟨b', h1, h2, h3⟩ := run_step hR hz (f := z.frame) hb hf rfl
      simp only [peelTrace, hp, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨b', h1, h2⟩
      · exact ih b.after (event_located hz hb).2 ((P656.applySlot_target hb.2.2.1).trans hf) h3 a ha

section pair
variable {c q : FanCaller (ST1.representative x.1.1)} {t t' : ℕ}

theorem idx_eq {B : List ℕ} {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) (h : B.idxOf u = B.idxOf v) : u = v := by
  have h1 := List.getElem?_idxOf hu
  have h2 := List.getElem?_idxOf hv
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Same steps, same detached disks. -/
theorem twins (hc : Ready x c t) (hq : Ready x q t') (hD : DiskRel Eq c.disk q.disk) (hb : q.disk.blue = c.disk.blue) {N : ℕ}
    (hh : c.disk.boundary.idxOf t' ≠ c.disk.boundary.idxOf t → ∀ n ≤ N,
      heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t') <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t'))) :
    ∀ n < N, ∀ a, (callerTrace x c)[n]? = some a → ∃ a' ∈ callerTrace x q, Twin a a' := by
  have hB := same_boundary hD
  have hp : 0 < c.disk.boundary.length := List.length_pos_of_mem hc.mem
  have hm : t' ∈ c.disk.boundary := hB ▸ hq.mem
  have act (m : ℕ) : (frameAt c.disk.boundary 0 m).active = c.disk.boundary[0]?.getD 0 := frameAt_active _ hp
  have hR : P1558.Run (callerTrace x q) c.disk (c.disk.boundary[0]?.getD 0) t' := by
    refine ⟨[], 6 * (k + 1) + 1, ⟨q.disk, frameAt q.disk.boundary 0 (q.disk.boundary.idxOf t')⟩, hq.trace, hq.card, hq.initial, hq.located, hD, hb, ?_, ?_⟩
    · change (frameAt q.disk.boundary 0 (q.disk.boundary.idxOf t')).target = t'
      rw [frameAt_target _ (List.idxOf_lt_length_iff.2 hq.mem), List.getElem?_idxOf hq.mem]; rfl
    · change (frameAt q.disk.boundary 0 (q.disk.boundary.idxOf t')).active = _
      rw [← hB, act]
  intro n hn a ha
  by_cases he : c.disk.boundary.idxOf t' = c.disk.boundary.idxOf t
  · obtain rfl := idx_eq hm hc.mem he
    rw [hc.trace] at ha
    refine twin_same (g := t') _ _ hc.located ?_ ?_ a (List.mem_of_getElem? ha)
    · change (frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t')).target = t'
      rw [frameAt_target _ (List.idxOf_lt_length_iff.2 hm), List.getElem?_idxOf hm]; rfl
    · dsimp only; rw [act]; exact hR
  · have hi1 := hc.index_lt
    have hm0 := hq.index_pos
    rw [← boundary_length] at hi1
    rw [← hB] at hm0
    have F := P1291.frame_fork hc.index_pos hi1 hm0 (List.idxOf_lt_length_iff.2 hm) he
    refine twin_fork (g := t') (6 * (k + 1) + 1) ⟨c.disk, frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)⟩ _ hc.located F ?_ ?_ N
      (fun n hn a ha => ?_) n hn a (hc.trace ▸ ha)
    · rw [frameAt_target _ (List.idxOf_lt_length_iff.2 hm), List.getElem?_idxOf hm]; rfl
    · dsimp only; rw [act]; exact hR
    · have := hh he (n + 1) hn
      rw [P1291.sides_succ c (hc.trace ▸ ha), P1291.lengths_side] at this
      exact this

/-- The paths have the same increments. -/
theorem agree_route (hc : Ready x c t) (hq : Ready x q t') (hD : DiskRel Eq c.disk q.disk) {N : ℕ}
    (hN : N ≤ (callerTrace x c).length)
    (hh : c.disk.boundary.idxOf t' ≠ c.disk.boundary.idxOf t → ∀ n ≤ N,
      heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t') <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf t')))
    {P : ℝ} (hP : 1 < P) {s : ℝ≥0} (hs : (s : ℝ) * F05.peelingTime P ≤ N) :
    P1291.Agreeing s (callerPath x c P, callerPath x q P, ENNReal.ofReal ((callerTrace x q).length / F05.peelingTime P)) := by
  have hτ := P163.clock_pos hP
  have hB := same_boundary hD
  have main : N ≤ (callerTrace x q).length ∧ ∀ r : ℝ≥0, ⌊(r : ℝ) * F05.peelingTime P⌋₊ ≤ N →
      callerPath x c P r - callerPath x c P 0 = callerPath x q P r - callerPath x q P 0 := by
    simp only [P661.callerPath_eq]
    by_cases he : c.disk.boundary.idxOf t' = c.disk.boundary.idxOf t
    · obtain ⟨h1, h2⟩ := P1291.runs_equal (P955.sameAcross x) hc hq hD (by rw [← hB]; exact he)
      refine ⟨hN.trans h1.ge, fun q' _ => ?_⟩
      rw [show P661.callerSides x q = P661.callerSides x c from funext h2]
    · obtain ⟨h1, h2⟩ := P1291.runs_agree (P955.sameAcross x) hc hq hD rfl (by rw [← hB]) he hN (hh he)
      exact ⟨h1, fun r hr => (P1291.shift_increment hP h2 hr).symm⟩
  constructor
  · show (s : ℝ≥0∞) ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hτ]
    exact hs.trans (by exact_mod_cast main.1)
  · intro r hr
    refine main.2 r (Nat.floor_le_of_le (le_trans ?_ hs))
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hr.le) hτ.le

/-- A second target close to the first one stays below the end of the side. -/
theorem height_low (hc : Ready x c t) {m : ℕ} (hm : 0 < m) (hm' : m < c.disk.filling.1) {ℓ : ℝ}
    (near : |(m : ℝ) - c.disk.boundary.idxOf t| ≤ ℓ) {N : ℕ}
    (held : ∀ n < N, ∀ e, (callerTrace x c)[n]? = some e →
      ℓ ≤ e.after.frame.lengths.left ∧ ℓ ≤ e.after.frame.lengths.right) (hN : N ≤ (callerTrace x c).length)
    (hne : m ≠ c.disk.boundary.idxOf t) : ∀ n ≤ N, heightOf (c.disk.boundary.idxOf t) m <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) m) := by
  have hi0 := hc.index_pos
  have hi1 := hc.index_lt
  intro n hn
  cases n with
  | zero =>
    rw [P1291.sides_zero, hc.split]
    generalize c.disk.boundary.idxOf t = i at *
    unfold heightOf sideOf
    split_ifs <;> simp only [SideLengths.get] <;> omega
  | succ n =>
    have hl : n < (callerTrace x c).length := by omega
    obtain ⟨h1, h2⟩ := held n (by omega) _ (List.getElem?_eq_getElem hl)
    rw [P1291.sides_succ c (List.getElem?_eq_getElem hl)]
    generalize c.disk.boundary.idxOf t = i at *
    obtain ⟨n1, n2⟩ := abs_le.1 near
    have key : ((heightOf i m : ℕ) : ℝ) + 1 ≤ ℓ := by
      unfold heightOf
      split_ifs with h
      · have : ((i - 1 - m : ℕ) : ℝ) + 1 = i - m := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      · have : ((m - i - 1 : ℕ) : ℝ) + 1 = m - i := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        linarith
    have : ((heightOf i m : ℕ) : ℝ) < ((((callerTrace x c)[n]'hl).after.frame.lengths.get (sideOf i m) : ℕ) : ℝ) := by
      unfold sideOf
      split_ifs <;> simp only [SideLengths.get] <;> linarith
    exact_mod_cast this
end pair

/-- Slots of the old rim keep their distance. -/
theorem arc_dist {R L : List ℕ} (h : Arc R L) (hR : R.Nodup) {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R) (hu' : u ∈ L) (hv' : v ∈ L) :
    (L.idxOf u : ℝ) - L.idxOf v = (R.idxOf u : ℝ) - R.idxOf v := by
  obtain ⟨X, B, Y, N, M, rfl, rfl, h3, h4⟩ := h
  have key (g : ℕ) (hg : g ∈ X ++ B ++ Y) (hg' : g ∈ N ++ B ++ M) :
      (N ++ B ++ M).idxOf g = N.length + B.idxOf g ∧ (X ++ B ++ Y).idxOf g = X.length + B.idxOf g := by
    have hN : g ∉ N := fun h => h3 g h hg
    have hM : g ∉ M := fun h => h4 g h hg
    have hB : g ∈ B := by
      simp only [List.mem_append] at hg'
      tauto
    have hX : g ∉ X := by
      intro h
      rw [List.append_assoc] at hR
      exact (List.nodup_append.1 hR).2.2 g h g (by simp [hB]) rfl
    rw [List.append_assoc, List.append_assoc, List.idxOf_append_of_notMem hN, List.idxOf_append_of_mem hB,
      List.idxOf_append_of_notMem hX, List.idxOf_append_of_mem hB]
    exact ⟨by omega, by omega⟩
  obtain ⟨a1, a2⟩ := key u hu hu'
  obtain ⟨b1, b2⟩ := key v hv hv'
  rw [a1, a2, b1, b2]
  push_cast; ring

end CriticalFK.P1825
