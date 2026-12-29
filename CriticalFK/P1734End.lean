import CriticalFK.P1734Halt
import CriticalFK.P1734Read
import CriticalFK.P656Halt
import CriticalFK.P1380
import CriticalFK.P1291Resume

/-! P1734: the survivor of a stopped route. Its disk, rooted at the active slot, has a bridge at the root or a ring of degree 1. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open S03 P480 S48 I01 P656 P1158 F14

/-- A disk where no step is admissible, for one coin, has one of the profiles. -/
theorem prof_of_halt {b : S08.SideLengths} {s : Side} {E : S08.Filling} (h : HaltS s b E) (hE : E.1 = b.perimeter) :
    ∃ τ, E ∈ Prof τ := by
  have hp : 0 < E.1 := by rw [hE]; simp [S08.SideLengths.perimeter]
  obtain ⟨p, u | T⟩ := E
  · exact absurd u.2 (by dsimp only at hp; omega)
  dsimp only at hp hE
  by_cases hb : P73.IsBridgeDisk T
  · obtain ⟨⟨i, C, E⟩, hr⟩ := P73.bridgeRel_exists ⟨T, hb⟩
    refine ⟨some i, ⟨i, C⟩, ⟨p - 2 - i, E⟩, rfl, ?_, (brJ_iff T C E).2 hr⟩
    have := i.isLt
    dsimp only; omega
  · obtain ⟨⟨j, ⟨l, w, C⟩, E⟩, hr⟩ := P73.faceRel_exists hp ⟨T, hb⟩
    obtain ⟨runs, h1, h2, h3, h4⟩ := runs_of_ring s (Nat.succ_pos j) w
    have hJ : FcJ ⟨p, .inr T⟩ ⟨l, C⟩ ⟨p + j - 1, E⟩ (runWord s runs) :=
      (fcJ_iff T C E (Nat.succ_pos j) (by omega) w _ h3 h4).2 hr
    obtain ⟨E', hE'⟩ := rer_exists (newRoot (p + j - 1) (.face s runs)) ⟨p + j - 1, E⟩
    have hA : FAttach ⟨p, .inr T⟩ (.face s runs) ⟨l, C⟩ E' :=
      (fatt_face _ _ _ s runs).2 ⟨by omega, h2.symm, _, hE', by dsimp only; omega, hJ⟩
    have h5 := h _ _ _ hA rfl
    have h6 : ¬ (0 < runs.length ∧ 2 ≤ b.get s + runs.length) := fun h => by
      simp only [S08.lengthStep] at h5
      rw [ite_eq_left h] at h5
      cases h5
    obtain rfl : j = 0 := by omega
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain rfl : r = l := by simpa using h2
    refine ⟨none, ⟨r, C⟩, ⟨p + 0 - 1, E⟩, by dsimp only; omega, ?_⟩
    have hw : runWord s [r] = runWord .left [r] := by cases s <;> rfl
    rw [← hw]; exact hJ

variable {x : PalmSample} {l : S12.Address} {d : FC x}

/-- A caller below a root which was not cut off is the survivor of its parent. -/
theorem survivor (hd : finiteCaller x l = some d) (h1 : l ≠ []) (h2 : l ≠ [0]) (hc : ¬ Cut x l) :
    ∃ g, finiteCaller x l.dropLast = some g ∧ terminalCaller x.2.1 g = some d := by
  obtain ⟨a, i, rfl⟩ : ∃ a i, l = a ++ [i] := ⟨l.dropLast, l.getLast h1, (List.dropLast_append_getLast h1).symm⟩
  obtain ⟨i', hi⟩ := P1380.append_child a i h2
  rw [List.dropLast_concat]
  have hd' := hd
  rw [hi, P873.finiteCaller_child, Option.bind_eq_some_iff] at hd'
  obtain ⟨g, hg, hm⟩ := hd'
  refine ⟨g, hg, ?_⟩
  by_contra hn
  obtain ⟨s, e, c', h3, h4, h5⟩ := P1380.from_trace hg (hi ▸ hd) hn
  obtain rfl : g = c' := Option.some.inj (hg.symm.trans h4)
  refine hc ⟨d, g, hd, by rw [List.dropLast_concat]; exact hg, e, ?_, ?_⟩
  · have := List.mem_of_getElem? h3
    simpa [requestTrace, hg] using this
  · rw [hi] at hd; exact Option.some.inj (hd.symm.trans h5)

theorem rr_of {j : ℕ} {E F : S08.Filling} (h : Rer j E F) : rr j F = E :=
  (P651.reroot_spec F.2 j).left_unique h

/-- **The survivor has a profile at its active slot.** -/
theorem survivor_prof {g : FC x} (hv : CallerValid (x := x.2.1) g) (hl : Placed g.disk) (hd : terminalCaller x.2.1 g = some d) :
    ∃ τ, rr d.sourceIndex d.disk.filling ∈ Prof τ := by
  have hdv := terminal_valid (x := x.2.1) hv hd
  unfold terminalCaller at hd
  cases ht : g.target x.2.1 with
  | none => simp [ht] at hd
  | some t =>
    set z₀ : PeelState (ST1.representative x.2.1.1.1) := ⟨g.disk, frameAt g.disk.boundary g.sourceIndex (g.disk.boundary.idxOf t)⟩
    set fuel := 6 * (x.1 + 1) + 1
    have htr : callerTrace x.2.1 g = peelTrace x.2.1 fuel z₀ := by simp only [callerTrace, ht, routeTrace]; rfl
    set z := finalState x.2.1 fuel z₀ with hz
    have hn : nextPeel x.2.1 z = none := route_exhausted x.2.1 g.disk _ _ hv.1
    have hz0 : z₀.Valid := caller_initial hv ht
    have hs : g.sourceIndex < g.disk.boundary.length := by
      rw [boundary_length]
      have := target_perimeter hv (by simp [ht])
      exact hv.2.2.resolve_right (by omega)
    have key : z.Valid ∧ Placed z.disk ∧ d.disk = z.disk ∧ d.sourceIndex = z.disk.boundary.idxOf z.frame.active := by
      simp only [ht, bind, Option.bind] at hd
      cases hl' : (callerTrace x.2.1 g).getLast? with
      | none =>
        have hz1 : z = z₀ := by rw [hz, finalState, ← htr, hl']; rfl
        simp only [hl', Option.map_none, Option.getD_none] at hd
        split_ifs at hd with he
        cases hd
        rw [hz1]
        refine ⟨hz0, hl, rfl, ?_⟩
        change _ = g.disk.boundary.idxOf (frameAt g.disk.boundary g.sourceIndex _).active
        rw [frameAt_active _ hs]; rfl
      | some a =>
        have hz1 : z = a.after := by rw [hz, finalState, ← htr, hl']; rfl
        simp only [hl', Option.map_some, Option.getD_some] at hd
        split_ifs at hd with he
        cases hd
        have ha := last_event hl'
        have hp := (caller_trace_placed hl ha).2
        rw [htr] at ha
        obtain ⟨y, hy⟩ := trace_event _ _ ha
        rw [hz1]
        exact ⟨hy.2.1, hp, rfl, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := key
    have hm := valid_active k1
    obtain ⟨E, r, -, h2, h3⟩ := P1291.rerooted_active z.disk hm
    obtain ⟨s, hs⟩ := halt_of_none k1 k2 ⟨⟨_, h2⟩, h3⟩ hn
    obtain ⟨τ, hτ⟩ := prof_of_halt hs (h2.1.trans (valid_perimeter k1))
    refine ⟨τ, ?_⟩
    rw [k4, k3, rr_of ⟨r, h2⟩]
    exact hτ

end CriticalFK.P1734
