import CriticalFK.P558Plan
import CriticalFK.P1589Volume
import CriticalFK.P873Node

/-! P943: the finite areas of all children of a caller (the detached disks and the survivor of the route)
add up to at most the area of the caller. This holds at every sample. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P943
open I01 S03 P558

variable {k : ℕ} {x : FiniteSample k}

/-- The detached disks and the last survivor fit into the disk. -/
theorem trace_volume (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) :
    ((peelTrace x fuel z).map fun a => diskVolume a.child.filling.2).sum +
      diskVolume (((peelTrace x fuel z).getLast?.map (·.after.disk)).getD z.disk).filling.2 ≤
        diskVolume z.disk.filling.2 := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none =>
      have e : peelTrace x (fuel + 1) z = [] := by unfold peelTrace; rw [hn]
      rw [e]; simp
    | some a =>
      have e : peelTrace x (fuel + 1) z = a :: peelTrace x fuel a.after := by
        conv_lhs => unfold peelTrace
        rw [hn]
      have h1 := ih a.after
      have h2 := P1589.event_volume (P656.nextPeel_some hn)
      have h3 : ((a :: peelTrace x fuel a.after).getLast?.map (·.after.disk)).getD z.disk =
          ((peelTrace x fuel a.after).getLast?.map (·.after.disk)).getD a.after.disk := by
        rw [List.getLast?_cons]
        cases (peelTrace x fuel a.after).getLast? <;> rfl
      rw [e, h3, List.map_cons, List.sum_cons]
      omega

theorem detached_disk (c : FanCaller (ST1.representative x.1.1)) (a) :
    (detachedCaller x c a).disk = a.child := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem children_volume (c : FanCaller (ST1.representative x.1.1)) :
    ((callerChildren x c).map fun d => diskVolume d.disk.filling.2).sum ≤ diskVolume c.disk.filling.2 := by
  have hp : ((callerChildren x c).map fun d => diskVolume d.disk.filling.2).sum =
      ((callerTrace x c).map fun a => diskVolume a.child.filling.2).sum +
        ((terminalCaller x c).toList.map fun d => diskVolume d.disk.filling.2).sum := by
    unfold callerChildren
    rw [((List.mergeSort_perm _ _).map _).sum_eq, List.map_append, List.sum_append, List.map_map]
    congr 3
    funext a
    exact congrArg (fun D : EmbeddedDisk (ST1.representative x.1.1) => diskVolume D.filling.2) (detached_disk c a)
  rw [hp]
  cases ht : c.target x with
  | none =>
    have h1 : callerTrace x c = [] := by simp [callerTrace, ht]
    have h2 : terminalCaller x c = none := by simp [terminalCaller, ht]
    simp [h1, h2]
  | some t =>
    have h1 : callerTrace x c = routeTrace x c.disk c.sourceIndex (c.disk.boundary.idxOf t) := by
      simp [callerTrace, ht]
    have h3 := trace_volume (6 * (k+1) + 1)
      ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    change ((routeTrace x c.disk c.sourceIndex (c.disk.boundary.idxOf t)).map _).sum +
      diskVolume (((routeTrace x c.disk c.sourceIndex (c.disk.boundary.idxOf t)).getLast?.map _).getD c.disk).filling.2 ≤
        diskVolume c.disk.filling.2 at h3
    rw [← h1] at h3
    refine le_trans (Nat.add_le_add_left ?_ _) h3
    cases hd : terminalCaller x c with
    | none => simp
    | some d =>
      have h4 : d.disk = ((callerTrace x c).getLast?.map (·.after.disk)).getD c.disk := by
        simp only [terminalCaller, ht, bind, Option.bind] at hd
        split at hd
        · contradiction
        · cases Option.some.inj hd; rfl
      simpa using (congrArg (fun D : EmbeddedDisk (ST1.representative x.1.1) => diskVolume D.filling.2) h4).le

/-- A sum over the places of a list. -/
theorem tsum_places {α : Type*} (g : α → ℝ≥0∞) (l : List α) :
    ∑' i : ℕ, (l[i]?).elim 0 g = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [ih]

theorem sum_ofReal (u : ℝ) (hu : 0 ≤ u) (l : List ℕ) :
    (l.map fun n : ℕ => ENNReal.ofReal (u * (n : ℝ))).sum = ENNReal.ofReal (u * (l.sum : ℝ)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_add, mul_add]

theorem treeArea_finite (x : PalmSample) (P u : ℝ) (a : S12.Address) :
    treeArea (finitePrimary x P u) a =
      (finiteCaller x a).elim 0 fun c => ENNReal.ofReal (u * (diskVolume c.disk.filling.2 : ℝ)) := by
  unfold treeArea finitePrimary
  cases finiteCaller x a <;> rfl

theorem unit_nonneg (P : ℝ) : 0 ≤ pairAreaUnit P := by unfold pairAreaUnit; positivity

/-- **Finite domination.** At every sample the areas of all children add up to at most the area of the parent. -/
theorem total_le {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (a : S12.Address) (j : ℕ) (ω : Ω) :
    finiteChildTotal p a j ω ≤ P558.finiteArea p j ω a := by
  unfold finiteChildTotal P558.finiteArea
  simp only [treeArea_finite]
  have hc : ∀ i, finiteCaller (p.finite j ω) (childAddress a i) = _ :=
    fun i => P873.finiteCaller_child (p.finite j ω) a i
  simp only [hc]
  cases hx : finiteCaller (p.finite j ω) a with
  | none => simp
  | some c =>
    simp only [Option.bind_some, Option.elim_some]
    rw [tsum_places (fun d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => ENNReal.ofReal (pairAreaUnit (p.scale j) * (diskVolume d.disk.filling.2 : ℝ)))]
    have h1 := sum_ofReal _ (unit_nonneg (p.scale j))
      ((callerChildren (p.finite j ω).2.1 c).map fun d => diskVolume d.disk.filling.2)
    rw [List.map_map] at h1
    refine h1.le.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast children_volume c) (unit_nonneg _)

end CriticalFK.P943
