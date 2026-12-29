import CriticalFK.P1662Hit
import CriticalFK.P1665Stop
import CriticalFK.P1663Defs

/-! P1726: the paths of a tree of callers; two trees have the same paths if a relation of callers is handed down.
Matching callers (`P657.SeedMatch`) have the same paths, and the tree does not see the root of the disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P843

/-- Paths of the callers below `c`. -/
def run {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (a : List ℕ) : Option S12.SidePath :=
  (descendCaller x c a).map fun e => callerPath x e 2

theorem paths_run {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (unit : ℝ) :
    P1663.paths (callerTree x c 2 unit) = run x c := by
  funext a
  unfold P1663.paths callerTree run
  cases descendCaller x c a <;> rfl

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

theorem run_cons (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) (a : List ℕ) :
    run x c (i :: a) = ((callerChildren x c)[i]?).bind fun d => run x d a := by
  unfold run
  simp only [descendCaller]
  cases (callerChildren x c)[i]? <;> rfl

/-- Induction over the address. -/
theorem run_rel (R : FanCaller (ST1.representative x.1.1) → FanCaller (ST1.representative y.1.1) → Prop)
    (h1 : ∀ c d, R c d → callerPath x c 2 = callerPath y d 2)
    (h2 : ∀ c d, R c d → List.Forall₂ R (callerChildren x c) (callerChildren y d)) :
    ∀ (a : List ℕ) c d, R c d → run x c a = run y d a
  | [], c, d, h => congrArg some (h1 c d h)
  | i :: a, c, d, h => by
    rw [run_cons, run_cons]
    have h3 := forall₂_get (h2 c d h) i
    generalize (callerChildren x c)[i]? = o at h3
    generalize (callerChildren y d)[i]? = o' at h3
    cases h3 with
    | none => rfl
    | some h => exact run_rel R h1 h2 a _ _ h

/-- Split and word give the path. -/
theorem path_eq {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}
    (h : callerSplit x c = callerSplit y d) (h' : callerSteps x c = callerSteps y d) (P : ℝ) :
    callerPath x c P = callerPath y d P := by
  rw [P661.callerPath_eq, P661.callerPath_eq]
  congr 1
  funext i
  have h1 := P661.callerSides_run x c i
  rw [h, h', P661.callerSides_run y d i] at h1
  exact (Option.some.inj h1).symm

/-- **Matching callers have the same paths.** -/
theorem run_match {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ}
    (hm : SeedMatch x y c d φ) : run x c = run y d := by
  obtain ⟨hx,hy,hc,hd,hcl,hdl,hcn,hdn,hcs,hds,S,twist,hφ,hdis,hblue,hsource,hfresh,hel,hentry,hseed,hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  have hr : Replay S twist c d := ⟨hc,hd,hcl,hdl,hcs,hds,fun _ => hcn,fun _ => hdn,hdis,hblue,hsource,hfresh,
    by simpa only [hφ'] using hel,fun _ => by simpa only [hφ'] using hentry,fun _ => hseed⟩
  funext a
  refine run_rel (fun e f => Replay S twist e f ∧ (e.disk = c.disk ∨ Lost c.disk e.disk)) ?_ ?_ a c d ⟨hr, .inl rfl⟩
  · rintro e f ⟨h, -⟩
    exact path_eq (h.split Gap1_of hx hy).symm (forall₂_map_eq (h.trace Gap1_of hx hy) _ _ fun _ _ he => he.1) 2
  · rintro e f ⟨h, hl⟩
    have h1 := (Gap2_of Gap1_of _ _ x y S twist e f hx hy h fun ev hev F hF hB hP =>
      hbirth ev.child F hF hB hP (caller_trace_lost hl hev).1.key_ne).2
    refine (forall₂_members h1).imp fun u v h => ⟨h.2.2.1, child_lost hl h.1⟩

/-! ### The root of the disk -/

/-- The caller of the disk rooted at the active slot. -/
def rooted (c : FanCaller (ST1.representative x.1.1)) : FanCaller (ST1.representative x.1.1) :=
  P1291.stopped c (P872.start x c)

theorem no_children {c : FanCaller (ST1.representative x.1.1)} (h : c.target x = none) : callerChildren x c = [] := by
  simp [callerChildren, callerTrace, terminalCaller, h]

theorem rooted_children {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) :
    List.Forall₂ (fun e f => f = e ∨ CallerValid e ∧ f = rooted e) (callerChildren x c) (callerChildren x (rooted c)) := by
  have refl : ∀ l : List (FanCaller (ST1.representative x.1.1)),
      List.Forall₂ (fun e f => f = e ∨ CallerValid e ∧ f = rooted e) l l := fun l => List.forall₂_same.2 fun _ _ => .inl rfl
  have ht0 : (rooted c).target x = c.target x := P1665.start_target hc
  cases ht : c.target x with
  | none => rw [no_children ht, no_children (ht0.trans ht)]; exact .nil
  | some t =>
    have hd : (rooted c).target x = some t := ht0.trans ht
    have hz : P872.before (P872.start x c) (callerTrace x c) 0 = some (P872.start x c) := P1665.start_before
    have htr : callerTrace x (rooted c) = callerTrace x c := by
      have := (P1291.stopped_trace hc hz hd).1
      rwa [List.drop_zero] at this
    have hp : 0 < c.disk.filling.1 := by have := target_perimeter hc (by rw [ht]; rfl); omega
    obtain ⟨hD, hmem, h0, ha⟩ := P1665.start_disk hc hp
    have hin : ∀ u ∈ c.eligible, u ∈ (P872.start x c).pointedDisk.boundary := fun u hu => (hmem u).2 (hc.2.1 u hu)
    have hdet : (callerTrace x (rooted c)).map (detachedCaller x (rooted c)) = (callerTrace x c).map (detachedCaller x c) := by
      rw [htr]
      exact List.map_congr_left fun e _ => P1665.detached_same e fun _ _ _ u hu _ => hin u hu
    by_cases hl : 0 < (callerTrace x c).length
    · have hterm : terminalCaller x (rooted c) = terminalCaller x c :=
        P1665.terminal_same hc hz hd hl fun e _ u hu _ => hin u hu
      unfold callerChildren
      rw [hdet, hterm]
      exact refl _
    · have hnil : callerTrace x c = [] := List.length_eq_zero_iff.1 (by omega)
      have hv := fun e (he : e ∈ callerChildren x c) => child_valid hc he
      unfold callerChildren at hv ⊢
      rw [hdet, hnil]
      rw [hnil] at hv
      simp only [List.map_nil, List.nil_append] at hv ⊢
      have ha' : (rooted c).active = c.active := P1665.start_active hc hp
      have he' : (rooted c).eligible = c.eligible := P1665.start_eligible hc
      have hf : c.eligible.filter (fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary) =
          c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary) :=
        List.filter_congr fun u _ => by simp only [hmem]
      have e1 : terminalCaller x c = if c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary) = [] then none else
          some ⟨c.disk, c.poolKey, c.originalRim, c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary),
            c.disk.boundary.idxOf c.active, false, false⟩ := by
        unfold terminalCaller
        simp only [ht, hnil, Option.bind_eq_bind, Option.bind_some, List.getLast?_nil, Option.map_none, Option.getD_none]
      have e2 : terminalCaller x (rooted c) = if c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary) = [] then none else
          some ⟨(P872.start x c).pointedDisk, c.poolKey, c.originalRim,
            c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary), 0, false, false⟩ := by
        have hi : (P872.start x c).pointedDisk.boundary.idxOf c.active = 0 := by
          cases hL : (P872.start x c).pointedDisk.boundary with
          | nil => rw [hL] at h0; simp at h0
          | cons a L =>
            rw [hL] at h0
            obtain rfl : a = c.active := by simpa using h0
            exact List.idxOf_cons_self
        unfold terminalCaller
        simp only [hd, htr, hnil, Option.bind_eq_bind, Option.bind_some, List.getLast?_nil, Option.map_none, Option.getD_none,
          ha', he']
        change (if c.eligible.filter (fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary) = [] then none else
          some (⟨(P872.start x c).pointedDisk, c.poolKey, c.originalRim,
            c.eligible.filter (fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary),
              (P872.start x c).pointedDisk.boundary.idxOf c.active, false, false⟩ : FanCaller _)) = _
        rw [hf, hi]
      rw [e1] at hv ⊢
      rw [e2]
      split_ifs at hv ⊢ with hz
      · exact refl _
      · simp only [Option.toList_some, List.mergeSort_singleton] at hv ⊢
        refine .cons (.inr ⟨hv _ (List.mem_singleton.2 rfl), ?_⟩) .nil
        set e : FanCaller (ST1.representative x.1.1) := ⟨c.disk, c.poolKey, c.originalRim,
          c.eligible.filter (fun u => u ≠ t ∧ u ∈ c.disk.boundary), c.disk.boundary.idxOf c.active, false, false⟩ with he
        have hve : CallerValid e := hv _ (List.mem_singleton.2 rfl)
        have hae : e.active = c.active := by
          change c.disk.boundary[c.disk.boundary.idxOf c.active]?.getD 0 = _
          rw [List.getElem?_idxOf ha, Option.getD_some]
        have h3 : (P872.start x e).pointedDisk = (P872.start x c).pointedDisk := by
          rw [(P1665.start_disk hve hp).1, hD, hae]
        have h4 : (rooted e).eligible = e.eligible := P1665.start_eligible hve
        have h5 : rooted e = ⟨(P872.start x e).pointedDisk, c.poolKey, c.originalRim, (rooted e).eligible, 0, false, false⟩ := rfl
        rw [h5, h4, h3]

/-- **The paths do not see the root.** -/
theorem run_rooted {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) : run x (rooted c) = run x c := by
  funext a
  refine (run_rel (fun e f => f = e ∨ CallerValid e ∧ f = rooted e) ?_ ?_ a c _ (.inr ⟨hc, rfl⟩)).symm
  · rintro e f (rfl | ⟨he, rfl⟩)
    · rfl
    · exact (P1665.start_path he 2).symm
  · rintro e f (rfl | ⟨he, rfl⟩)
    · exact List.forall₂_same.2 fun _ _ => .inl rfl
    · exact rooted_children he

/-- Flags of the root are not seen. -/
theorem run_flags (c : FanCaller (ST1.representative x.1.1)) (b b' : Bool) :
    run x {c with fresh := b, positive := b'} = run x c := by
  funext a
  cases a with
  | nil => rfl
  | cons i a => rfl

end CriticalFK.P1726
