import CriticalFK.P2164Cell

/-! P2164: two realized charts on one map whose tapes differ only at seeds of free labels have the same callers and the same targets. (Generalizes
`P2165Keep`: any finite set of labels, and the changed seeds may be named by both charts.) -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2164
open I01 S03 S08 P656 P873 P865 P564 P1192 P2126
open P1302 (callers readsTarget setTape targetIndex)
open P1982 (callerTrace_same fresh_same detached_same down descend_one)
open P1920 (reads_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {S : Finset (S12.Address × ℕ)} {u : Seeds}

/-- Seeds of the labels in S. -/
def labelKeys (S : Finset (S12.Address × ℕ)) (x : PalmSample) : Set SeedKey := {q | ∃ e : S, q = labelKey x e.1}

/-- The number of a target is no free label. -/
theorem hit_off (R : Ready c S P m x) {a : S12.Address} (hr : readsTarget c a) {d} (hd : mosaicCaller x a = some d) {i : ℕ}
    (hm : (poolBirth x a,i+1) ∈ c.key.marks) : (2,d.poolKey,i) ∉ labelKeys S x := by
  rintro ⟨e, he⟩
  have h3 : d.poolKey = poolAt x e.1.1 := congrArg (fun q : SeedKey => q.2.1) he
  have h4 : i = e.1.2 := congrArg (fun q : SeedKey => q.2.2) he
  obtain ⟨h5, -⟩ := born_at R (reads_mem hr) hd h3.symm
  rw [← h5, h4] at hm
  exact (R.free _ e.2).2 hm

theorem targetAt_at (d : FanCaller (ST1.representative x.2.1.1.1)) {k : ℕ} (h : u (2,d.poolKey,k) = x.2.1.2 (2,d.poolKey,k)) :
    d.targetAt (setTape x u).2.1 k = d.targetAt x.2.1 k := by
  have h1 : targetSeed u d.poolKey k = targetSeed x.2.1.2 d.poolKey k := h
  change (cyclicSlot d.originalRim.length (targetSeed u d.poolKey k)).bind _ = _
  rw [h1]; rfl

section
variable (R : Ready c S P m x) (R' : Ready c S P m (setTape x u)) (hu : ∀ q, q ∉ labelKeys S x → q ∉ labelKeys S (setTape x u) → u q = x.2.1.2 q)
include R R' hu

omit R R' in
theorem twin_seed {q : SeedKey} (h : q.1 ≠ 2) : u q = x.2.1.2 q :=
  hu q (fun ⟨e, he⟩ => h (by rw [he]; rfl)) fun ⟨e, he⟩ => h (by rw [he]; rfl)

/-- A reader with the same caller and the same birth has the same target. -/
theorem twin_aim {a : S12.Address} (hr : readsTarget c a) {d} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller (setTape x u) a = some d)
    (hb : poolBirth (setTape x u) a = poolBirth x a) :
    targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d ∧ d.target (setTape x u).2.1 = d.target x.2.1 := by
  obtain ⟨i, hi⟩ := P1920.index_some R.base.1 hr
  obtain ⟨i', hi'⟩ := P1920.index_some R'.base.1 hr
  have m1 := P1598.read_mark R.base.1 hr hi
  have m2 := P1598.read_mark R'.base.1 hr hi'
  have e1 : targetIndex x.2.1 d = some i := (P1598.index_eq hd).trans hi
  have e2 : targetIndex (setTape x u).2.1 d = some i' := (P1598.index_eq (x := setTape x u) hd').trans hi'
  have s1 := targetAt_at d (hu _ (hit_off R hr hd m1) (hit_off R' hr (x := setTape x u) hd' (hb.symm ▸ m1)))
  have s2 := targetAt_at d (hu _ (hit_off R hr hd (hb ▸ m2)) (hit_off R' hr (x := setTape x u) hd' m2))
  obtain ⟨g1, g2⟩ := index_first e1
  obtain ⟨g3, g4⟩ := index_first e2
  have hii : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd (by rw [s1]; exact g1) (g4 i h)
    · exact h
    · exact absurd (by rw [← s2]; exact g3) (g2 i' h)
  subst hii
  refine ⟨e2.trans e1.symm, ?_⟩
  obtain ⟨t, ht, ht'⟩ := P1595.target_eq (x := x.2.1) d e1
  obtain ⟨s, hs, hs'⟩ := P1595.target_eq (x := (setTape x u).2.1) d e2
  rw [ht', hs', ← hs, ← ht]
  exact s1

omit R R' hu in
theorem twin_birth {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (h : ∀ b, b <+: a → mosaicCaller (setTape x u) b = mosaicCaller x b) :
    poolBirth (setTape x u) a = poolBirth x a := by
  have hd' : mosaicCaller (setTape x u) a = some d := (h a List.prefix_rfl).trans hd
  rw [P1404.poolBirth_eq hd, P1404.poolBirth_eq (x := setTape x u) hd']
  refine congrArg (fun o : Option ℕ => a.take (o.getD a.length)) (List.find?_congr fun j _ => ?_)
  rw [h _ (List.take_prefix _ _)]; rfl

theorem twin_caller (n : ℕ) : ∀ a ∈ chartCallers c, a.length = n → mosaicCaller (setTape x u) a = mosaicCaller x a := by
  have hs : ∀ K, sourceSeed u K = sourceSeed x.2.1.2 K := fun K => twin_seed hu (by decide : (1 : Fin 6) ≠ 2)
  have hc : ∀ i, loopSign u i = loopSign x.2.1.2 i := fun i => by
    unfold loopSign; rw [twin_seed hu (by decide : (0 : Fin 6) ≠ 2)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    rcases P1311.address_cases a with rfl | rfl | ⟨b, s, rfl⟩
    · exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
        congrArg some (fresh_same (k := x.1) (y := x.2.1.1) hs pair.1 true))
    · exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
        congrArg some (fresh_same (k := x.1) (y := x.2.1.1) hs pair.2 true))
    · have ha' := chart_callers R.base ha
      have hbc := P1596.child_mem ha'
      have hbl : b.length < n := by rw [child_length] at hn; omega
      have hb := ih _ hbl b (callers_chart hbc) rfl
      have hr : readsTarget c b := by
        have := child_reads R.base ha' (P1596.child_ne b s).1 (P1596.child_ne b s).2
        rwa [P1596.child_drop] at this
      obtain ⟨d, hd⟩ := caller_some R.base hbc
      have pre : ∀ b', b' <+: b → mosaicCaller (setTape x u) b' = mosaicCaller x b' := fun b' h => by
        obtain ⟨r, hr, h1⟩ := callers_chart hbc
        exact ih _ (h.length_le.trans_lt hbl) b' ⟨r, hr, h.trans h1⟩ rfl
      have ht : callerTrace (setTape x u).2.1 d = callerTrace x.2.1 d :=
        callerTrace_same (k := x.1) (y := x.2.1.1) hc (twin_aim R R' hu hr hd (hb.trans hd) (twin_birth hd pre)).2
      have hdet : detachedCaller (setTape x u).2.1 d = detachedCaller x.2.1 d :=
        funext fun e => detached_same (k := x.1) (y := x.2.1.1) hs d e
      have h1 : descendMosaicCaller (setTape x u) d [s] = descendMosaicCaller x d [s] := by
        refine (descend_one (setTape x u) d s).trans (Eq.trans ?_ (descend_one x d s).symm)
        exact congrArg₂ (fun (tr : List (PeelEvent (ST1.representative x.2.1.1.1))) f => down (·.step) (palmBlue x) tr f s) ht hdet
      rw [mosaicCaller_child, mosaicCaller_child, hb, hd]
      exact h1

/-- **The new tape keeps all targets.** -/
theorem twin_turn : Turn c P m x u := by
  refine ⟨R.base, fun q hq => twin_seed hu hq, fun a hr d hd => ?_⟩
  have ha := callers_chart (reads_mem hr)
  have h : ∀ b, b <+: a → mosaicCaller (setTape x u) b = mosaicCaller x b := fun b h => by
    obtain ⟨r, hr, h1⟩ := ha
    exact twin_caller R R' hu _ b ⟨r, hr, h.trans h1⟩ rfl
  exact twin_aim R R' hu hr hd ((h a List.prefix_rfl).trans hd) (twin_birth hd h)

theorem twin_keys : labelKeys S (setTape x u) = labelKeys S x := by
  have T := twin_turn R R' hu
  refine Set.ext fun q => exists_congr fun e => ?_
  have : poolAt (setTape x u) e.1.1 = poolAt x e.1.1 := by
    unfold poolAt; rw [caller_eq T (chart_callers R.base (R.free _ e.2).1)]; rfl
  unfold labelKey; rw [this]

/-- **The new labels fit.** -/
theorem twin_fits : (fun e : S => u (labelKey x e.1)) ∈ Fits c S x P m := by
  have T := twin_turn R R' hu
  refine ⟨free_of R (u := u) (fun _ => rfl) fun a ha => ⟨caller_eq T (chart_callers R.base ha.chart), index_eq T ha.reads⟩, ?_⟩
  have h : newTape x S (fun e : S => u (labelKey x e.1)) = u := by
    funext q
    by_cases hq : ∃ e : S, q = labelKey x e.1
    · obtain ⟨e, rfl⟩ := hq; exact new_at R _ e
    · rw [new_off _ (not_exists.1 hq)]
      exact (hu q hq (by rw [twin_keys R R' hu]; exact hq)).symm
  rw [relabel_eq, h]
  exact R'.base.1.2

end
end CriticalFK.P2164
