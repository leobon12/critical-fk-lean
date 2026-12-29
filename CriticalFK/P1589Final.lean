import CriticalFK.P1589Child
import CriticalFK.P1589Law
import CriticalFK.P1589Volume
import CriticalFK.P804
import CriticalFK.P957
import CriticalFK.P958Main
import CriticalFK.P481Cap
import CriticalFK.P192Push

/-! P1589: the corrected statement `P1589.FiniteBranch`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1589
open I01 S03 S08 S48 P564 P1193 P656 P659 P842

variable {n : ℕ} {D : Disk n}

/-- The tree of an entry at a longer address starts at the child. -/
theorem tree_step {k : ℕ} {x : FiniteSample k} {c e : FanCaller (ST1.representative x.1.1)} {i : ℕ} (h : (callerChildren x c)[i]? = some e)
    (P unit : ℝ) (a : List ℕ) : callerTree x c P unit (i :: a) = rebirth (i :: a) (callerTree x e P unit a) := by
  unfold callerTree
  simp only [descendCaller, h, Option.bind_some]
  cases descendCaller x e a <;> rfl

theorem tree_same {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool} (hM : Marked S twist)
    {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} (h : Rel S twist c d)
    (hc : Good x c) (hd : Good y d) (P unit : ℝ) (a : List ℕ) : callerTree x c P unit a = callerTree y d P unit a := by
  have h1 := tree_eq hM h hc hd a (Encodable.encode a) P unit
  unfold callerTree
  cases h2 : descendCaller x c a with
  | none =>
    cases h3 : descendCaller y d a with
    | none => rfl
    | some f => rw [h2, h3] at h1; cases h1
  | some e =>
    cases h3 : descendCaller y d a with
    | none => rw [h2, h3] at h1; cases h1
    | some f => rw [h2, h3] at h1; exact congrArg Sum.inr (Option.some.inj h1)

theorem entryTree_some {k : ℕ} {E : Disk k} {K : JoinedDisk k E} (h : joinedDisk E = some K) (P : ℝ) (u : Seeds) (m : EntryMode) :
    entryTree P ⟨k, E⟩ u m = callerTree (K.sample, entryTape K u m) (entryCaller K (entryTape K u m) m) P (pairAreaUnit P) := by
  unfold entryTree
  dsimp only
  rw [h]

theorem sum_getD (l : List ℕ) : ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  rw [← Fin.sum_univ_getElem, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl

/-- **The first step of one disk.** -/
theorem splits_of (hn : 2 ≤ n) {u : Seeds} (hu : P657.DenseSeeds u) (T : Tapes) {m : EntryMode} (hm : m.1 = false) (ha : 0 < aim n m) :
    Splits n m (⟨n, D⟩, u) (P800.wordOf (rootRecord (some (aim n m, aim n m + 1)) (⟨n, D⟩, u)))
      (zipInputs (P657.fillings (some (aim n m, aim n m + 1)) (⟨n, D⟩, u), rawTapes (some (aim n m, aim n m + 1)) ((⟨n, D⟩, u), T))) := by
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨n, D⟩ (by change 0 < n; omega)).1
  have hlt := aim_lt ha
  obtain ⟨e1, e2, e3, e4, e5⟩ := entry_start hJ hu hm ha
  have ew : P800.wordOf (rootRecord (some (aim n m, aim n m + 1)) (⟨n, D⟩, u)) =
      (⟨aim n m - 1, n - aim n m - 1⟩, (routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m)).map (·.step)) := by
    unfold P800.wordOf rootRecord
    dsimp only
    rw [hJ]
    refine Prod.ext e5 ?_
    change (callerTrace _ _).map _ = _
    rw [e3, e2]
  have eq' : (callerSplit (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m),
      callerSteps (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m)) =
      (⟨aim n m - 1, n - aim n m - 1⟩, (routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m)).map (·.step)) := by
    refine Prod.ext e4 ?_
    change (callerTrace _ _).map _ = _
    rw [e1]
  have ef : ∀ {i : ℕ} {ev : PeelEvent (ST1.representative J.sample.1)}, (routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m))[i]? = some ev →
      (callerTrace (seeded (D := ⟨n, D⟩) J u) (startCaller (D := ⟨n, D⟩) J u (some (aim n m, aim n m + 1))))[i]? = some ev := by
    intro i ev h
    rw [e3, ← e2]; exact h
  rw [ew]
  refine ⟨?_, fun P => ⟨?_, fun i hi hr a => ?_⟩⟩
  · have h1 := caller_volume (x := seeded (D := ⟨n, D⟩) J u) (startCaller (D := ⟨n, D⟩) J u (some (aim n m, aim n m + 1)))
    rw [e3, ← e2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← sum_getD]
    simp only [List.length_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h2 := List.getElem?_eq_getElem hi'
    change diskVolume (P657.fillings _ _ i).2 = _
    rw [P957.fillings_eq (x := (⟨n, D⟩, u)) hJ (ef h2), List.getD_eq_getElem?_getD, List.getElem?_map, h2]
    rfl
  · rw [entryTree_some hJ]
    change (Sum.inr (callerNode _ _ _ _ _) : Unit ⊕ S12.PrimaryNode) = _
    rw [entry_node u hm P, eq']
  · have ht : ((entryCaller J (entryTape J u m) m).target (J.sample, entryTape J u m)).isSome := by
      rw [entry_target J u _ hm ha, List.getElem?_eq_getElem (by rw [cap_length]; exact hlt)]; rfl
    have h1 := child_at (x := (J.sample, entryTape J u m)) ht (i := i)
    simp only [eq'] at h1
    rw [e1] at h1
    obtain ⟨ev, hev, hs, hch⟩ := h1 (by simpa using hi) (by
      change survivor _ < _ at hr
      have h2 : P910.rest (callerSplit (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m))
        (callerSteps (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m)) = survivor (callerSplit (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m),
          callerSteps (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m)) := rfl
      rw [h2, eq']; exact hr)
    set q : P1193.Word := (⟨aim n m - 1, n - aim n m - 1⟩, (routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m)).map (·.step)) with hq
    set k := P909.pick q i with hk
    have hp : 0 < ev.child.filling.1 := by omega
    obtain ⟨B, hB, -⟩ := P804.Gap7_of ⟨n, D⟩ hn u (some (aim n m, aim n m + 1)) (one_valid ha hlt) J hJ
    obtain ⟨A, hA⟩ := sideOption_exists _ (hB ⟨(k, ev), ef hev, hp⟩)
    have hA' := sideOption_spec hA
    have hqi : q.2[k]? = some ev.step := by
      change ((routeTrace _ _ _ _).map (·.step))[k]? = _
      rw [List.getElem?_map, hev]; rfl
    have hbel : Below ev.child J.interior := (trace_below (x := (J.sample, entryTape J u m)) _ (z := ⟨J.interior, _⟩) (List.mem_of_getElem? hev)).1
    have hcop := tapes_agree hJ hbel A hA' m (childMode n m q k) fun r s h =>
      P957.raw_eq (x := (⟨n, D⟩, u)) (w := some (aim n m, aim n m + 1)) (i := k) hJ (ef hev) hp hA T h
    have hrel : Rel (A.across (x := (J.sample, entryTape J u m)) _ hcop) (!ev.child.blue)
        (detachedCaller (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m) ev)
        (entryCaller A.cap (entryTape A.cap (rawTapes (some (aim n m, aim n m + 1)) ((⟨n, D⟩, u), T) k) (childMode n m q k)) (childMode n m q k)) := by
      cases hst : ev.step with
      | face s runs => exact child_face hJ hev hp hA' rfl hqi rfl hcop hst
      | bridge s j => exact child_bridge hm ha rfl hev rfl hq hqi rfl hs.symm hcop hst
    rw [entryTree_some hJ, tree_step hch]
    refine congrArg (rebirth (i :: a)) ?_
    change _ = entryTree P (P657.fillings _ _ k) (rawTapes _ _ k) _ a
    rw [P957.fillings_eq (x := (⟨n, D⟩, u)) hJ (ef hev)]
    rw [entryTree_some hA']
    exact tree_same (A.marked (x := (J.sample, entryTape J u m)) _ hcop) hrel
      (Good.child (entry_good hJ (by omega) (entryTape J u m) m) (List.mem_of_getElem? hch)) (entry_good hA' hp _ _) P _ a

/-- **The first step of the exploration of an entry with a fixed list of labels.** -/
theorem FiniteBranch_of : CriticalFK.P1589.FiniteBranch := by
  intro n hn m hm ha
  have hlt := aim_lt ha
  set w : P657.Window := some (aim n m, aim n m + 1) with hw
  let Φ : S48.FanInput × Tapes → S48.FanInput × P1193.Word × (ℕ → S48.FanInput) := fun v =>
    (v.1, P800.wordOf (rootRecord w v.1), zipInputs (P657.fillings w v.1, rawTapes w v))
  have hΨ : Measurable fun v : S48.FanInput × Tapes => (P800.wordOf (rootRecord w v.1), zipInputs (P657.fillings w v.1, rawTapes w v)) :=
    ((measurable_fst.comp (P800.observation_measurable w)).comp measurable_fst).prodMk
      (zipInputs_measurable.comp (((P800.fillings_measurable w).comp measurable_fst).prodMk (P955.rawTapes_measurable w)))
  have hΦ : Measurable Φ := measurable_fst.prodMk hΨ
  refine ⟨((S48.fanLaw n).prod tapesLaw).map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    change ((S48.fanLaw n).prod tapesLaw).map Prod.fst = S48.fanLaw n
    simp
  · rw [Measure.map_map measurable_snd hΦ]
    refine (one_law hn ha hlt).trans ?_
    congr 1
    unfold P480.stopLaw rootLaw
    rw [Measure.map_map (measurable_of_countable _) P480.stopWord_measurable]
    rfl
  · refine P192.ae_map_push hΦ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fanLaw_per n),
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae P958.Gap4_of)] with v h1 h2
    obtain ⟨⟨⟨n', D⟩, u⟩, T⟩ := v
    obtain rfl : n' = n := h1
    exact splits_of hn h2.1 T hm ha

end CriticalFK.P1589

#print axioms CriticalFK.P1589.FiniteBranch_of
