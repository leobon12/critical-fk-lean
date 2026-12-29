import CriticalFK.P503DiskEncoding
import CriticalFK.F14DiskProofs
import CriticalFK.I01DefsActual10Passages

/-! The runs inside one offspring disk read only as many coins as it has loops, and
a run is not longer than the budget of its polygon. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P574
open I01 F14 S19

def loops (F : S08.Filling) : ℕ := S03.diskLoops F.2

lemma loops_point : loops pointFilling = 0 := rfl

lemma sides_detached (d : DiskCode) : (ringSides d.detached).length ≤ (ringSides d).length := by
  cases d with
  | point => exact le_rfl
  | bridge a b =>
    simp only [DiskCode.detached]
    split_ifs <;> simp [ringSides]
  | ring p s rs a b => simp [DiskCode.detached, ringSides]; omega

lemma sides_retained (d : DiskCode) : (ringSides d.retained).length ≤ (ringSides d).length := by
  cases d with
  | point => exact le_rfl
  | bridge a b =>
    simp only [DiskCode.retained]
    split_ifs <;> simp [ringSides]
  | ring p s rs a b => simp [DiskCode.retained, ringSides]; omega

lemma run_sides (p t : ℕ) (d : DiskCode) :
    ∀ e ∈ (runSegment p t d).fillings, (ringSides e).length ≤ (ringSides d).length := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · intro e he
      simp only [SegmentOutput.prepend, List.mem_cons] at he
      rcases he with rfl | he
      · exact sides_detached d
      · exact (ih d.retained e he).trans (sides_retained d)
    · simp

lemma run_lengths (p t : ℕ) (d : DiskCode) :
    (runSegment p t d).fillings.length = (runSegment p t d).word.length + 1 ∧
    (runSegment p t d).word.length ≤ t := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · have := ih d.retained
      simp only [SegmentOutput.prepend, List.length_cons]
      omega
    · simp

lemma decoded_loops (e : DiskCode) :
    loops ((decodedDisk e).getD pointFilling) ≤ (ringSides e).length := by
  unfold decodedDisk
  split_ifs with h
  · exact (P503.represents_stats e h.choose_spec).2.symm.le
  · simp [loops_point]

lemma trace_word (c : DiskCode) :
    (balancedTrace c).steps.map Prod.fst = (balancedSegment c).word := by
  simp only [balancedTrace]
  rw [List.map_fst_zip]
  rw [List.length_map, (run_lengths _ _ _).1]
  exact Nat.le_succ _

lemma trace_length (c : DiskCode) :
    (balancedTrace c).steps.length = (balancedSegment c).word.length := by
  rw [← trace_word, List.length_map]

lemma trace_budget (c : DiskCode) :
    (balancedTrace c).steps.length ≤ segmentBudget c.perimeter := by
  rw [trace_length]; exact (run_lengths _ _ _).2

lemma trace_loops (c : DiskCode) (u : ℕ) :
    loops ((balancedTrace c).fillingAt u) ≤ (ringSides c).length := by
  have hF : ∀ x ∈ (balancedSegment c).fillings.map (fun d => (decodedDisk d).getD pointFilling),
      loops x ≤ (ringSides c).length := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (decoded_loops e).trans (run_sides _ _ _ e he)
  unfold SegmentTrace.fillingAt
  cases h : (balancedTrace c).steps[u]? with
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    have hx := List.mem_of_getElem? h
    simp only [balancedTrace] at hx
    exact hF _ (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  | none =>
    simp only [Option.map_none, Option.getD_none, balancedTrace]
    cases h' : ((balancedSegment c).fillings.map
        (fun d => (decodedDisk d).getD pointFilling))[(balancedSegment c).word.length]? with
    | some x => exact hF _ (List.mem_of_getElem? h')
    | none => simp [loops_point]

lemma code_sides {p : ℕ} (D : S03.Disk p) (coins : ℕ → Bool) :
    (ringSides (diskCode D coins)).length = S03.diskLoops D ∧ (diskCode D coins).perimeter = p := by
  have h := P503.DiskEncoding_of
  have := h.2.2 _ _ (h.1 p D coins).2.1
  exact ⟨this.2.2,this.1⟩

theorem code_prefix {p : ℕ} (D : S03.Disk p) (u v : ℕ → Bool)
    (huv : ∀ i < S03.diskLoops D, u i = v i) : diskCode D u = diskCode D v := by
  have he : Encodes D u = Encodes D v := by
    funext c
    refine propext (and_congr_right fun _ => and_congr_right fun hr => ?_)
    have hl := (P503.DiskEncoding_of.2.2 c ⟨p,D⟩ hr).2.2
    refine forall_congr' fun i => ?_
    rw [huv i (lt_of_lt_of_eq i.isLt hl)]
  unfold diskCode
  rw [he]

/-! ### One segment in a polygon -/

lemma segmentFrom_facts {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (h : segmentFrom F i coins = some T) :
    T.steps.length ≤ segmentBudget F.1 ∧ ∀ u, loops (T.fillingAt u) ≤ loops F := by
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  have hl : S03.diskLoops E = loops F := by
    unfold reroot at hE
    split_ifs at hE with hr
    obtain rfl := Option.some.inj hE
    exact (P503.reroot_stats hr.choose_spec).2.1.symm
  have hc := code_sides E (fun k => coins[k]?.getD false)
  exact ⟨(trace_budget _).trans (by rw [hc.2]),
    fun u => (trace_loops _ u).trans (hc.1.trans hl).le⟩

lemma segmentFrom_congr (F : S08.Filling) (i : ℕ) {c c' : List Bool}
    (h : ∀ k < loops F, (c)[k]?.getD false = (c')[k]?.getD false) :
    segmentFrom F i c = segmentFrom F i c' := by
  unfold segmentFrom
  split_ifs with h0
  · rfl
  cases hE : reroot F.2 i with
  | none => rfl
  | some E =>
    have hl : S03.diskLoops E = loops F := by
      unfold reroot at hE
      split_ifs at hE with hr
      obtain rfl := Option.some.inj hE
      exact (P503.reroot_stats hr.choose_spec).2.1.symm
    simp only [Option.map_some]
    rw [code_prefix E _ (fun k => (c')[k]?.getD false)
      (fun k hk => h k (hl ▸ hk))]

/-! ### Runs in a system of polygons -/

lemma run_some {P : PolygonState} {seed : Option ℕ} {coins : List Bool} {r : HelperRun}
    (h : P.run seed coins = some r) :
    P.polygon r.key = some r.filling ∧ segmentFrom r.filling r.slot coins = some r.trace := by
  simp only [PolygonState.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x,-,F,hF,T,hT,he⟩ := h
  obtain rfl := Option.some.inj he
  exact ⟨hF,hT⟩

def Bounded (n : ℕ) (P : PolygonState) : Prop := ∀ q F, P.polygon q = some F → loops F ≤ n

lemma run_congr {n : ℕ} {P : PolygonState} (hP : Bounded n P) (seed : Option ℕ)
    {c c' : List Bool} (h : ∀ k < n, (c)[k]?.getD false = (c')[k]?.getD false) :
    P.run seed c = P.run seed c' := by
  simp only [PolygonState.run, Option.bind_eq_bind]
  refine Option.bind_congr fun x _ => Option.bind_congr fun F hF => ?_
  rw [segmentFrom_congr F x.2 fun k hk => h k (hk.trans_le (hP _ _ hF))]

lemma after_bounded {n : ℕ} {P : PolygonState} (hP : Bounded n P) (k : ℕ) {seed : Option ℕ}
    {c : List Bool} {r : HelperRun} (h : P.run seed c = some r) : Bounded n (P.after k r) := by
  intro q F hF
  have hr := run_some h
  simp only [PolygonState.after] at hF
  split_ifs at hF with h1 h2
  · obtain rfl := Option.some.inj hF
    exact ((segmentFrom_facts hr.2).2 _).trans (hP _ _ hr.1)
  · exact hP _ _ hF

lemma before_bounded (J : S08.Filling) (seed : ℕ → Option ℕ) (coins : ℕ → List Bool) (k : ℕ) :
    Bounded (loops J) (polygonsBefore J seed coins k) := by
  induction k with
  | zero =>
    intro q F hF
    simp only [polygonsBefore, initialPolygons] at hF
    split_ifs at hF
    obtain rfl := Option.some.inj hF
    exact le_rfl
  | succ k ih =>
    simp only [polygonsBefore]
    cases h : (polygonsBefore J seed coins k).run (seed k) (coins k) with
    | none => exact ih
    | some r => exact after_bounded ih k h

lemma before_congr (J : S08.Filling) (seed : ℕ → Option ℕ) {c c' : ℕ → List Bool} (k : ℕ)
    (h : ∀ i < k, ∀ j < loops J, (c i)[j]?.getD false = (c' i)[j]?.getD false) :
    polygonsBefore J seed c k = polygonsBefore J seed c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    simp only [polygonsBefore]
    rw [hk, run_congr (before_bounded J seed c' k) (seed k) (h k (Nat.lt_succ_self k))]

/-- A run reads only the first `loops J` coins of the tapes `0, ..., k`. -/
theorem helperRun_congr (J : S08.Filling) (seed : ℕ → Option ℕ) {c c' : ℕ → List Bool} (k : ℕ)
    (h : ∀ i ≤ k, ∀ j < loops J, (c i)[j]?.getD false = (c' i)[j]?.getD false) :
    helperRun J seed c k = helperRun J seed c' k := by
  unfold helperRun
  rw [before_congr J seed k fun i hi => h i hi.le]
  exact run_congr (before_bounded J seed c' k) (seed k) (h k le_rfl)

theorem helperRun_budget {J : S08.Filling} {seed : ℕ → Option ℕ} {c : ℕ → List Bool} {k : ℕ}
    {r : HelperRun} (h : helperRun J seed c k = some r) :
    r.trace.steps.length ≤ segmentBudget r.filling.1 :=
  (segmentFrom_facts (run_some h).2).1

/-! ### The main sample -/

lemma main_loops (z : FiniteBalancedSample) (u : ℕ) :
    loops ((balancedTrace z.code).fillingAt u) ≤ S03.diskLoops z.disk.1 :=
  (trace_loops _ u).trans (code_sides _ _).1.le

lemma main_perimeter (z : FiniteBalancedSample) : (balancedTrace z.code).perimeter = z.1 :=
  (code_sides z.disk.1 z.disk.2).2

lemma main_word (z : FiniteBalancedSample) :
    (balancedTrace z.code).steps.map Prod.fst = z.word := trace_word _

/-- The slots which are asked for are functions of the perimeter and of the word. -/
lemma path_congr {T T' : SegmentTrace} (hs : T.steps.map Prod.fst = T'.steps.map Prod.fst) :
    T.path = T'.path := by
  funext t a
  have he : ∀ S : SegmentTrace, S.path t a = (((S.steps.map Prod.fst).take t.toNat).map fun x =>
      if (S08.forgetStep x).1 = (if a = 0 then .left else .right)
      then (S08.forgetStep x).2 else 0).sum := fun S => by
    rw [← List.map_take, List.map_map]; rfl
  rw [he, he, hs]

lemma label_congr {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (hs : T.steps.map Prod.fst = T'.steps.map Prod.fst) :
    T.height = T'.height ∧ T.floor = T'.floor ∧ T.label = T'.label := by
  have h1 := path_congr hs
  have h2 : T.height = T'.height := by funext u; simp only [SegmentTrace.height, h1]
  have h3 : T.floor = T'.floor := by funext u; simp only [SegmentTrace.floor, h1, hp]
  exact ⟨h2,h3,by funext u a; simp only [SegmentTrace.label, h2, h3]⟩

lemma slot_congr {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (hs : T.steps.map Prod.fst = T'.steps.map Prod.fst) : T.apertureSlot = T'.apertureSlot := by
  obtain ⟨h2,h3,-⟩ := label_congr hp hs
  have hl : T.steps.length = T'.steps.length := by simpa using congrArg List.length hs
  funext u H
  have hu : T.steps[u]?.map Prod.fst = T'.steps[u]?.map Prod.fst := by
    simpa only [List.getElem?_map] using congrArg (fun l : List F14.Step => l[u]?) hs
  unfold SegmentTrace.apertureSlot
  rw [hu, h2, h3, hl]

lemma aperture_congr {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (hs : T.steps.map Prod.fst = T'.steps.map Prod.fst) : T.aperture = T'.aperture := by
  obtain ⟨h2,h3,-⟩ := label_congr hp hs
  have hl : T.steps.length = T'.steps.length := by simpa using congrArg List.length hs
  have hi : T.Inside = T'.Inside := by
    funext H u; simp only [SegmentTrace.Inside, h2, h3]
  funext H past u
  unfold SegmentTrace.aperture
  rw [hi, hl]

lemma slot_le {T : SegmentTrace} {u : ℕ} {H : ℤ} {y : ℕ} (h : T.apertureSlot u H = some y) :
    u ≤ T.steps.length := by
  by_contra hu
  rw [not_le] at hu
  have hn : T.steps[u]? = none := List.getElem?_eq_none hu.le
  simp only [SegmentTrace.apertureSlot, hn, Option.map_none] at h
  split_ifs at h with h1
  exact hu.ne' h1.1

end CriticalFK.P574
