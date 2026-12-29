import CriticalFK.P2126Pool
import CriticalFK.P2126Frames
import CriticalFK.P1982Tape

/-! P2165: one label which the key does not contain is drawn again. If both samples realize the chart, all callers of the chart and the
numbers of their targets are the same (`callers_same`, `index_same`); so the free seeds of this label are the same (`free_same`), and
the seed of a realized chart is always free (`seed_free`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P2165
open I01 P2126 P1192 P873

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {a n : S12.Address} {k : ℕ} {r : ℝ}

/-- The sample with a new label number k of the pool K. -/
abbrev fresh2 (K : List ℕ) (k : ℕ) (x : PalmSample) (r : ℝ) : PalmSample := P1688.redraw (2,K,k) x r

/-- The entry number j is eligible. -/
def Hit (x : PalmSample) (d : FanCaller (ST1.representative x.2.1.1.1)) (j : ℕ) : Prop :=
  ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active

theorem index_spec {d} (hd : mosaicCaller x n = some d) {i : ℕ} (h : targetPoolIndex x n = some i) :
    Hit x d i ∧ (∀ j < i, ¬ Hit x d j) ∧ d.target x.2.1 = d.targetAt x.2.1 i := by
  unfold targetPoolIndex at h
  rw [hd] at h
  dsimp only at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  refine ⟨Nat.find_spec hex,fun j hj => Nat.find_min hex hj,?_⟩
  unfold FanCaller.target
  exact dite_eq_left hex

/-- The pool of a caller has one birth and one rim. -/
theorem pool_at (hx : c.Realized x P m) (hn : n ∈ P1302.callers c) {d} (hd : mosaicCaller x n = some d) (ha : a ∈ chartCallers c) {e}
    (he : mosaicCaller x a = some e) (hf : e.fresh = true) (hk : d.poolKey = e.poolKey) : poolBirth x n = a ∧ d.originalRim = e.originalRim := by
  obtain ⟨h6,D,b,h7,h8,h9⟩ := P1598.birth_data hx hn hd
  have h1 := birth_unique hx (callers_chart h6) ha h7 he rfl hf (h8.symm.trans hk)
  rw [h1] at h7
  cases h7.symm.trans he
  exact ⟨h1,h9⟩

theorem root_fresh {d} (hd : mosaicCaller x [] = some d) : d.fresh = true := by
  obtain ⟨pair,-,h⟩ := Option.bind_eq_some_iff.mp hd
  obtain rfl := (Option.some.inj h).symm
  rfl

/-- The callers above a birth have other pools. -/
theorem above_other (hx : c.Realized x P m) (ha : a ∈ chartCallers c) {e} (he : mosaicCaller x a = some e) (hf : e.fresh = true) :
    ∀ j < a.length, ∀ d, mosaicCaller x (a.take j) = some d → d.poolKey ≠ e.poolKey := by
  intro j hj d hd hk
  obtain ⟨q,hq,hqa⟩ := ha
  have ha : a ∈ chartCallers c := ⟨q,hq,hqa⟩
  by_cases h0 : a.take j = []
  · rw [h0] at hd
    have := birth_unique hx ⟨q,hq,List.nil_prefix⟩ ha hd he (root_fresh hd) hf hk
    rw [← this] at hj
    simp at hj
  · have hm : a.take j ∈ P1302.callers c :=
      P1596.mem_callers.2 ⟨q,hq,P1596.mem_ancestors.2 ⟨(List.take_prefix _ _).trans hqa,.inl h0⟩⟩
    have h1 := (pool_at hx hm hd ha he hf hk).1
    have h2 := congrArg List.length (P1598.birth_take x (a.take j))
    rw [h1] at h2
    simp only [List.length_take] at h2
    omega

section
variable {K : List ℕ}

theorem sign_same (i : ℕ) : loopSign (fresh2 K k x r).2.1.2 i = loopSign x.2.1.2 i := by
  unfold loopSign
  rw [P1688.seed_keep (x := x) (r := r) (fun h => by simp at h)]

theorem source_same (L : List ℕ) : sourceSeed (fresh2 K k x r).2.1.2 L = sourceSeed x.2.1.2 L :=
  P1688.seed_keep (x := x) (r := r) fun h => by simp at h

/-- The birth itself is kept. -/
theorem birth_same (hx : c.Realized x P m) (ha : a ∈ chartCallers c) {e} (he : mosaicCaller x a = some e) (hf : e.fresh = true) :
    mosaicCaller (fresh2 e.poolKey k x r) a = some e := by
  have h1 := above_other hx ha he hf
  rcases (P964.clear_mosaic a he).shape with ⟨-,D,b,rfl⟩ | ⟨h,-⟩
  · refine (P1688.birth_keep (i := k) (r := r) (by decide : (2 : Fin 6) ≠ 0) he h1).trans (congrArg some ?_)
    exact P1982.fresh_same (k := x.1) (y := x.2.1.1) source_same D b
  · rw [hf] at h; cases h

theorem label_same (d : FanCaller (ST1.representative x.2.1.1.1)) {j : ℕ} (h : d.poolKey ≠ K ∨ j ≠ k) :
    d.targetAt (fresh2 K k x r).2.1 j = d.targetAt x.2.1 j := by
  have h1 : targetSeed (fresh2 K k x r).2.1.2 d.poolKey j = targetSeed x.2.1.2 d.poolKey j :=
    P1688.seed_keep (x := x) (r := r) fun h' => by simp at h'; tauto
  unfold FanCaller.targetAt
  rw [h1]

/-- One step down. -/
theorem step_same {s : ℕ} {d} (hd : mosaicCaller x n = some d) (hn : mosaicCaller (fresh2 K k x r) n = some d)
    (ht : d.target (fresh2 K k x r).2.1 = d.target x.2.1) : mosaicCaller (fresh2 K k x r) (child n s) = mosaicCaller x (child n s) := by
  have h1 : callerTrace (fresh2 K k x r).2.1 d = callerTrace x.2.1 d := P1982.callerTrace_same (k := x.1) (y := x.2.1.1) sign_same ht
  have h2 : detachedCaller (fresh2 K k x r).2.1 d = detachedCaller x.2.1 d :=
    funext fun e => P1982.detached_same (k := x.1) (y := x.2.1.1) source_same d e
  rw [mosaicCaller_child, mosaicCaller_child, hn, hd]
  refine (P1982.descend_one (fresh2 K k x r) d s).trans (Eq.trans ?_ (P1982.descend_one x d s).symm)
  exact congrArg₂ (fun (tr : List (PeelEvent (ST1.representative x.2.1.1.1))) f => P1982.down (·.step) (palmBlue x) tr f s) h1 h2
end

variable (hx : c.Realized x P m) (ha : a ∈ chartCallers c) {e : FanCaller (ST1.representative x.2.1.1.1)} (he : mosaicCaller x a = some e)
  (hf : e.fresh = true) (hk : (a,k+1) ∉ c.key.marks) (hy : c.Realized (fresh2 e.poolKey k x r) P m)
include hx ha he hf hk hy

/-- A caller which is kept, and whose target the chart reads, has the same target. -/
theorem target_same (hr : P1302.readsTarget c n) {d} (hd : mosaicCaller x n = some d) (hn : mosaicCaller (fresh2 e.poolKey k x r) n = some d) :
    targetPoolIndex (fresh2 e.poolKey k x r) n = targetPoolIndex x n ∧ d.target (fresh2 e.poolKey k x r).2.1 = d.target x.2.1 := by
  obtain ⟨i,hi⟩ := P1920.index_some hx hr
  obtain ⟨i',hi'⟩ := P1920.index_some hy hr
  obtain ⟨p1,p2,p3⟩ := index_spec hd hi
  obtain ⟨q1,q2,q3⟩ := index_spec (x := fresh2 e.poolKey k x r) hn hi'
  have hm := P1920.reads_mem hr
  have he' := birth_same (k := k) (r := r) hx ha he hf
  have n1 : d.poolKey ≠ e.poolKey ∨ i ≠ k := by
    by_cases h : d.poolKey = e.poolKey
    · refine .inr ?_
      rintro rfl
      have := P1598.read_mark hx hr hi
      rw [(pool_at hx hm hd ha he hf h).1] at this
      exact hk this
    · exact .inl h
  have n2 : d.poolKey ≠ e.poolKey ∨ i' ≠ k := by
    by_cases h : d.poolKey = e.poolKey
    · refine .inr ?_
      rintro rfl
      have := P1598.read_mark hy hr hi'
      rw [(pool_at hy hm hn ha he' hf h).1] at this
      exact hk this
    · exact .inl h
  have e1 := label_same (x := x) (r := r) d n1
  have e2 := label_same (x := x) (r := r) d n2
  have g1 : Hit (fresh2 e.poolKey k x r) d i := by
    obtain ⟨t,h1,h2⟩ := p1; exact ⟨t,e1.trans h1,h2⟩
  have g2 : Hit x d i' := by
    obtain ⟨t,h1,h2⟩ := q1; exact ⟨t,e2.symm.trans h1,h2⟩
  obtain rfl : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd g1 (q2 i h)
    · exact h
    · exact absurd g2 (p2 i' h)
  exact ⟨hi'.trans hi.symm,q3.trans (e1.trans p3.symm)⟩

/-- **All callers of the chart are kept.** -/
theorem callers_same (hS : Started c) (N : ℕ) : ∀ n ∈ chartCallers c, n.length = N →
    mosaicCaller (fresh2 e.poolKey k x r) n = mosaicCaller x n := by
  induction N with
  | zero =>
    intro n _ hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
      congrArg some (P1982.fresh_same (k := x.1) (y := x.2.1.1) source_same pair.1 true))
  | succ N ih =>
    intro n hn hN
    rcases P1311.address_cases n with rfl | rfl | ⟨b,s,rfl⟩
    · simp at hN
    · exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
        congrArg some (P1982.fresh_same (k := x.1) (y := x.2.1.1) source_same pair.2 true))
    · obtain ⟨t1,t2⟩ := P1311.child_take b s
      obtain ⟨q,hq,hqb⟩ := hn
      have hbp : b <+: child b s := by
        have := List.take_prefix b.length (child b s); rwa [t2] at this
      have hb : b ∈ chartCallers c := ⟨q,hq,hbp.trans hqb⟩
      have hbn := ih b hb (by omega)
      have hsw : Swept c b := by
        rcases hS b hb with h | ⟨-,h⟩
        · exact h
        exfalso
        have hl := hqb.length_le
        rcases h q hq (hbp.trans hqb) with rfl | ⟨t,u,rfl⟩ | ⟨rfl,l,hl'⟩
        · change (child b s).length ≤ b.length at hl; omega
        · change (child b s).length ≤ 0 at hl; omega
        · rw [hl'] at hqb
          obtain ⟨l',hl'⟩ := hqb
          simp [child] at hl'
      cases hd : mosaicCaller x b with
      | none => rw [mosaicCaller_child, mosaicCaller_child, hbn, hd]; rfl
      | some d =>
        rw [hd] at hbn
        exact step_same hd hbn (target_same hx ha he hf hk hy hsw.reads hd hbn).2

theorem index_same (hS : Started c) (hr : Swept c n) : targetPoolIndex (fresh2 e.poolKey k x r) n = targetPoolIndex x n := by
  obtain ⟨i,hi⟩ := P1920.index_some hx hr.reads
  cases hd : mosaicCaller x n with
  | none => unfold targetPoolIndex at hi; rw [hd] at hi; cases hi
  | some d => exact (target_same hx ha he hf hk hy hr.reads hd ((callers_same hx ha he hf hk hy hS _ n hr.chart rfl).trans hd)).1

/-- **The free seeds do not read the seed.** -/
theorem free_same (hS : Started c) : freeSeeds c (fresh2 e.poolKey k x r) a k = freeSeeds c x a k := by
  have hb : ∀ t, Barred c (fresh2 e.poolKey k x r) e k t ↔ Barred c x e k t := by
    intro t
    refine exists_congr fun b => exists_congr fun u => and_congr_right fun hu => ?_
    have h1 := callers_same hx ha he hf hk hy hS _ b (Swept.chart ⟨u,hu⟩) rfl
    have h2 := index_same (n := b) hx ha he hf hk hy hS ⟨u,hu⟩
    rw [h1, h2]
    exact Iff.rfl
  have he' := birth_same (k := k) (r := r) hx ha he hf
  have e1 : freeSeeds c (fresh2 e.poolKey k x r) a k = {u | ∀ t, seedSlot e u = some t → ¬ Barred c (fresh2 e.poolKey k x r) e k t} := by
    unfold freeSeeds; rw [he']; rfl
  have e2 : freeSeeds c x a k = {u | ∀ t, seedSlot e u = some t → ¬ Barred c x e k t} := by
    unfold freeSeeds; rw [he]
  rw [e1, e2]
  simp only [hb]

omit hk hy in
/-- **The seed of a realized chart is free.** -/
theorem seed_free : x.2.1.2 (2,e.poolKey,k) ∈ freeSeeds c x a k := by
  unfold freeSeeds
  rw [he]
  rintro t ht ⟨b,u,hu,d,hd,hdk,i,hi,hki,h1,h2⟩
  have hr : Swept c b := ⟨u,hu⟩
  refine (index_spec hd hi).2.1 k hki ⟨t,?_,h1,h2⟩
  have h3 := (pool_at hx (P1920.reads_mem hr.reads) hd ha he hf hdk).2
  unfold FanCaller.targetAt
  rw [h3, hdk]
  exact ht

end CriticalFK.P2165
