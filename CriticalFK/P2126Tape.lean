import CriticalFK.P2126Aim
import CriticalFK.P2126Kind
import CriticalFK.P2126Close
import CriticalFK.P2164Labels
import CriticalFK.P1982

/-! P2126: one chart with new free labels: which labels a disk may take, and that the new chart is again a typical one. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2126
open I01 P564 P1192 P1893 P2164
open P1302 (callers readsTarget setTape targetIndex)

variable {c : FiniteChartCode} {s : ChartScales} {g : S12.Address → EntryFrame} {η ε : ℝ} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
  {S : Finset (S12.Address × ℕ)} {bound : ℕ}

/-- The caller d may take the slot which the seed u selects. -/
def Hits {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (u : ℝ) : Prop := ∃ t, seedSlot d u = some t ∧ t ∈ d.eligible ∧ t ≠ d.active

/-- A seed which is not close to an end of the arc is taken iff it lies in the arc. -/
theorem Close.hits (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) {d} (hd : mosaicCaller x a = some d) {u : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (h1 : 2 * η < |u - (g a).lo|) (h2 : 2 * η < |u - (g a).hi|) : Hits d u ↔ u ∈ Ioo (g a).lo (g a).hi := by
  have hl := h.long a ha
  rw [rimLength_eq hd] at hl
  obtain ⟨hq,q1,-⟩ := seed_place hd hl.1 hu
  obtain ⟨d',e',e1,-,-,-,-,lo,n,h6,h7,h8,h9⟩ := h.data ha
  cases hd.symm.trans e1
  have hN : (0:ℝ) < d.originalRim.length := by exact_mod_cast hl.1
  have f1 : (⌊u * d.originalRim.length⌋₊:ℝ) / d.originalRim.length ≤ u := by
    rw [div_le_iff₀ hN]; exact Nat.floor_le (mul_nonneg hu.1 hN.le)
  have f2 : u < (⌊u * d.originalRim.length⌋₊:ℝ) / d.originalRim.length + η := by
    have h1 := Nat.lt_floor_add_one (u * d.originalRim.length)
    have h3 : u < ((⌊u * d.originalRim.length⌋₊:ℝ) + 1) / d.originalRim.length := by rw [lt_div_iff₀ hN]; exact h1
    rw [add_div] at h3
    linarith [hl.2]
  generalize hqd : ⌊u * d.originalRim.length⌋₊ = q at hq q1 f1 f2
  rw [abs_lt] at h7 h8
  rw [lt_abs] at h1 h2
  have hη := h.small.1
  constructor
  · rintro ⟨t,ht,hel⟩
    cases q1.symm.trans ht
    obtain ⟨k1,k2⟩ := (h9 q hq).1 hel
    have k1' : (lo:ℝ) / d.originalRim.length ≤ q / d.originalRim.length := by gcongr
    have k2' : (q:ℝ) / d.originalRim.length ≤ ((lo + n : ℕ):ℝ) / d.originalRim.length := by gcongr
    constructor
    · rcases h1 with h | h <;> linarith
    · rcases h2 with h | h <;> linarith
  · rintro ⟨i1,i2⟩
    have k1 : (lo:ℝ) / d.originalRim.length < q / d.originalRim.length := by
      rcases h1 with h | h <;> linarith
    have k2 : (q:ℝ) / d.originalRim.length < ((lo + n : ℕ):ℝ) / d.originalRim.length := by
      rcases h2 with h | h <;> linarith
    rw [div_lt_div_iff_of_pos_right hN] at k1 k2
    exact ⟨_,q1,(h9 q hq).2 (by exact_mod_cast k1) (by exact_mod_cast k2)⟩

/-- **A label of the key is no target of a disk which is kept whole.** -/
theorem Close.marked_off (h : Close c s g η ε x P m) (D : Draft c P m x) {a : S12.Address} (ha : a ∈ callers c) (hl : ¬ readsTarget c a) {d}
    (hd : mosaicCaller x a = some d) {k : ℕ} (hk : ((g a).pool,k+1) ∈ c.key.marks) : ¬ Hits d (targetSeed x.2.1.2 d.poolKey k) := by
  rintro ⟨t,ht,hel,-⟩
  obtain ⟨b,hb,hr,h1,h2⟩ := P1598.mark_source h.real hk
  obtain ⟨j,hj,h2⟩ := h2.resolve_left (Nat.succ_ne_zero k)
  obtain rfl : k = j := Nat.succ.inj h2
  obtain ⟨e,he⟩ := P1988.caller_ex D hb
  obtain ⟨e',f,e1,f1,f2,f3,f4,-⟩ := h.data (callers_chart hb)
  cases he.symm.trans e1
  obtain ⟨d',f',e2,f1',f2',f3',f4',-⟩ := h.data (callers_chart ha)
  cases hd.symm.trans e2
  obtain ⟨D1,D2,u,g1,g2,g3⟩ := P1598.birth_data h.real hb he
  change (g a).pool = _ at h1
  rw [← h1] at g1
  cases f1'.symm.trans g1
  have k1 : d.poolKey = e.poolKey := f3'.symm.trans g2.symm
  have k2 : d.originalRim = e.originalRim := f4'.symm.trans g3.symm
  obtain ⟨v,hv,hv'⟩ := P1595.target_eq _ ((P1598.index_eq he).trans hj)
  have k3 : e.targetAt x.2.1 k = some t := by
    change (cyclicSlot e.originalRim.length (targetSeed x.2.1.2 e.poolKey k)).bind _ = _
    unfold seedSlot at ht
    rw [← k1, ← k2]; exact ht
  cases hv.symm.trans k3
  exact P1988.reader_not_loose D ha hl hr he hv' ⟨d,hd,hel⟩

/-- Seeds of the pool of a after the change. -/
theorem relabel_seed (R : Ready c S P m x) (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) {d} (hd : mosaicCaller x a = some d)
    {k : ℕ} (r : S → ℝ) (he : ((g a).pool,k) ∈ S) : targetSeed (newTape x S r) d.poolKey k = r ⟨_,he⟩ := by
  obtain ⟨d',f,e1,f1,f2,f3,f4,-⟩ := h.data ha
  cases hd.symm.trans e1
  rw [← new_at R r ⟨_,he⟩]
  unfold labelKey
  rw [pool_at f1, f3]; rfl

theorem relabel_marked (R : Ready c S P m x) (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) {d} (hd : mosaicCaller x a = some d)
    {k : ℕ} (r : S → ℝ) (hk : ((g a).pool,k+1) ∈ c.key.marks) : targetSeed (newTape x S r) d.poolKey k = targetSeed x.2.1.2 d.poolKey k := by
  refine new_off r fun e he => ?_
  have h3 : d.poolKey = poolAt x e.1.1 := congrArg (fun q : SeedKey => q.2.1) he
  have h4 : k = e.1.2 := congrArg (fun q : SeedKey => q.2.2) he
  obtain ⟨e',hd',h5,-⟩ := R.born _ e.2
  rw [pool_at hd'] at h3
  have h6 := (h.pool_iff ha (R.free _ e.2).1 hd hd' h5).1 h3
  refine (R.free _ e.2).2 ?_
  rw [← h6, ← h4]; exact hk

/-- **The chart with new free labels is typical again.** -/
theorem retaped (U : Usable c bound P m x) (R : Ready c S P m x) {r : S → ℝ} (hr : ∀ e : S, r e ∈ freeSeeds c x e.1.1 e.1.2) (h01 : ∀ e, 0 < r e ∧ r e < 1)
    (hA : ∀ a ∈ callers c, ∀ d, mosaicCaller x a = some d → ∃ k, Hits d (targetSeed (newTape x S r) d.poolKey k)) : Retaped c P m x (newTape x S r) := by
  have T := turn R hr
  have W := P2014.whole_of U.draft U.code
  have S' : P1982.Retape c P m x (newTape x S r) := ⟨W, T.seeds, T.aim⟩
  have hin : ∀ q, 0 < newTape x S r q ∧ newTape x S r q < 1 := fun q => by
    by_cases h : ∃ e : S, q = labelKey x e.1
    · obtain ⟨e,rfl⟩ := h; rw [new_at R]; exact h01 e
    · rw [new_off _ (not_exists.1 h)]; exact U.draft.2.2.2.2.2.2.2 q
  have hB : P1920.Aimed c (setTape x (newTape x S r)) := by
    intro a ha d hd _
    have hd' : mosaicCaller x a = some d := (caller_eq T ha).symm.trans hd
    obtain ⟨k,t,h1,h2⟩ := hA a ha d hd'
    rw [← P1598.index_eq hd]
    unfold targetIndex
    have : ∃ j, ∃ t, d.targetAt (setTape x (newTape x S r)).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨k,t,h1,h2⟩
    rw [dite_eq_left this]; rfl
  obtain ⟨k,⟨⟨M,b⟩,w⟩,t⟩ := x
  exact P1982.retaped_of (M := M) (t := t) (w := (b,w)) S' rfl U.draft hB hin

end CriticalFK.P2126
#print axioms CriticalFK.P2126.retaped
#print axioms CriticalFK.P2126.Close.marked_off
