import CriticalFK.P2126Frames

/-! P2126: number of the target in the limit, and the free seeds in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal symmDiff
namespace CriticalFK.P2126
open I01 P564 P1192

/-- The free seeds of label k of the pool b in the limit are the complement of this set. -/
def holes (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (b : S12.Address) (k : ℕ) : Set ℝ :=
  ⋃ a ∈ {a | Swept c a ∧ (g a).pool = b ∧ k < aim c s g a}, Ioo (g a).lo (g a).hi

/-- One finite sample with all states and all labels of the key close to their limits; ε is the distance of the labels of the key from the
ends of the arcs. -/
structure Close (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (η ε : ℝ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  small : 0 < η ∧ 2 * η < ε
  real : c.Realized x P m
  near : ∀ a ∈ chartCallers c, ∃ d, mosaicCaller x a = some d ∧ PointNear η P x (d,d.disk.boundary.rotate d.sourceIndex) (g a)
  pools : ∀ a ∈ chartCallers c, (g a).pool ∈ chartCallers c
  long : ∀ a ∈ chartCallers c, 0 < rimLength x a ∧ 1 / (rimLength x a : ℝ) < η
  labels : ∀ a ∈ chartCallers c, ∀ k, (a,k+1) ∈ c.key.marks → |poolLabel x a k - place c s g a k| < η
  margin : ∀ a ∈ chartCallers c, ∀ k, ((g a).pool,k+1) ∈ c.key.marks →
    ε ≤ |poolLabel x (g a).pool k - (g a).lo| ∧ ε ≤ |poolLabel x (g a).pool k - (g a).hi|

variable {c : FiniteChartCode} {s : ChartScales} {g : S12.Address → EntryFrame} {η ε : ℝ} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The caller a, the birth of its pool, and the eligible slots. -/
theorem Close.data (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) :
    ∃ d e, mosaicCaller x a = some d ∧ mosaicCaller x (g a).pool = some e ∧ e.fresh = true ∧ e.poolKey = d.poolKey ∧ e.originalRim = d.originalRim ∧
      ∃ lo n : ℕ, lo + n ≤ d.originalRim.length ∧ |(lo : ℝ) / d.originalRim.length - (g a).lo| < η ∧
        |((lo + n : ℕ) : ℝ) / d.originalRim.length - (g a).hi| < η ∧
        ∀ i (hi : i < d.originalRim.length), (d.originalRim[i] ∈ d.eligible ∧ d.originalRim[i] ≠ d.active → lo ≤ i ∧ i < lo + n) ∧
          (lo < i → i < lo + n → d.originalRim[i] ∈ d.eligible ∧ d.originalRim[i] ≠ d.active) := by
  obtain ⟨d,hd,hn⟩ := h.near a ha
  obtain ⟨e,h1,h2,h3,h4⟩ := hn.2.2.2.1
  exact ⟨d,e,hd,h1,h2,h3,h4,eligible_interval hd hn⟩

/-- A caller has the pool of the birth b iff its limit frame says so. -/
theorem Close.pool_iff (h : Close c s g η ε x P m) {a b : S12.Address} (ha : a ∈ chartCallers c) (hb : b ∈ chartCallers c) {d e}
    (hd : mosaicCaller x a = some d) (he : mosaicCaller x b = some e) (hf : e.fresh = true) : d.poolKey = e.poolKey ↔ (g a).pool = b := by
  obtain ⟨d',e',h1,h2,h3,h4,-⟩ := h.data ha
  cases hd.symm.trans h1
  constructor
  · exact fun hk => birth_unique h.real (h.pools a ha) hb h2 he h3 hf (h4.trans hk)
  · rintro rfl
    cases he.symm.trans h2
    exact h4.symm

theorem spot_lt {N : ℕ} (h0 : 0 < N) (u : ℝ) : P1311.spot N u < N := by
  unfold P1311.spot cyclicSlot
  simp only [h0, dite_true, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ h0

/-- Label number k of a caller is a slot of its rim, whose place is the label of the pool. -/
theorem Close.label (h : Close c s g η ε x P m) {a : S12.Address} (ha : a ∈ chartCallers c) {d} (hd : mosaicCaller x a = some d) (k : ℕ) :
    ∃ q, ∃ hq : q < d.originalRim.length, d.targetAt x.2.1 k = some d.originalRim[q] ∧ poolLabel x (g a).pool k = (q : ℝ) / d.originalRim.length := by
  obtain ⟨d',e,h1,h2,h3,h4,h5,-⟩ := h.data ha
  cases hd.symm.trans h1
  have h0 : 0 < d.originalRim.length := by
    have := (h.long a ha).1
    rwa [rimLength_eq hd] at this
  refine ⟨_,spot_lt h0 (targetSeed x.2.1.2 d.poolKey k),?_,?_⟩
  · unfold FanCaller.targetAt P1311.spot cyclicSlot
    simp only [h0, dite_true, Option.map_some, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
    exact List.getElem?_eq_getElem _
  · rw [pool_label h2, h4]
    have : rimPlace e (seedSlot e (targetSeed x.2.1.2 d.poolKey k)) = rimPlace d (seedSlot d (targetSeed x.2.1.2 d.poolKey k)) := by
      have gen : ∀ r, r = d.originalRim → ((((cyclicSlot r.length (targetSeed x.2.1.2 d.poolKey k)).bind fun i => r[(i:ℕ)]?).map
          fun t => (r.idxOf t : ℝ) / r.length).getD 0) = ((((cyclicSlot d.originalRim.length (targetSeed x.2.1.2 d.poolKey k)).bind
          fun i => d.originalRim[(i:ℕ)]?).map fun t => (d.originalRim.idxOf t : ℝ) / d.originalRim.length).getD 0) := by
        rintro _ rfl; rfl
      exact gen _ h5
    rw [this]
    have hs : seedSlot d (targetSeed x.2.1.2 d.poolKey k) = some (d.originalRim[P1311.spot d.originalRim.length (targetSeed x.2.1.2 d.poolKey k)]'(spot_lt h0 _)) := by
      unfold seedSlot P1311.spot cyclicSlot
      simp only [h0, dite_true, Option.map_some, Option.getD_some, Option.bind_some]
      exact List.getElem?_eq_getElem _
    rw [hs]
    simp [rimPlace, (P964.clear_mosaic a hd).nodup.idxOf_getElem]

/-- **The number of the target** is the first label of the key inside of the limit arc. -/
theorem Close.index (h : Close c s g η ε x P m) {a : S12.Address} (ha : Swept c a) : targetPoolIndex x a = some (aim c s g a) := by
  have hac := ha.chart
  obtain ⟨d,e,hd,he,hf,hk,hr,lo,n,h1,h2,h3,h4⟩ := h.data hac
  obtain ⟨i0,hi0⟩ := P1920.index_some h.real ha.reads
  have hN : (0:ℝ) < d.originalRim.length := by
    have := (h.long a hac).1
    rw [rimLength_eq hd] at this
    exact_mod_cast this
  -- the mark of the target belongs to the pool
  have hmark : ((g a).pool,i0+1) ∈ c.key.marks := by
    have h5 := P1598.read_mark h.real ha.reads hi0
    obtain ⟨h6,D,b,h7,h8,-⟩ := P1598.birth_data h.real (P1920.reads_mem ha.reads) hd
    rwa [birth_unique h.real (callers_chart h6) (h.pools a hac) h7 he rfl hf (h8.symm.trans hk.symm)] at h5
  have hη := h.small.1
  have hε := h.small.2
  -- a label of the key is eligible iff its limit lies in the arc
  have key : ∀ i, ((g a).pool,i+1) ∈ c.key.marks → ((∃ t, d.targetAt x.2.1 i = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) ↔
      place c s g (g a).pool i ∈ Ioo (g a).lo (g a).hi) := by
    intro i hi
    obtain ⟨q,hq,q1,q2⟩ := h.label hac hd i
    obtain ⟨m1,m2⟩ := h.margin a hac i hi
    have l1 := h.labels _ (h.pools a hac) i hi
    rw [abs_lt] at l1 h2 h3
    set v := poolLabel x (g a).pool i
    constructor
    · rintro ⟨t,ht,ht1,ht2⟩
      cases q1.symm.trans ht
      obtain ⟨k1,k2⟩ := (h4 q hq).1 ⟨ht1,ht2⟩
      have k1' : (lo:ℝ) / d.originalRim.length ≤ v := by rw [q2]; gcongr
      have k2' : v ≤ ((lo + n : ℕ):ℝ) / d.originalRim.length := by rw [q2]; gcongr
      have m1' : ε ≤ v - (g a).lo := by rcases le_abs.1 m1 with h | h <;> linarith
      have m2' : ε ≤ (g a).hi - v := by rcases le_abs.1 m2 with h | h <;> linarith
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨p1,p2⟩
      have m1' : ε ≤ v - (g a).lo := by rcases le_abs.1 m1 with h | h <;> linarith
      have m2' : ε ≤ (g a).hi - v := by rcases le_abs.1 m2 with h | h <;> linarith
      have k1 : (lo:ℝ) / d.originalRim.length < q / d.originalRim.length := by rw [← q2]; linarith
      have k2 : (q:ℝ) / d.originalRim.length < ((lo + n : ℕ):ℝ) / d.originalRim.length := by rw [← q2]; linarith
      rw [div_lt_div_iff_of_pos_right hN] at k1 k2
      exact ⟨_,q1,(h4 q hq).2 (by exact_mod_cast k1) (by exact_mod_cast k2)⟩
  unfold targetPoolIndex at hi0 ⊢
  rw [hd] at hi0 ⊢
  dsimp only at hi0 ⊢
  split_ifs at hi0 ⊢ with hex
  have hfind : Nat.find hex = i0 := Option.some.inj hi0
  rw [hfind]
  have hs : i0 ∈ {i | ((g a).pool,i+1) ∈ c.key.marks ∧ place c s g (g a).pool i ∈ Ioo (g a).lo (g a).hi} :=
    ⟨hmark,(key i0 hmark).1 (hfind ▸ Nat.find_spec hex)⟩
  refine congrArg some (le_antisymm ?_ (Nat.sInf_le hs))
  refine le_csInf ⟨_,hs⟩ fun i hi => ?_
  rw [← hfind]
  exact Nat.find_min' hex ((key i hi.1).2 hi.2)

/-- **The free seeds** differ from their limit only close to the ends of the arcs. -/
theorem Close.seeds (h : Close c s g η ε x P m) {b : S12.Address} (hb : b ∈ chartCallers c) {e} (he : mosaicCaller x b = some e)
    (hf : e.fresh = true) (k : ℕ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hd : u ∈ freeSeeds c x b k ∆ (holes c s g b k)ᶜ) :
    ∃ a, Swept c a ∧ (|u - (g a).lo| ≤ 2 * η ∨ |u - (g a).hi| ≤ 2 * η) := by
  have h0 : 0 < e.originalRim.length := by
    have := (h.long b hb).1
    rwa [rimLength_eq he] at this
  obtain ⟨hq,q1,-⟩ := seed_place he h0 hu
  set q := ⌊u * e.originalRim.length⌋₊ with hqdef
  have hN : (0:ℝ) < e.originalRim.length := by exact_mod_cast h0
  have f1 : (q:ℝ) / e.originalRim.length ≤ u := by
    rw [div_le_iff₀ hN]; exact Nat.floor_le (mul_nonneg hu.1 hN.le)
  have f2 : u < (q:ℝ) / e.originalRim.length + η := by
    have h1 := Nat.lt_floor_add_one (u * e.originalRim.length)
    have h2 := (h.long b hb).2
    rw [rimLength_eq he] at h2
    have h3 : u < ((q:ℝ) + 1) / e.originalRim.length := by rw [lt_div_iff₀ hN]; exact h1
    rw [add_div] at h3
    linarith
  -- one caller
  have one : ∀ a, Swept c a → (g a).pool = b → ∀ d, mosaicCaller x a = some d →
      (e.originalRim[q] ∈ d.eligible ∧ e.originalRim[q] ≠ d.active ↔ u ∈ Ioo (g a).lo (g a).hi) ∨
        |u - (g a).lo| ≤ 2 * η ∨ |u - (g a).hi| ≤ 2 * η := by
    intro a ha hab d hd
    obtain ⟨d',e',h1,h2,h3,h4,h5,lo,n,h6,h7,h8,h9⟩ := h.data ha.chart
    cases hd.symm.trans h1
    rw [hab] at h2
    cases he.symm.trans h2
    have hq' : q < d.originalRim.length := h5 ▸ hq
    have eq : e.originalRim[q] = d.originalRim[q] := by simp only [h5]
    rw [eq]
    rw [← h5] at h7 h8 
    rw [abs_lt] at h7 h8
    by_contra hno
    simp only [not_or, not_le, lt_abs] at hno
    obtain ⟨n1,n2,n3⟩ := hno
    refine n1 ⟨fun hel => ?_,fun hin => ?_⟩
    · obtain ⟨k1,k2⟩ := (h9 q hq').1 hel
      have k1' : (lo:ℝ) / e.originalRim.length ≤ q / e.originalRim.length := by gcongr
      have k2' : (q:ℝ) / e.originalRim.length ≤ ((lo + n : ℕ):ℝ) / e.originalRim.length := by gcongr
      constructor
      · rcases n2 with n2 | n2 <;> linarith [h.small.1]
      · rcases n3 with n3 | n3 <;> linarith [h.small.1]
    · obtain ⟨i1,i2⟩ := hin
      have k1 : (lo:ℝ) / e.originalRim.length < q / e.originalRim.length := by
        rcases n2 with n2 | n2 <;> linarith [h.small.1]
      have k2 : (q:ℝ) / e.originalRim.length < ((lo + n : ℕ):ℝ) / e.originalRim.length := by
        rcases n3 with n3 | n3 <;> linarith [h.small.1]
      rw [div_lt_div_iff_of_pos_right hN] at k1 k2
      exact (h9 q hq').2 (by exact_mod_cast k1) (by exact_mod_cast k2)
  by_contra hno
  push Not at hno
  have good : ∀ a, Swept c a → (g a).pool = b → ∀ d, mosaicCaller x a = some d →
      (e.originalRim[q] ∈ d.eligible ∧ e.originalRim[q] ≠ d.active ↔ u ∈ Ioo (g a).lo (g a).hi) := fun a ha hab d hd =>
    (one a ha hab d hd).resolve_right fun h1 => h1.elim (fun h2 => absurd h2 (not_le.2 (hno a ha).1)) fun h2 => absurd h2 (not_le.2 (hno a ha).2)
  have hfree : u ∈ freeSeeds c x b k ↔ ¬ Barred c x e k e.originalRim[q] := by
    simp only [freeSeeds, he, mem_ofPred_eq, q1, Option.some.injEq, forall_eq']
    exact Iff.rfl
  have hsame : Barred c x e k e.originalRim[q] ↔ u ∈ holes c s g b k := by
    simp only [holes, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨a,w,hw,d,hd,hk,i,hi,hki,hel⟩
      have ha : Swept c a := ⟨w,hw⟩
      have hab := (h.pool_iff ha.chart hb hd he hf).1 hk
      rw [h.index ha] at hi
      cases hi
      exact ⟨a,⟨ha,hab,hki⟩,(good a ha hab d hd).1 hel⟩
    · rintro ⟨a,⟨ha,hab,hki⟩,hin⟩
      obtain ⟨d,hd,-⟩ := h.near a ha.chart
      obtain ⟨w,hw⟩ := ha
      exact ⟨a,w,hw,d,hd,(h.pool_iff (Swept.chart ⟨w,hw⟩) hb hd he hf).2 hab,_,h.index ⟨w,hw⟩,hki,(good a ⟨w,hw⟩ hab d hd).2 hin⟩
  rw [mem_symmDiff, mem_compl_iff, hfree, hsame] at hd
  tauto

#print axioms Close.seeds
end CriticalFK.P2126
