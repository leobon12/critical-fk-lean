import CriticalFK.P1598Class
import CriticalFK.P1598Tree
import CriticalFK.P1598Item
import CriticalFK.P1598Birth
import CriticalFK.P874Central

/-! P1598: coordinates of a chart: ring word, steps and last disk of every caller. The sizes of the callers and
the whole code are functions of the coordinates, for charts of one class. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

theorem central_sum (hx : c.Realized x P m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    (centralRuns x).sum = palmRed x := by
  have A := P865.adm_of hx.1
  obtain ⟨-, h2, h3, -⟩ := P865.central_panel hp
  have e : (centralRuns x).sum = (((List.range (palmBlue x)).map fun k => P1117.fibre (centralPanel x) k).sum) - palmBlue x :=
    P1117.sum_pred _ _ (P1117.central_fibre x)
  have h4 := P1117.fibre_sum (centralPanel x) 0 (palmBlue x)
  simp only [Nat.zero_add, Nat.zero_le, true_and] at h4
  rw [e, ← h4, List.filter_eq_self.2, List.length_finRange, h2]
  · omega
  · intro i _
    obtain ⟨j, hj, ho⟩ := P865.central_full A hp i
    simpa using P865.central_bound A hj ho

theorem root_sizes (G : Good c K P m x) : ([] ∈ callers c → perim x [] 0 = (centralRuns x).length) ∧
    ([0] ∈ callers c → perim x [0] 0 = (centralRuns x).sum) := by
  constructor <;> intro h
  · obtain ⟨d, hd⟩ := G.caller h
    obtain ⟨pair, hp, he⟩ := Option.bind_eq_some_iff.mp hd
    have he : d = freshCaller x.2.1 pair.1 true := (Option.some.inj he).symm
    rw [central_length, ← (P874.central_split x hp).2.1]
    simp [perim, mosaicState, hd, he, freshCaller]
  · obtain ⟨d, hd⟩ := G.caller h
    obtain ⟨pair, hp, he⟩ := Option.bind_eq_some_iff.mp hd
    have he : d = freshCaller x.2.1 pair.2 true := (Option.some.inj he).symm
    rw [central_sum G.real hp, ← (P874.central_split x hp).2.2.1]
    simp [perim, mosaicState, hd, he, freshCaller]

/-- The size of a child is recorded in the step which cuts it off. -/
theorem child_size (G : Good c K P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ l, childStep x b = some l ∧ l < stopStep c x P m b.dropLast ∧ perim x b 0 = (stepAt c x b.dropLast l).1.child := by
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1596.child_exists (n := b.dropLast) (s := u) (by rw [← hu]; exact hd)
  rw [← hu] at h4
  refine ⟨l, h4, P1596.entered_lt (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h4⟩), ?_⟩
  rw [stepAt_eq h5]
  obtain ⟨-, -, h7⟩ := trace_step h5 ⟨0, S03.pointDisk⟩
  change _ = e.step.child
  rw [h7]
  have e1 : perim x b 0 = d.disk.filling.1 := by simp [perim, mosaicState, hd]
  rw [e1, h6]
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split_ifs <;> rfl

abbrev cn (c : FiniteChartCode) : ℕ := (callers c).length
abbrev ad (c : FiniteChartCode) (i : Fin (cn c)) : S12.Address := (callers c)[i]
theorem ad_mem (i : Fin (cn c)) : ad c i ∈ callers c := List.getElem_mem _

abbrev item₀ : Item := (.bridge .left 0, ⟨0, S03.pointDisk⟩)

def restOf (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : S08.Filling :=
  ((mosaicCaller x a).map fun d => (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) false false).rest).getD ⟨0, S03.pointDisk⟩

def coordOf (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : Coord :=
  ((List.range (stopStep c x P m a)).map (stepAt c x a), restOf c x P m a)

def Phi (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : List ℕ × (Fin (cn c) → Coord) :=
  (centralRuns x, fun i => coordOf c x P m (ad c i))

/-- Size of the caller i as a function of the coordinates; the numbers of the steps are those of x. -/
def szOf (c : FiniteChartCode) (x : PalmSample) (R : List ℕ) (o : Fin (cn c) → Coord) (i : Fin (cn c)) : ℕ :=
  if ad c i = [] then R.length else if ad c i = [0] then R.sum else
    if h : (ad c i).dropLast ∈ callers c then
      ((o ⟨(callers c).idxOf (ad c i).dropLast, List.idxOf_lt_length_iff.2 h⟩).1.getD ((childStep x (ad c i)).getD 0) item₀).1.child
    else 0

theorem coord_getD {a : S12.Address} {l : ℕ} (h : l < stopStep c x P m a) : (coordOf c x P m a).1.getD l item₀ = stepAt c x a l := by
  simp [coordOf, List.getD_eq_getElem?_getD, h]

theorem size_eq (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) (i : Fin (cn c)) :
    szOf c x (Phi c P m y).1 (Phi c P m y).2 i = perim y (ad c i) 0 := by
  unfold szOf
  have hi := ad_mem i
  split_ifs with h1 h2 h3
  · rw [h1] at hi ⊢; exact ((root_sizes hy.1).1 hi).symm
  · rw [h2] at hi ⊢; exact ((root_sizes hy.1).2 hi).symm
  · obtain ⟨l, h4, h5, h6⟩ := child_size hy.1 hi h1 h2
    rw [h6, cls_child hx hy hi h1 h2, h4, Option.getD_some]
    have e : (Phi c P m y).2 ⟨(callers c).idxOf (ad c i).dropLast, List.idxOf_lt_length_iff.2 h3⟩ = coordOf c y P m (ad c i).dropLast := by
      simp only [Phi, ad, Fin.getElem_fin, List.getElem_idxOf]
    rw [e, coord_getD h5]
  · exact absurd (P1596.drop_mem hi h1 h2) h3

theorem szOf_congr (R : List ℕ) (o o' : Fin (cn c) → Coord) (i : Fin (cn c))
    (h : ∀ j, (ad c j).length < (ad c i).length → o j = o' j) : szOf c x R o i = szOf c x R o' i := by
  unfold szOf
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [h]
    simp only [ad, Fin.getElem_fin, List.getElem_idxOf, List.length_dropLast]
    have := List.length_pos_of_ne_nil h1
    simp only [ad, Fin.getElem_fin] at this
    omega
  · rfl

/-- **The coordinates determine the code.** -/
theorem phi_injective (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) (h : Phi c P m x = Phi c P m y) :
    chartCode c x P m = chartCode c y P m := by
  have hR : centralRuns x = centralRuns y := congrArg Prod.fst h
  have hsz : ∀ a ∈ callers c, perim x a 0 = perim y a 0 := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    have h1 := size_eq hx hx ⟨n, hn⟩
    have h2 := size_eq hx hy ⟨n, hn⟩
    rw [h] at h1
    exact h1.symm.trans h2
  unfold chartCode
  refine Prod.ext hR (List.map_inj_left.2 fun a ha => ?_)
  obtain ⟨n, hn, hna⟩ := List.getElem_of_mem ha
  have hco : coordOf c x P m a = coordOf c y P m a := by
    have := congrFun (congrArg Prod.snd h) ⟨n, hn⟩
    simp only [Phi, ad, Fin.getElem_fin, hna] at this
    exact this
  obtain ⟨d, hd⟩ := hx.1.caller ha
  obtain ⟨e, he⟩ := hy.1.caller ha
  rw [hd, he, Option.map_some, Option.map_some]
  congr 1
  have e1 := cls_stop hx hy ha
  have e2 := cls_entered hx hy a
  obtain ⟨e3, e4⟩ := cls_birth hx hy ha
  have hst : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) false false).steps =
      (codeOf y.2.1 e (stopStep c y P m a) (entered c y a) false false).steps := by
    refine List.ext_getElem? fun l => ?_
    rw [code_steps hd, code_steps he, ← e1]
    split_ifs with hl
    · have h1 := coord_getD hl
      have h2 := coord_getD (e1 ▸ hl : l < stopStep c y P m a)
      rw [hco, h2] at h1
      unfold stepAt at h1
      rw [List.getElem?_eq_getElem (hl.trans_le (hx.1.stop_le a)),
        List.getElem?_eq_getElem ((e1 ▸ hl : l < stopStep c y P m a).trans_le (hy.1.stop_le a))] at h1 ⊢
      simp only [Option.map_some, Option.getD_some] at h1 ⊢
      rw [h1]
    · rfl
  have hre : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) false false).rest =
      (codeOf y.2.1 e (stopStep c y P m a) (entered c y a) false false).rest := by
    have := congrArg Prod.snd hco
    simp only [coordOf, restOf, hd, he, Option.map_some, Option.getD_some] at this
    exact this
  have hsize : d.disk.filling.1 = e.disk.filling.1 := by
    have h1 := code_size (x := x) (L := 0) (E := []) (s := false) (t := false) hd
    have h2 := code_size (x := y) (L := 0) (E := []) (s := false) (t := false) he
    exact h1.trans ((hsz a ha).trans h2.symm)
  have hsrc : (if (decide ((a,0) ∈ c.key.marks)) = true ∧ d.fresh = true then some d.sourceIndex else none) =
      if (decide ((a,0) ∈ c.key.marks)) = true ∧ e.fresh = true then some e.sourceIndex else none := by
    by_cases hm : (a,0) ∈ c.key.marks
    · obtain ⟨-, D, u, h1⟩ := source_fresh hx.1 hm
      obtain ⟨-, D', u', h1'⟩ := source_fresh hy.1 hm
      have h3 := share_mark (cls_key hx hy) hm
      simp only [birthMarkValue, hd, he, Nat.cast_inj] at h3
      rw [hd] at h1; rw [he] at h1'
      cases h1; cases h1'
      simp only [hm, freshCaller, decide_true, and_self, ite_true] at h3 ⊢
      rw [h3]
    · simp [hm]
  have htgt : (if (decide (readsTarget c a)) = true then (targetIndex x.2.1 d).map fun j =>
      (d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0) else none) =
      if (decide (readsTarget c a)) = true then (targetIndex y.2.1 e).map fun j =>
      (e.originalRim.length, j, ((e.targetAt y.2.1 j).map e.originalRim.idxOf).getD 0) else none := by
    by_cases hr : readsTarget c a
    · simp only [hr, decide_true, ite_true]
      rw [index_eq hd, index_eq he, e4 hr]
      cases hj : targetPoolIndex y a with
      | none => rfl
      | some j =>
        simp only [Option.map_some]
        have h1 := target_value hx.1.real ha hd j
        have h2 := target_value hy.1.real ha he j
        rw [← share_mark (cls_key hx hy) (read_mark hy.1.real hr hj), ← e3, ← h1] at h2
        rw [birth_perim hx.1.real ha hd, birth_perim hy.1.real ha he, e3,
          hsz _ (birth_data hy.1.real ha he).1, Nat.cast_inj.1 h2]
    · simp [hr]
  have key : ∀ {w : PalmSample} {u : FanCaller (ST1.representative w.2.1.1.1)} {L E p q}, codeOf w.2.1 u L E p q =
      ⟨u.disk.filling.1, if p = true ∧ u.fresh = true then some u.sourceIndex else none,
        if q = true then (targetIndex w.2.1 u).map fun j =>
          (u.originalRim.length, j, ((u.targetAt w.2.1 j).map u.originalRim.idxOf).getD 0) else none,
        (codeOf w.2.1 u L E false false).steps, (codeOf w.2.1 u L E false false).rest, E⟩ := rfl
  rw [key, hsize, hsrc, htgt, hst, hre, e2]
  exact key.symm

end CriticalFK.P1598
