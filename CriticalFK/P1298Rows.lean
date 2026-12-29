import CriticalFK.P1298Words

/-! The block parameters are the macroscopic readings of the scales, up to discrepancies of
smaller order. All statements are deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1298
open I01

/-- Reading a list outside its length gives zero. -/
def entry (l : List ℝ) (i : ℕ) : ℝ := l[i]?.getD 0

def ListsClose (E : ℝ) (l l' : List ℝ) : Prop := List.Forall₂ (fun x y => |x - y| ≤ E) l l'

theorem ListsClose.entry {E : ℝ} (hE : 0 ≤ E) {l l' : List ℝ} (h : ListsClose E l l') :
    ∀ i, |entry l i - entry l' i| ≤ E := by
  induction h with
  | nil => intro i; simpa [P1298.entry] using hE
  | cons h _ ih =>
    intro i
    cases i with
    | zero => simpa [P1298.entry] using h
    | succ i => simpa [P1298.entry] using ih i

theorem listsClose_of_get {E : ℝ} {l l' : List ℝ} (h : l.length = l'.length)
    (h' : ∀ i (h1 : i < l.length) (h2 : i < l'.length), |l[i] - l'[i]| ≤ E) : ListsClose E l l' :=
  List.forall₂_iff_get.2 ⟨h, fun i h1 h2 => by simpa using h' i h1 h2⟩

/-- Lists of fixed length with continuous entries. -/
def ContList {S : Type*} [TopologicalSpace S] (L : S → List ℝ) : Prop :=
  (∃ n, ∀ s, (L s).length = n) ∧ ∀ i, Continuous fun s => entry (L s) i

theorem ContList.append {S : Type*} [TopologicalSpace S] {L L' : S → List ℝ}
    (h : ContList L) (h' : ContList L') : ContList fun s => L s ++ L' s := by
  obtain ⟨⟨n, hn⟩, hc⟩ := h
  obtain ⟨⟨n', hn'⟩, hc'⟩ := h'
  refine ⟨⟨n + n', fun s => by simp [hn, hn']⟩, fun i => ?_⟩
  by_cases hi : i < n
  · refine (hc i).congr fun s => ?_
    simp only [entry]; rw [List.getElem?_append_left (by rw [hn]; exact hi)]
  · refine (hc' (i - n)).congr fun s => ?_
    simp only [entry]; rw [List.getElem?_append_right (by rw [hn]; omega), hn]

theorem ContList.of_map {S T : Type*} [TopologicalSpace S] (l : List T) (g : T → S → ℝ)
    (hg : ∀ t, Continuous (g t)) : ContList fun s => l.map fun t => g t s := by
  refine ⟨⟨l.length, fun s => by simp⟩, fun i => ?_⟩
  cases h : l[i]? with
  | none => simp only [entry, List.getElem?_map, h, Option.map_none, Option.getD_none]
            exact continuous_const
  | some t => simp only [entry, List.getElem?_map, h, Option.map_some, Option.getD_some]
              exact hg t

/-- Macroscopic value of one compiled row. -/
def macroRow (c : FiniteChartCode) (q : SlotRowQuery) (s : ChartScales) : ℝ :=
  (compiledRow c q).compile.macroscopic (fun l => s.1 l)

theorem macroRow_continuous (c : FiniteChartCode) (q : SlotRowQuery) :
    Continuous (macroRow c q) := by
  unfold macroRow S12.IntegerRow.macroscopic
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i.val).comp continuous_fst)

/-- The three lists of numbers in S_b. -/
def numbers (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartScales) : List ℝ :=
  (List.finRange (c.dim b)).map (fun i => macroRow c c.rows[b][i] s) ++
  (compiledLayout c b).sweeps.map (fun i => s.2.1 i) ++
  (compiledLayout c b).chunks.map (fun j => macroRow c (.outer j.val) s)

theorem scaleParameter_numbers (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartScales) :
    (scaleParameter c b s).1 = entry (numbers c b s) := by
  funext i
  have h : ∀ l : List (Fin c.key.schema.chunks),
      (do let a ← l; pure (a : ℕ) : List ℕ) = l.map (fun a => a.val) := by
    intro l; exact (List.map_eq_flatMap).symm
  simp only [scaleParameter, entry, numbers, List.ofFn_eq_map, h, List.map_map]
  rfl

theorem numbers_cont (c : FiniteChartCode) (b : Fin c.blocks) : ContList (numbers c b) := by
  have h1 := ContList.of_map (List.finRange (c.dim b)) (fun i => macroRow c c.rows[b][i])
    fun i => macroRow_continuous c _
  have h2 := ContList.of_map (compiledLayout c b).sweeps (fun i (s : ChartScales) => s.2.1 i)
    fun i => (continuous_apply i).comp continuous_snd.fst
  have h3 := ContList.of_map (compiledLayout c b).chunks (fun j => macroRow c (.outer j.val))
    fun i => macroRow_continuous c _
  exact (h1.append h2).append h3

/-- S_b is a continuous function of S. -/
theorem scaleParameter_continuous (c : FiniteChartCode) (b : Fin c.blocks) :
    Continuous (scaleParameter c b) := by
  refine Continuous.prodMk (f := fun s => (scaleParameter c b s).1)
    (g := fun s => (scaleParameter c b s).2) ?_ ?_
  · simp only [scaleParameter_numbers]
    exact continuous_pi fun i => (numbers_cont c b).2 i
  · refine continuous_pi fun k => ?_
    cases h : (compiledLayout c b).sweeps[k]? with
    | none =>
      have e : ∀ s, (scaleParameter c b s).2 k = stepWordPath 0 [] := fun s => by
        simp only [scaleParameter, h]
      simp only [e]; exact continuous_const
    | some i =>
      have e : ∀ s, (scaleParameter c b s).2 k = s.2.2 i := fun s => by
        simp only [scaleParameter, h]
      simp only [e]; exact (continuous_apply i).comp continuous_snd.snd

/-- Total size of the discrepancy and constant coefficients of all rows. -/
def rowConst (c : FiniteChartCode) : ℝ := ∑ b : Fin c.blocks, ∑ i : Fin (c.dim b),
  ((∑ j, |((compiledRow c c.rows[b][i]).compile.discrepancy (Pi.single j 1) : ℝ)|) +
    |((compiledRow c c.rows[b][i]).compile.constant : ℝ)|)

theorem rowConst_nonneg (c : FiniteChartCode) : 0 ≤ rowConst c := by
  unfold rowConst; positivity

/-- Size of the nuisance discrepancies at the perimeter scale. -/
def nuisanceSize (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) : ℝ :=
  ∑ j, |(n.1 j : ℝ)| / P

theorem linear_sum {n : ℕ} (φ : F07.IntVec n →ₗ[ℤ] ℤ) (y : F07.IntVec n) :
    φ y = ∑ j, φ (Pi.single j 1) * y j := by
  have h : y = ∑ a, y a • (Pi.single a 1 : F07.IntVec n) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem localDiscrepancy_le (c : FiniteChartCode) (a : BlockAtoms c) (b : Fin c.blocks)
    (j : Fin c.key.schema.chunks) :
    |(localDiscrepancy (compiledLayout c b) (a b).1.1 j : ℝ)| ≤
      ∑ i, |(rawDiscrepancy (a b).1.1 i : ℝ)| := by
  unfold localDiscrepancy
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- One completed row, at the perimeter scale. -/
theorem row_close (c : FiniteChartCode) (P : ℝ) (hP : 0 < P) (k : RawChartKey c)
    (hk : k.2.2.1 ∈ completionFiber c k.1 k.2.1) (b : Fin c.blocks) (i : Fin (c.dim b)) :
    |((k.1 b).1.2 i : ℝ) / P - (compiledRow c c.rows[b][i]).compile.macroscopic
      (fun l => (keyScales c P k).1 l)| ≤
        rowConst c * (nuisanceSize c P k.2 + discrepancySize c P k.1 + 1 / P) := by
  set r := (compiledRow c c.rows[b][i]).compile with hr
  let d : F07.IntVec c.key.schema.chunks :=
    fun j => k.2.1 j + ∑ b, localDiscrepancy (compiledLayout c b) (k.1 b).1.1 j
  have h1 : (k.1 b).1.2 i = r.first k.2.2.1 + r.discrepancy d + r.constant := by
    rw [← hk b]
    exact (S12.compile_eval (compiledRow c c.rows[b][i]) k.2.2.1 d).symm
  have h2 : r.macroscopic (fun l => (keyScales c P k).1 l) = (r.first k.2.2.1 : ℝ) / P := by
    rw [linear_sum r.first k.2.2.1, S12.IntegerRow.macroscopic]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [keyScales, l.isLt, dite_true, Fin.eta, mul_div_assoc]
  set T := nuisanceSize c P k.2 + discrepancySize c P k.1 with hT
  have hN0 : 0 ≤ nuisanceSize c P k.2 := by unfold nuisanceSize; positivity
  have hD0 := discrepancySize_nonneg c P k.1
  have h3 : ∀ j, |(d j : ℝ)| / P ≤ T := by
    intro j
    have e1 : |(d j : ℝ)| ≤ |(k.2.1 j : ℝ)| +
        ∑ b, ∑ i, |(rawDiscrepancy (k.1 b).1.1 i : ℝ)| := by
      simp only [d]; push_cast
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => ?_)))
      exact localDiscrepancy_le c k.1 b j
    have e2 : |(k.2.1 j : ℝ)| / P ≤ nuisanceSize c P k.2 :=
      Finset.single_le_sum (f := fun j => |(k.2.1 j : ℝ)| / P) (fun j _ => by positivity)
        (Finset.mem_univ j)
    have e3 : (∑ b, ∑ i, |(rawDiscrepancy (k.1 b).1.1 i : ℝ)|) / P = discrepancySize c P k.1 := by
      simp only [discrepancySize, abs_of_pos hP, Finset.sum_div]
    calc _ ≤ (|(k.2.1 j : ℝ)| + ∑ b, ∑ i, |(rawDiscrepancy (k.1 b).1.1 i : ℝ)|) / P := by gcongr
      _ = |(k.2.1 j : ℝ)| / P + discrepancySize c P k.1 := by rw [add_div, e3]
      _ ≤ T := add_le_add e2 le_rfl
  have h4 : |(r.discrepancy d : ℝ)| / P ≤ (∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) * T := by
    rw [linear_sum r.discrepancy d]
    push_cast
    rw [Finset.sum_mul]
    calc _ ≤ (∑ j, |(r.discrepancy (Pi.single j 1) : ℝ) * (d j : ℝ)|) / P := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)| * (|(d j : ℝ)| / P) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, mul_div_assoc]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h3 j) (abs_nonneg _)
  have h5 : (∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) + |(r.constant : ℝ)| ≤ rowConst c := by
    let g : (b : Fin c.blocks) → Fin (c.dim b) → ℝ := fun b i =>
      (∑ j, |((compiledRow c c.rows[b][i]).compile.discrepancy (Pi.single j 1) : ℝ)|) +
        |((compiledRow c c.rows[b][i]).compile.constant : ℝ)|
    have g0 : ∀ b i, 0 ≤ g b i := fun b i => by simp only [g]; positivity
    exact (Finset.single_le_sum (f := g b) (fun i _ => g0 b i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun b => ∑ i, g b i)
        (fun b _ => Finset.sum_nonneg fun i _ => g0 b i) (Finset.mem_univ b))
  have h6 : ((k.1 b).1.2 i : ℝ) / P - (r.first k.2.2.1 : ℝ) / P =
      (r.discrepancy d : ℝ) / P + (r.constant : ℝ) / P := by
    rw [h1]; push_cast; ring
  rw [h2, h6]
  have hT0 : 0 ≤ T := add_nonneg hN0 hD0
  have hP1 : 0 ≤ 1 / P := by positivity
  calc _ ≤ |(r.discrepancy d : ℝ)| / P + |(r.constant : ℝ)| / P := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_div, abs_of_pos hP]
    _ ≤ (∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) * T + |(r.constant : ℝ)| * (1/P) := by
        rw [mul_one_div]; exact add_le_add h4 le_rfl
    _ ≤ ((∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) + |(r.constant : ℝ)|) * (T + 1/P) := by
        have q1 : 0 ≤ ∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)| := by positivity
        have q2 : 0 ≤ |(r.constant : ℝ)| := abs_nonneg _
        nlinarith [mul_nonneg q1 hP1, mul_nonneg q2 hT0]
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

/-- A step path with constant values does not depend on its clock. -/
theorem stepPath_const (t t' : NNReal) (x x' : ℕ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
    (h : ∀ k, x k = v) (h' : ∀ k, x' k = v) :
    GMCTilings.stepPath t x = GMCTilings.stepPath t' x' := by
  have e : ∀ (t : NNReal) (x : ℕ → EuclideanSpace ℝ (Fin 2)), (∀ k, x k = v) →
      (GMCTilings.stepPath t x).1 = fun _ => v := by
    intro t x h
    funext u
    unfold GMCTilings.stepPath
    split_ifs
    · exact h _
    · exact h 0
  have h1 := (e t x h).trans (e t' x' h').symm
  revert h1
  generalize GMCTilings.stepPath t x = p
  generalize GMCTilings.stepPath t' x' = p'
  intro h1
  cases p; cases p'; cases h1; rfl

/-- The path part is exact. -/
theorem parameter_path (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (k : RawChartKey c)
    (b : Fin c.blocks) :
    (blockParameter (k.1 b) P).2 = (scaleParameter c b (keyScales c P k)).2 := by
  funext s
  change blockSweepPath (k.1 b) P s = _
  by_cases hs : s < (compiledLayout c b).sweeps.length
  · have h1 : (compiledLayout c b).sweeps[s]? = some (compiledLayout c b).sweeps[s] :=
      List.getElem?_eq_getElem hs
    have h2 : (scaleParameter c b (keyScales c P k)).2 s =
        stepWordPath P (keyWord c k (compiledLayout c b).sweeps[s]) := by
      simp only [scaleParameter, h1]; rfl
    rw [h2, keyWord_retained c hc k b s hs]
    simp only [blockSweepPath, hs, dite_true]
    rfl
  · have h1 : (compiledLayout c b).sweeps[s]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hs)
    have h2 : (scaleParameter c b (keyScales c P k)).2 s = stepWordPath 0 [] := by
      simp only [scaleParameter, h1]
    rw [h2]
    simp only [blockSweepPath, hs, dite_false]
    exact stepPath_const _ _ _ _ 0 (fun k => by ext i; fin_cases i <;> simp)
      (fun k => by ext i; fin_cases i <;> simp)

/-- The numbers of S_b, up to small discrepancies. -/
theorem parameter_close (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 0 < P)
    (k : RawChartKey c) (ha : k.1 ∈ supported c)
    (hk : k.2.2.1 ∈ completionFiber c k.1 k.2.1) (b : Fin c.blocks) (i : ℕ) :
    |(blockParameter (k.1 b) P).1 i - (scaleParameter c b (keyScales c P k)).1 i| ≤
      rowConst c * (nuisanceSize c P k.2 + discrepancySize c P k.1 + 1 / P) := by
  have hE : 0 ≤ rowConst c * (nuisanceSize c P k.2 + discrepancySize c P k.1 + 1 / P) := by
    have := rowConst_nonneg c
    have := discrepancySize_nonneg c P k.1
    have : 0 ≤ nuisanceSize c P k.2 := by unfold nuisanceSize; positivity
    positivity
  rw [scaleParameter_numbers]
  refine ListsClose.entry hE (l := (List.ofFn fun i => ((k.1 b).1.2 i : ℝ) / P) ++
    (List.ofFn fun i => ((k.1 b).1.1.1.1 i : ℝ) / F05.peelingTime P) ++
    (List.ofFn fun i => ((k.1 b).1.1.2.1 i : ℝ) / P)) ?_ i
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · exact listsClose_of_get (by simp) fun i h1 h2 => by
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      exact row_close c P hP k hk b _
  · refine listsClose_of_get (by simp) fun i h1 h2 => ?_
    have hi : i < (compiledLayout c b).sweeps.length := by simpa using h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hm := List.getElem_mem hi
    simp only [keyScales, sweep_lt c hc b _ hm, ite_true, keyWord_retained c hc k b i hi,
      List.length_ofFn, sub_self, abs_zero]
    exact hE
  · refine listsClose_of_get (by simp) fun i h1 h2 => ?_
    have hi : i < (compiledLayout c b).chunks.length := by simpa using h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hm : SlotRowQuery.outer (compiledLayout c b).chunks[i].val ∈ c.rows[b] :=
      (Finset.mem_filter.1 ((P1117.mem_chunks b _).1 (List.getElem_mem hi))).2
    obtain ⟨n, hn, hq⟩ := List.getElem_of_mem hm
    have hq' : c.rows[b][(⟨n,hn⟩ : Fin (c.dim b))] =
      .outer (compiledLayout c b).chunks[i].val := hq
    have h3 := row_close c P hP k hk b ⟨n,hn⟩
    rw [hq'] at h3
    have hnd : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
    have h4 := (ha b).2 ⟨n,hn⟩ ((k.1 b).1.1.2.1 ⟨i,hi⟩ : ℤ) (by
      change localRetainedRow (compiledLayout c b) (k.1 b).1.1
        (c.rows[b][(⟨n,hn⟩ : Fin (c.dim b))]).kind = _
      rw [hq']
      simp only [SlotRowQuery.kind, localRetainedRow]
      have hf : (List.finRange (compiledLayout c b).chunks.length).find?
          (fun t => (compiledLayout c b).chunks[t].val = (compiledLayout c b).chunks[i].val) =
            some ⟨i,hi⟩ := by
        cases h : (List.finRange (compiledLayout c b).chunks.length).find?
          (fun t => (compiledLayout c b).chunks[t].val = (compiledLayout c b).chunks[i].val) with
        | none =>
          have := List.find?_eq_none.1 h ⟨i,hi⟩ (List.mem_finRange _)
          simp at this
        | some t =>
          have ht := List.find?_some h
          simp only [decide_eq_true_eq] at ht
          have := hnd.getElem_inj_iff.1 (Fin.ext ht)
          exact congrArg some (Fin.ext this)
      rw [hf]; rfl)
    rw [h4] at h3
    exact_mod_cast h3

end CriticalFK.P1298
