import CriticalFK.P2092Word

/-! P2092: the words, runs and terminal disks which are written into the twin, read from one key. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1751 (requests)
open P1752 (outerOf)

variable {c : FiniteChartCode} {P : ℝ} {k : RawChartKey c}

abbrev Item := F14.Step × S08.Filling

/-! Retained pieces belong to one block. -/

abbrev SwIx (c : FiniteChartCode) := Σ b : Fin c.blocks, Fin (compiledLayout c b).sweeps.length
abbrev ChIx (c : FiniteChartCode) := Σ b : Fin c.blocks, Fin (compiledLayout c b).chunks.length
abbrev TeIx (c : FiniteChartCode) := Σ b : Fin c.blocks, Fin (compiledLayout c b).terminals.length

theorem sw_uniq (hc : c.Separable) {p p' : SwIx c} (h : (compiledLayout c p.1).sweeps[p.2] = (compiledLayout c p'.1).sweeps[p'.2]) : p = p' := by
  obtain ⟨b, i⟩ := p; obtain ⟨b', i'⟩ := p'
  dsimp only at h
  obtain rfl := P1298.sweep_owner c hc (List.getElem_mem i.isLt) (show (compiledLayout c b).sweeps[i] ∈ (compiledLayout c b').sweeps from h ▸ List.getElem_mem i'.isLt)
  exact congrArg _ (List.nodup_iff_injective_getElem.1 (List.nodup_dedup _) h)

theorem ch_uniq (hc : c.Separable) {p p' : ChIx c} (h : (compiledLayout c p.1).chunks[p.2].val = (compiledLayout c p'.1).chunks[p'.2].val) : p = p' := by
  obtain ⟨b, i⟩ := p; obtain ⟨b', i'⟩ := p'
  dsimp only at h
  have h : (compiledLayout c b).chunks[i] = (compiledLayout c b').chunks[i'] := Fin.ext h
  obtain rfl := P1117.chunk_owner hc ((P1117.mem_chunks b _).1 (List.getElem_mem i.isLt))
    ((P1117.mem_chunks b' _).1 (show (compiledLayout c b).chunks[i] ∈ (compiledLayout c b').chunks from h ▸ List.getElem_mem i'.isLt))
  exact congrArg _ (List.nodup_iff_injective_getElem.1 ((List.nodup_finRange _).filter _) h)

theorem te_uniq (hc : c.Separable) {p p' : TeIx c} (h : (compiledLayout c p.1).terminals[p.2] = (compiledLayout c p'.1).terminals[p'.2]) : p = p' := by
  obtain ⟨b, i⟩ := p; obtain ⟨b', i'⟩ := p'
  dsimp only at h
  obtain rfl := hc.2.2.1.2 b b' _ (mem_terminal (List.getElem_mem i.isLt))
    (mem_terminal (show (compiledLayout c b).terminals[i] ∈ (compiledLayout c b').terminals from h ▸ List.getElem_mem i'.isLt))
  exact congrArg _ (List.nodup_iff_injective_getElem.1 (List.nodup_dedup _) h)

/-- A ring step of a retained sweep has outer edges. -/
theorem key_real (hP : 1 < P) (hk : completedReferenceLaw c P {k} ≠ 0) (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) (q)
    {s runs} (h : ((k.1 b).1.1.1.2 i q).2.1 = .face s runs) : 0 < runs.length := by
  have hb : referenceBlockLaw c b P {k.1 b} ≠ 0 := by
    rw [P562.completedReference_atom] at hk
    exact Finset.prod_ne_zero_iff.1 (mul_ne_zero_iff.1 hk).2 b (Finset.mem_univ b)
  have hr := mul_ne_zero_iff.1 (block_stages hP b _ hb).1
  have h3 := (mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hr.1 i (Finset.mem_univ i))).2
  have h4 := (mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h3 q (Finset.mem_univ q))).2
  by_contra hn
  refine h4 ?_
  unfold stepDecorationMass
  split_ifs
  · rw [h]
    simp only [S08.markedWeight]
    rw [ite_eq_right hn]; simp
  · rfl

/-- The step e with its disk e.2 is a possible step of the twin at the scale P. -/
structure Fair (P : ℝ) (e : Item) : Prop where
  child : e.2.1 = e.1.child
  real : ∀ s runs, e.1 = .face s runs → 0 < runs.length
  even : ∀ s runs, e.1 = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- The word of sweep number n in the twin. -/
def sweepWord (k : RawChartKey c) (n : ℕ) : List Item :=
  if h : ∃ p : SwIx c, (compiledLayout c p.1).sweeps[p.2] = n then List.ofFn fun q => ((k.1 h.choose.1).1.1.1.2 h.choose.2 q).2
  else (keyWord c k n).map fun z => (stepOf z, fill (stepOf z).child)

theorem sweep_kept (hc : c.Separable) (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) :
    sweepWord k (compiledLayout c b).sweeps[i] = List.ofFn fun q => ((k.1 b).1.1.1.2 i q).2 := by
  have h : ∃ p : SwIx c, (compiledLayout c p.1).sweeps[p.2] = (compiledLayout c b).sweeps[i] := ⟨⟨b, i⟩, rfl⟩
  have h1 : h.choose = ⟨b, i⟩ := sw_uniq hc h.choose_spec
  rw [sweepWord, dite_eq_left h, h1]

theorem sweep_forget (hc : c.Separable) (hs : Sound c k) (n : ℕ) : (sweepWord k n).map (fun e => S08.forgetStep e.1) = keyWord c k n := by
  by_cases h : ∃ p : SwIx c, (compiledLayout c p.1).sweeps[p.2] = n
  · obtain ⟨⟨b, i⟩, rfl⟩ := h
    rw [sweep_kept hc b i, show keyWord c k (compiledLayout c b).sweeps[i] = _ from hs.word b i, List.map_ofFn]
    exact congrArg List.ofFn (funext fun q => (hs.deco b i q).1)
  · rw [sweepWord, dite_eq_right h, List.map_map]
    refine (List.map_congr_left fun z _ => ?_).trans (List.map_id _)
    exact forget_step z

theorem sweep_fair (hc : c.Separable) (hs : Sound c k) (hP : 1 < P) (hk : KeyFine c P k) (n : ℕ) : ∀ e ∈ sweepWord k n, Fair P e := by
  intro e he
  by_cases h : ∃ p : SwIx c, (compiledLayout c p.1).sweeps[p.2] = n
  · obtain ⟨⟨b, i⟩, rfl⟩ := h
    rw [sweep_kept hc b i] at he
    obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).1 he
    exact ⟨(hs.deco b i q).2, fun s runs h => key_real hP hk.1 b i q h, fun s runs h => hk.2.2 b i q s runs h⟩
  · rw [sweepWord, dite_eq_right h] at he
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 he
    refine ⟨fill_one _, fun s runs h => (step_face h).1, fun s runs h => ?_⟩
    rw [(step_face h).2, sub_self, abs_zero]; positivity

/-- The runs of the slice number n: those of the key; for a free slice any with the numbers of the key. -/
def sliceRuns (k : RawChartKey c) (n : ℕ) : List ℕ :=
  if h : ∃ p : ChIx c, (compiledLayout c p.1).chunks[p.2].val = n then (k.1 h.choose.1).1.1.2.2 h.choose.2
  else (val c k (.outer n) + dsc c k n).toNat :: List.replicate ((val c k (.outer n)).toNat - 1) 0

theorem slice_kept (hc : c.Separable) (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length) :
    sliceRuns k (compiledLayout c b).chunks[i].val = (k.1 b).1.1.2.2 i := by
  have h : ∃ p : ChIx c, (compiledLayout c p.1).chunks[p.2].val = (compiledLayout c b).chunks[i].val := ⟨⟨b, i⟩, rfl⟩
  have h1 : h.choose = ⟨b, i⟩ := ch_uniq hc h.choose_spec
  rw [sliceRuns, dite_eq_left h, h1]

theorem slice_nums (hc : c.Separable) (hs : Sound c k) {n : ℕ} (h1 : 1 ≤ val c k (.outer n)) (h2 : 0 ≤ val c k (.outer n) + dsc c k n) :
    ((sliceRuns k n).length : ℤ) = val c k (.outer n) ∧ ((sliceRuns k n).sum : ℤ) = val c k (.outer n) + dsc c k n := by
  by_cases h : ∃ p : ChIx c, (compiledLayout c p.1).chunks[p.2].val = n
  · obtain ⟨⟨b, i⟩, h⟩ := h
    have h : n = (compiledLayout c b).chunks[i].val := h.symm
    obtain ⟨g1, g2⟩ := hs.runs b i
    have g3 := (hs.outer b i).1
    rw [h]
    rw [slice_kept hc b i, g1, g3, g2, dsc, dite_eq_left (compiledLayout c b).chunks[i].isLt]
    exact ⟨rfl, rfl⟩
  · rw [sliceRuns, dite_eq_right h]
    constructor
    · rw [List.length_cons, List.length_replicate]; omega
    · rw [List.sum_cons, List.sum_replicate, smul_zero, add_zero]; omega

/-- The terminal disk of the caller a, if it is retained. -/
def Held (c : FiniteChartCode) (a : S12.Address) (p : TeIx c) : Prop := ∃ t, (requests c)[(compiledLayout c p.1).terminals[p.2]]? = some (.terminal a t)
def restOf (k : RawChartKey c) (a : S12.Address) : S08.Filling :=
  if h : ∃ p : TeIx c, Held c a p then (k.1 h.choose.1).2 h.choose.2 else ⟨0, S03.pointDisk⟩

theorem rest_held (hc : c.Separable) (hu : ∀ (i j : ℕ) (a : S12.Address) (t u : MosaicTime), (requests c)[i]? = some (MosaicRequest.terminal a t) → (requests c)[j]? = some (MosaicRequest.terminal a u) → i = j)
    {a : S12.Address} {p : TeIx c} (h : Held c a p) : restOf k a = (k.1 p.1).2 p.2 := by
  have h' : ∃ p : TeIx c, Held c a p := ⟨p, h⟩
  have h1 : h'.choose = p := by
    obtain ⟨t, h2⟩ := h'.choose_spec
    obtain ⟨u, h3⟩ := h
    exact te_uniq hc (hu _ _ _ _ _ h2 h3)
  rw [restOf, dite_eq_left h', h1]

end CriticalFK.P2092
