import CriticalFK.P1302Numer
import CriticalFK.P1117Final
import CriticalFK.P1598Walk

/-! P1598: the envelope as a product over all sweeps, all ring slices and all terminals. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

theorem prod_owned {α β M : Type*} [CommMonoid M] [Fintype β] (U : Finset α) (l : β → List α) (hn : ∀ b, (l b).Nodup)
    (hd : ∀ b b' j, j ∈ l b → j ∈ l b' → b = b') (hU : ∀ b, ∀ j ∈ l b, j ∈ U) (F : α → M) :
    ∏ b, ∏ i : Fin (l b).length, F (l b)[i] = ∏ j ∈ U, if ∃ b, j ∈ l b then F j else 1 := by
  have h1 : ∀ b, ∏ i : Fin (l b).length, F (l b)[i] = ∏ j ∈ (l b).toFinset, F j := by
    intro b
    rw [List.prod_toFinset _ (hn b), ← List.prod_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (l b) F
  have h2 : U.filter (fun j => ∃ b, j ∈ l b) = Finset.univ.biUnion fun b => (l b).toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => h.2, fun ⟨b, h⟩ => ⟨hU b j h, b, h⟩⟩
  rw [← Finset.prod_filter, h2, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun b _ => h1 b
  · intro b _ b' _ hb
    exact Finset.disjoint_left.2 fun j h h' => hb (hd b b' j (List.mem_toFinset.1 h) (List.mem_toFinset.1 h'))

def mk (z : Item) : ℝ≥0∞ := mark z * atom z

def move (z : Item) : ℝ≥0∞ := ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (S08.forgetStep z.1))

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def evItem (e : PeelEvent (ST1.representative x.2.1.1.1)) : Item := (e.step, e.child.filling)

def sweepItems (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : List Item :=
  (((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i).map (·.events)).getD []).map evItem

def sweepVal (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ℝ≥0∞ :=
  if c.sweepRetained i then ((sweepItems c x P m i).map mk).prod else ((sweepItems c x P m i).map move).prod

def chunkVal (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (j : Fin c.key.schema.chunks) : ℝ≥0∞ :=
  if c.chunkRetained j then ((actualChunkRuns x P c.key.requests m j).map S13.geometricRunMass).prod else 1

def diskMass (D : S08.Filling) : ℝ≥0∞ := S13.terminalAtomMass (some D.1) D

def termDisk (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : S08.Filling :=
  (((finiteMosaicPieces x P c.key.requests m)[i]?).bind (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩

def termKept (c : FiniteChartCode) (i : ℕ) : Prop := ∃ b, i ∈ (compiledLayout c b).terminals

def termVal (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ℝ≥0∞ :=
  if termKept c i then diskMass (termDisk c x P m i) else 1

theorem word_weight {z : Item} (h : P1116.Good z) : move z * stepDecorationMass (S08.forgetStep z.1) z = mk z := by
  have h1 : move z ≠ 0 := (P1116.move_pos h.2).ne'
  unfold stepDecorationMass mk mark atom
  rw [ite_eq_left rfl, ← mul_assoc]
  congr 1
  exact ENNReal.mul_div_cancel h1 ENNReal.ofReal_ne_top

theorem mem_sweepItems {i : ℕ} {z : Item} (h : z ∈ sweepItems c x P m i) : P1116.Good z := by
  unfold sweepItems at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i with
  | none => simp [hp] at he
  | some p =>
    simp only [hp, Option.map_some, Option.getD_some] at he
    obtain ⟨-, j, a, t, u, -, h2⟩ := P1118.sweep_piece hp
    rw [h2] at he
    exact P1116.mosaicTrace_good x a e (List.mem_of_mem_drop (List.mem_of_mem_take he))

theorem actual_items (i : ℕ) : actualSweep x P c.key.requests m i =
    (sweepItems c x P m i).map fun z => (S08.forgetStep z.1, z) := by
  unfold actualSweep sweepItems
  rw [List.map_map]; rfl

theorem fin_prod_eq {α : Type*} (l : List α) (F : α → ℝ≥0∞) : ∏ k : Fin l.length, F l[k] = (l.map F).prod := by
  rw [← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map l F)

theorem chunk_count (j : ℕ) : (actualChunkRuns x P c.key.requests m j).length =
    ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 := by
  unfold actualChunkRuns
  split <;> rename_i h <;> simp [h]

/-- **The words of the envelope**, without blocks. -/
theorem env_words (hc : c.Separable) (ht : P1118.TerminalsOnce c) (hx : c.Realized x P m) :
    (∏ b, blockWords ((rawChartKey c x P m).1 b)) * nuisanceWords (rawChartKey c x P m).2 =
      (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) * (∏ j, chunkVal c x P m j) *
        ∏ i ∈ Finset.range (mosaicRequests c.key.requests).length, termVal c x P m i := by
  have h1 : ∀ b, blockWords ((rawChartKey c x P m).1 b) =
      (∏ i : Fin (compiledLayout c b).sweeps.length, ((sweepItems c x P m (compiledLayout c b).sweeps[i]).map mk).prod) *
      (∏ i : Fin (compiledLayout c b).chunks.length,
        ((actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[i]).map S13.geometricRunMass).prod) *
      ∏ i : Fin (compiledLayout c b).terminals.length, diskMass (termDisk c x P m (compiledLayout c b).terminals[i]) := by
    intro b
    unfold blockWords
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← fin_prod_eq]
      have hl : (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i]).length =
          (sweepItems c x P m (compiledLayout c b).sweeps[i]).length := by rw [actual_items, List.length_map]
      refine Fintype.prod_equiv (finCongr hl) _ _ fun k => ?_
      have e : (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k] =
          (S08.forgetStep (sweepItems c x P m (compiledLayout c b).sweeps[i])[finCongr hl k].1,
            (sweepItems c x P m (compiledLayout c b).sweeps[i])[finCongr hl k]) := by
        simp only [actual_items, Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
      change ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde
        (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k].1) *
        stepDecorationMass (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k].1
        (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k].2 = _
      rw [e]
      exact word_weight (mem_sweepItems (List.getElem_mem _))
    · refine Finset.prod_congr rfl fun i _ => ?_
      change S13.chunkMass (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0)
        (actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[i].val) = _
      rw [S13.chunkMass, ite_eq_left]
      exact chunk_count _
  have h2 : nuisanceWords (rawChartKey c x P m).2 =
      ∏ i ∈ Finset.range c.key.schema.sweeps, if c.sweepRetained i then 1 else ((sweepItems c x P m i).map move).prod := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => if c.sweepRetained i then (1:ℝ≥0∞) else ((sweepItems c x P m i).map move).prod)]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · simp only [rawChartKey, h, ite_false, P1297.rawWordWeight, actual_items, List.map_map]
      rfl
  simp only [h1, Finset.prod_mul_distrib]
  rw [prod_owned (Finset.range c.key.schema.sweeps) (fun b => (compiledLayout c b).sweeps) (fun b => (P1118.layout_nodup c b).1)
      (fun b b' j h h' => P1118.sweep_owner hc (P1118.layout_sweep h) (P1118.layout_sweep h'))
      (fun b j h => Finset.mem_range.2 (P1116.layout_sweep_lt hx b h)) (fun i => ((sweepItems c x P m i).map mk).prod),
    prod_owned Finset.univ (fun b => (compiledLayout c b).chunks) (fun b => (List.nodup_finRange _).filter _)
      (fun b b' j h h' => P1117.chunk_owner hc ((P1117.mem_chunks b j).1 h) ((P1117.mem_chunks b' j).1 h'))
      (fun _ _ _ => Finset.mem_univ _) (fun j => ((actualChunkRuns x P c.key.requests m j).map S13.geometricRunMass).prod),
    prod_owned (Finset.range (mosaicRequests c.key.requests).length) (fun b => (compiledLayout c b).terminals)
      (fun b => (P1118.layout_nodup c b).2) (fun b b' j h h' => ht b b' j (P1118.layout_terminal h) (P1118.layout_terminal h'))
      (fun b j h => ?_) (fun i => diskMass (termDisk c x P m i)), h2]
  · have h3 : (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) =
        (∏ j ∈ Finset.range c.key.schema.sweeps, if ∃ b, j ∈ (compiledLayout c b).sweeps then
          ((sweepItems c x P m j).map mk).prod else 1) *
        ∏ i ∈ Finset.range c.key.schema.sweeps, if c.sweepRetained i then 1 else ((sweepItems c x P m i).map move).prod := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold sweepVal
      by_cases h : c.sweepRetained i
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (show ∃ b, i ∈ (compiledLayout c b).sweeps from h), mul_one]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ ∃ b, i ∈ (compiledLayout c b).sweeps from h), one_mul]
    rw [h3]
    have h4 : (∏ j, chunkVal c x P m j) = ∏ j, if ∃ b, j ∈ (compiledLayout c b).chunks then
        ((actualChunkRuns x P c.key.requests m j).map S13.geometricRunMass).prod else 1 :=
      Finset.prod_congr rfl fun j _ => by unfold chunkVal FiniteChartCode.chunkRetained; congr
    have h5 : ∀ i, termVal c x P m i = if ∃ b, i ∈ (compiledLayout c b).terminals then
        diskMass (termDisk c x P m i) else 1 :=
      fun i => by unfold termVal termKept; congr
    simp only [h4, h5]
    ring_nf
  · have h6 := (P1118.terminal_group hx (P1118.layout_terminal h)).2
    rw [Finset.mem_range]
    by_contra hn
    unfold retainedTerminal at h6
    simp [List.getElem?_eq_none (not_lt.1 hn)] at h6

end CriticalFK.P1598
