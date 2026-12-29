import CriticalFK.P1298Rows
import CriticalFK.P562Scales

/-! P948: on a realized chart the numbers of a block are the macroscopic rows of the axes, up to
the discrepancies of all chunks and a constant, divided by P. The sweep paths agree exactly. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P948
open I01

/-- Discrepancy and constant coefficients of one row. -/
def rowSize (c : FiniteChartCode) (q : SlotRowQuery) : ℝ :=
  (∑ j, |((compiledRow c q).compile.discrepancy (Pi.single j 1) : ℝ)|) +
    |((compiledRow c q).compile.constant : ℝ)|

theorem rowSize_nonneg (c : FiniteChartCode) (q : SlotRowQuery) : 0 ≤ rowSize c q := by
  unfold rowSize; positivity

def blockSize (c : FiniteChartCode) (b : Fin c.blocks) : ℝ :=
  ∑ i : Fin (c.dim b), rowSize c c.rows[b][i]

theorem blockSize_nonneg (c : FiniteChartCode) (b : Fin c.blocks) : 0 ≤ blockSize c b :=
  Finset.sum_nonneg fun _ _ => rowSize_nonneg _ _

/-- The error of all rows at one marked map. -/
def rowError (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  (1 + ∑ i, |((chartCoordinates c.key x P m).e i : ℝ)|) / P

theorem row_close (c : FiniteChartCode) (q : SlotRowQuery) (x : PalmSample) {P : ℝ} (hP : 0 < P)
    (m : MosaicMarks) :
    |((compiledRow c q).eval (chartCoordinates c.key x P m).Y
        (chartCoordinates c.key x P m).e : ℝ) / P - P1298.macroRow c q (finiteScales c x P m)| ≤
      rowSize c q * rowError c x P m := by
  set Y := (chartCoordinates c.key x P m).Y with hY
  set e := (chartCoordinates c.key x P m).e with he
  set r := (compiledRow c q).compile with hr
  have h1 : (compiledRow c q).eval Y e = r.first Y + r.discrepancy e + r.constant :=
    (S12.compile_eval (compiledRow c q) Y e).symm
  have h2 : P1298.macroRow c q (finiteScales c x P m) = (r.first Y : ℝ) / P := by
    rw [P1298.linear_sum r.first Y, P1298.macroRow, S12.IntegerRow.macroscopic]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [finiteScales, l.isLt, dite_true, Fin.eta, mul_div_assoc]
    rfl
  set S := ∑ i, |(e i : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : |(r.discrepancy e : ℝ)| ≤
      (∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) * S := by
    rw [P1298.linear_sum r.discrepancy e]
    push_cast
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |(e j : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)) (abs_nonneg _)
  have h4 : ((compiledRow c q).eval Y e : ℝ) / P - (r.first Y : ℝ) / P =
      ((r.discrepancy e : ℝ) + (r.constant : ℝ)) / P := by
    rw [h1]; push_cast; ring
  rw [h2, h4, abs_div, abs_of_pos hP]
  change _ ≤ ((∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)|) + |(r.constant : ℝ)|) * ((1 + S) / P)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hP.le
  have q1 : 0 ≤ ∑ j, |(r.discrepancy (Pi.single j 1) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have q2 : 0 ≤ |(r.constant : ℝ)| := abs_nonneg _
  have h5 := abs_add_le (r.discrepancy e : ℝ) (r.constant : ℝ)
  nlinarith [mul_nonneg q2 hS0]

theorem rowError_nonneg (c : FiniteChartCode) (x : PalmSample) {P : ℝ} (hP : 0 < P)
    (m : MosaicMarks) : 0 ≤ rowError c x P m := by
  unfold rowError; positivity

theorem block_row_close (c : FiniteChartCode) (b : Fin c.blocks) (i : Fin (c.dim b))
    (x : PalmSample) {P : ℝ} (hP : 0 < P) (m : MosaicMarks) :
    |((compiledRow c c.rows[b][i]).eval (chartCoordinates c.key x P m).Y
        (chartCoordinates c.key x P m).e : ℝ) / P -
          P1298.macroRow c c.rows[b][i] (finiteScales c x P m)| ≤
      blockSize c b * rowError c x P m :=
  (row_close c _ x hP m).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i : Fin (c.dim b) => rowSize c c.rows[b][i])
      (fun _ _ => rowSize_nonneg _ _) (Finset.mem_univ i)) (rowError_nonneg c x hP m))

/-- The paths agree exactly, also in the padding. -/
theorem path_eq (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (x : PalmSample)
    {P : ℝ} (m : MosaicMarks) (hx : c.Realized x P m) :
    (blockParameter (actualBlockAtom c b x P m) P).2 =
      (scaleParameter c b (finiteScales c x P m)).2 := by
  have h := P1298.parameter_path c hc P (rawChartKey c x P m) b
  rwa [P562.KeyScalesExact_of c x P m hc hx] at h

/-- The numbers agree up to the common row error. -/
theorem scalar_close (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (x : PalmSample)
    {P : ℝ} (hP : 0 < P) (m : MosaicMarks) (hx : c.Realized x P m) (k : ℕ) :
    |(blockParameter (actualBlockAtom c b x P m) P).1 k -
      (scaleParameter c b (finiteScales c x P m)).1 k| ≤ blockSize c b * rowError c x P m := by
  have hE : 0 ≤ blockSize c b * rowError c x P m :=
    mul_nonneg (blockSize_nonneg c b) (rowError_nonneg c x hP m)
  rw [P1298.scaleParameter_numbers]
  refine P1298.ListsClose.entry hE
    (l := (List.ofFn fun i => ((actualBlockAtom c b x P m).1.2 i : ℝ) / P) ++
      (List.ofFn fun i => ((actualBlockAtom c b x P m).1.1.1.1 i : ℝ) / F05.peelingTime P) ++
      (List.ofFn fun i => ((actualBlockAtom c b x P m).1.1.2.1 i : ℝ) / P)) ?_ k
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · exact P1298.listsClose_of_get (by simp) fun i h1 h2 => by
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      exact block_row_close c b _ x hP m
  · refine P1298.listsClose_of_get (by simp) fun i h1 h2 => ?_
    have hi : i < (compiledLayout c b).sweeps.length := by simpa using h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hlt := P1298.sweep_lt c hc b _ (List.getElem_mem hi)
    have hl := P562.actualSweep_length c x P m hx ⟨_, hlt⟩
    have e1 : (finiteScales c x P m).2.1 (compiledLayout c b).sweeps[i] =
        ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i]).length : ℝ) /
          F05.peelingTime P := by
      simp only [finiteScales, hlt, dite_true]
      rw [← hl]
    rw [e1]
    change |((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i]).length : ℝ) /
      F05.peelingTime P - _| ≤ _
    rw [sub_self, abs_zero]
    exact hE
  · refine P1298.listsClose_of_get (by simp) fun i h1 h2 => ?_
    have hi : i < (compiledLayout c b).chunks.length := by simpa using h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hm : SlotRowQuery.outer (compiledLayout c b).chunks[i].val ∈ c.rows[b] :=
      (Finset.mem_filter.1 ((P1117.mem_chunks b _).1 (List.getElem_mem hi))).2
    obtain ⟨n, hn, hq⟩ := List.getElem_of_mem hm
    have hq' : c.rows[b][(⟨n,hn⟩ : Fin (c.dim b))] =
      .outer (compiledLayout c b).chunks[i].val := hq
    have h3 := block_row_close c b ⟨n,hn⟩ x hP m
    have h4 := compiledRow_correct c _ (hc.1.2 b ⟨n,hn⟩) x P m hx
    rw [hq'] at h3 h4
    obtain ⟨p, hp, h5⟩ := Option.map_eq_some_iff.mp h4
    rw [← h5] at h3
    have h6 : (actualBlockAtom c b x P m).1.1.2.1 ⟨i,hi⟩ = p.outerCount := by
      change ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0 = _
      rw [hp]; rfl
    rw [h6]
    exact_mod_cast h3

end CriticalFK.P948
