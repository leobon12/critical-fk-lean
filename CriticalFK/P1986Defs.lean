import CriticalFK.P1986Comb
import CriticalFK.P1986Path
import CriticalFK.P1893Parts
import CriticalFK.P1960Read
import CriticalFK.P1189Key
import CriticalFK.P1921Shape

/-! P1986. A run: charts of one kind whose keys tend to a typical scale. The integers of the keys, with inner numbers in the place of the
outer ones for a set of slices, satisfy no integer relation in the limit. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- The chart with its own code. -/
theorem whole' (h : Draft c P m x) : H22.Whole (codeAt c P m x) P m x := ⟨⟨h.1, rfl⟩, h.2.2.1⟩
theorem real' (h : Draft c P m x) : (codeAt c P m x).Realized x P m := (whole' h).1
theorem st' (h : Draft c P m x) : P1921.St (codeAt c P m x) P m x := P1921.st_of (whole' h)
theorem adm' (h : Draft c P m x) : P865.Adm x P (requests c) m := P865.adm_of h.1

/-! The discrepancies, without a statement on the code. -/

theorem chunk_discrepancy (hx : finiteMosaicAdmissible x P c.key.requests m) (j : Fin c.key.schema.chunks) :
    ((actualChunkRuns x P c.key.requests m j).sum : ℤ) -
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 : ℕ) = (chartCoordinates c.key x P m).e j := by
  obtain ⟨p, hp⟩ := P1117.chunk_exists (x := x) (P := P) (m := m) c.key.requests j
  obtain ⟨hm, hr⟩ := P1117.chunk_mem hp
  have hv := hx.2.1 p hm
  obtain ⟨i, r, rfl⟩ := P1117.mem_pieces hm
  have hr' : r.isChunk = true := by simpa only [P562.readMosaicPiece_request] using hr
  have h1 := P1117.chunk_runs hr' hv
  have h2 : actualChunkRuns x P c.key.requests m j = P1117.pieceRuns (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
    unfold actualChunkRuns
    rw [hp]; rfl
  have h3 : (chartCoordinates c.key x P m).e j =
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.innerCount)).getD 0 : ℕ) -
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 : ℕ) := by
    change ((Option.map _ _).getD 0 : ℤ) - ((Option.map _ _).getD 0 : ℤ) = _
    rw [hp]; rfl
  rw [h2, h3, hp]
  simp only [Option.map_some, Option.getD_some, h1]

theorem local_discrepancy (hx : finiteMosaicAdmissible x P c.key.requests m) (b : Fin c.blocks) (j : Fin c.key.schema.chunks) :
    localDiscrepancy (compiledLayout c b) (actualBlockAtom c b x P m).1.1 j =
      if j ∈ c.localChunks b then (chartCoordinates c.key x P m).e j else 0 := by
  have h1 : localDiscrepancy (compiledLayout c b) (actualBlockAtom c b x P m).1.1 j =
      ∑ i : Fin (compiledLayout c b).chunks.length,
        (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0) ((compiledLayout c b).chunks[i]) := by
    unfold localDiscrepancy
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    refine if_congr Iff.rfl ?_ rfl
    exact chunk_discrepancy hx _
  have hn : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  have h2 := List.sum_toFinset (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0) hn
  rw [h1]
  refine (Fin.sum_univ_fun_getElem (compiledLayout c b).chunks
    (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0)).trans ?_
  rw [← h2, Finset.sum_ite_eq']
  simp only [List.mem_toFinset, P1117.mem_chunks]

theorem key_discrepancy (hc : c.Separable) (hx : finiteMosaicAdmissible x P c.key.requests m) (j : Fin c.key.schema.chunks) :
    keyDiscrepancy c (rawChartKey c x P m) j = (chartCoordinates c.key x P m).e j := by
  simp only [keyDiscrepancy, rawChartKey, local_discrepancy hx]
  by_cases hj : c.chunkRetained j
  · obtain ⟨a, ha⟩ := id hj
    rw [P1117.mem_chunks] at ha
    rw [ite_eq_left hj, zero_add, Finset.sum_eq_single a, ite_eq_left ha]
    · intro a' _ hne
      exact ite_eq_right fun ha' => hne (P1117.chunk_owner hc ha' ha)
    · simp
  · rw [ite_eq_right hj, Finset.sum_eq_zero, add_zero]
    intro a _
    exact ite_eq_right fun ha => hj ⟨a, (P1117.mem_chunks a j).mpr ha⟩

/-! Raw integers. -/

abbrev Ix (c : FiniteChartCode) := Fin c.firsts ⊕ (Fin c.key.schema.sweeps × Fin 2)

def disc (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k : ℕ) : ℤ :=
  if h : k < c.key.schema.chunks then (chartCoordinates c.key x P m).e ⟨k, h⟩ else 0

/-- Correction of one first coordinate: the slices in A are counted from inside. -/
def corr (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (A : Set ℕ) : S12.CoordinateKey → ℤ
  | .outer k => if k ∈ A then disc c P m x k else 0
  | _ => 0

def rawOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (A : Set ℕ) : Ix c → ℤ
  | .inl q => (chartCoordinates c.key x P m).Y q + corr c P m x A c.key.schema.first[q]
  | .inr (i, a) => wl (keyWord c (keyOf c P m x) i) a

/-- Charts of one kind whose keys tend to a typical scale. -/
structure Run (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (s : ChartScales) : Prop where
  sep : c.Separable
  scale : Tendsto Q atTop atTop
  one : ∀ j, 1 < Q j
  draft : ∀ j, Draft c (Q j) (M j) (X j)
  kind : ∀ i j, SameKind c (Q i) (M i) (X i) (Q j) (M j) (X j)
  typ : ∀ j, KeyTypical c (Q j) (keyOf c (Q j) (M j) (X j))
  gen : Generic c s
  near : Tendsto (fun j => keyScales c (Q j) (keyOf c (Q j) (M j) (X j))) atTop (𝓝 s)

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales}

def RR (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (A : Set ℕ) (i : Ix c) (j : ℕ) : ℤ :=
  rawOf c (Q j) (M j) (X j) A i

def lims (c : FiniteChartCode) (s : ChartScales) : Ix c → ℝ
  | .inl q => s.1 q
  | .inr (i, a) => runMin s i a

theorem disc_small (H : Run c Q M X s) (k : ℕ) : Tendsto (fun j => (disc c (Q j) (M j) (X j) k : ℝ) / Q j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Q j ^ (-(1/4) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp H.scale
  refine squeeze_zero_norm (fun j => ?_) h1
  have hp : 0 < Q j := by linarith [H.one j]
  have h2 : Q j ^ (3/4 : ℝ) / Q j = Q j ^ (-(1/4) : ℝ) := by rw [← Real.rpow_sub_one hp.ne']; norm_num
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← h2]
  refine div_le_div_of_nonneg_right ?_ hp.le
  unfold disc
  split_ifs with h
  · rw [← key_discrepancy H.sep (H.draft j).1]; exact (H.typ j).1 ⟨k, h⟩
  · simp only [Int.cast_zero, abs_zero]; positivity

theorem corr_small (H : Run c Q M X s) (A : Set ℕ) (K : S12.CoordinateKey) :
    Tendsto (fun j => (corr c (Q j) (M j) (X j) A K : ℝ) / Q j) atTop (𝓝 0) := by
  cases K with
  | outer k =>
    by_cases h : k ∈ A
    · simpa [corr, h] using disc_small H k
    · simp [corr, h]
  | _ => simp [corr]

theorem min_small (H : Run c Q M X s) (i : Fin c.key.schema.sweeps) (a : Fin 2) :
    Tendsto (fun j => (wl (keyWord c (keyOf c (Q j) (M j) (X j)) i) a : ℝ) / Q j) atTop (𝓝 (runMin s i a)) := by
  have c1 : Continuous fun s' : ChartScales => s'.2.2 i := (continuous_apply i.val).comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun s' : ChartScales => s'.2.1 i := (continuous_apply i.val).comp (continuous_fst.comp continuous_snd)
  refine (pathMin_tendsto ((c1.tendsto s).comp H.near) ((c2.tendsto s).comp H.near) (H.gen.long i i.2) a
    (fun t ht => ((H.gen.leaps i i.2 a t).1 ht)) fun j => word_bdd (H.one j) _ a).congr fun j => ?_
  rw [← word_min (H.one j)]
  simp only [Function.comp_apply, keyScales, i.2, ite_true]

/-- **No integer relation between the limits.** -/
theorem Run.free (H : Run c Q M X s) (A : Set ℕ) : Free Q (RR c Q M X A) (lims c s) where
  scale := H.scale
  lim := by
    rintro (q | ⟨i, a⟩)
    · have c1 : Continuous fun s' : ChartScales => s'.1 q := (continuous_apply q.val).comp continuous_fst
      have h1 := ((c1.tendsto s).comp H.near).add (corr_small H A c.key.schema.first[q])
      rw [add_zero] at h1
      refine h1.congr fun j => ?_
      simp only [Function.comp_apply, keyScales, q.2, dite_true, RR, rawOf]
      push_cast
      rw [add_div]; rfl
    · exact min_small H i a
  free := by
    intro w hw h0
    refine H.gen.sizes (fun q => w (.inl q)) (fun i a => w (.inr (i, a))) ?_ 0 ?_
    · by_contra hn
      push Not at hn
      refine hw (funext ?_)
      rintro (q | ⟨i, a⟩)
      · exact congrFun hn.1 q
      · exact congrFun (congrFun hn.2 i) a
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
      simpa [lims] using h0

end CriticalFK.P1986
