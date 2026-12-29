import CriticalFK.P1922Sums
import CriticalFK.P1922Step

/-! P1922: the total mass of the nuisance data is exactly 1, and the mass of the balanced ones is a product over the sweeps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1922
open I01 P1751

section masses
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- A free terminal of a realized chart has a disk. -/
theorem terminal_some (hx : c.Realized x P m) {i : ℕ} (hi : FreeTerminal c i) : ∃ D, terminalAt c P m x i = some D := by
  have h1 := hi.1
  unfold retainedTerminal at h1
  split at h1
  · next a t hq =>
    have hp : (piecesOf c P m x)[i]? = some (readMosaicPiece x P (requests c) m i (.terminal a t)) := by
      simp [piecesOf, finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hq]
    have hv := (hx.1.2.1 _ (List.mem_of_getElem? hp)).2.2.1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv
    unfold terminalAt
    rw [hp]
    simp only [Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz, Option.map_some]
    exact ⟨_, rfl⟩
  · cases h1

/-- The three kinds of factors. -/
def fa (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : Fin c.key.schema.sweeps)
    (l : List StepDecoration) : ℝ≥0∞ :=
  if c.sweepRetained i.val then (if l = [] then 1 else 0) else
    decorationLaw ((actualSweep x P c.key.requests m i.val).map Prod.fst) l
def fb (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (j : Fin c.key.schema.chunks)
    (l : List ℕ) : ℝ≥0∞ :=
  if c.chunkRetained j then (if l = [] then 1 else 0) else
    runsLaw (IsHead c j.val) (actualChunkRuns x P c.key.requests m j.val).length
      (actualChunkRuns x P c.key.requests m j.val).sum l
def ft (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : Fin (requests c).length)
    (o : Option S08.Filling) : ℝ≥0∞ :=
  if FreeTerminal c i.val then
    (o.map fun D => S13.terminalAtomMass ((terminalAt c P m x i.val).map Sigma.fst) D).getD 0
    else if o = none then 1 else 0

theorem npMass_eq (n : NPart c) : npMass c P m x n =
    (∏ i, fa c P m x i (n.1 i)) * (∏ j, fb c P m x j (n.2.1 j)) * ∏ i, ft c P m x i (n.2.2 i) := rfl

theorem fb_sum (j : Fin c.key.schema.chunks) : ∑' l, fb c P m x j l = 1 := by
  unfold fb
  split_ifs
  · convert point_sum _
  · exact runs_sum _ _

theorem ft_sum (hx : c.Realized x P m) (i : Fin (requests c).length) : ∑' o, ft c P m x i o = 1 := by
  unfold ft
  split_ifs with h
  · obtain ⟨D, hD⟩ := terminal_some hx h
    rw [hD]
    exact disk_sum D.1
  · convert point_sum _

theorem fa_sum (i : Fin c.key.schema.sweeps) : ∑' l, fa c P m x i l = 1 := by
  unfold fa
  split_ifs
  · convert point_sum _
  · unfold decorationLaw
    rw [word_sum]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
    exact P529.ReferenceDecorationNormalization_of a (weight_pos a)

/-- Total mass, exactly. -/
theorem np_total (hx : c.Realized x P m) : ∑' n, npMass c P m x n = 1 := by
  rw [tsum_congr npMass_eq, items_sum]
  simp [fa_sum, fb_sum, ft_sum hx]

/-- Mass of the balanced data. -/
theorem even_total (hx : c.Realized x P m) : (∑' n, if Even c P n then npMass c P m x n else 0) =
    ∏ i, ∑' l, if ∀ d ∈ l, Fair (P ^ (3/4 : ℝ)) d then fa c P m x i l else 0 := by
  have h : ∀ n : NPart c, (if Even c P n then npMass c P m x n else 0) =
      (∏ i, (fun l => if ∀ d ∈ l, Fair (P ^ (3/4 : ℝ)) d then fa c P m x i l else 0) (n.1 i)) *
        (∏ j, fb c P m x j (n.2.1 j)) * ∏ i, ft c P m x i (n.2.2 i) := by
    intro n
    by_cases hE : Even c P n
    · rw [ite_eq_left hE, npMass_eq]
      congr 2
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hE i)).symm
    · rw [ite_eq_right hE]
      have hE' : ¬ ∀ i, ∀ d ∈ n.1 i, Fair (P ^ (3/4 : ℝ)) d := hE
      obtain ⟨i, hi⟩ := not_forall.1 hE'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul, zero_mul]
  rw [tsum_congr h]
  refine (items_sum (fun i l => if ∀ d ∈ l, Fair (P ^ (3/4 : ℝ)) d then fa c P m x i l else 0) (fb c P m x) (ft c P m x)).trans ?_
  simp [fb_sum, ft_sum hx]
end masses

end CriticalFK.P1922
