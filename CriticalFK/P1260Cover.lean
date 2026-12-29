import CriticalFK.P1260Climb
import CriticalFK.P1260Sum
import CriticalFK.P504Recursion

/-! P1260: the covering of all vertices by the trunks of small band, for one good sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1260
open S03 I01 F14 S19

/-- The perimeter at place `j` of the line of `a`. -/
def linePerimeter (d : DiskCode) (a : List ℕ) (j : ℕ) : ℕ :=
  ((codeAt (a.take j) d).map DiskCode.perimeter).getD 0

theorem lineCost_eq (F : ℕ → ℝ) (c : ℝ) (a : List ℕ) : ∀ (i : ℕ) (d : DiskCode), codeAt a d ≠ none →
    lineCost F c i d a =
      ∑ j ∈ Finset.range a.length, if i ≤ j then F (linePerimeter d a (j+1)) + c else 0 := by
  induction a with
  | nil => intro i d _; cases i <;> simp [lineCost]
  | cons k a ih =>
    intro i d h
    cases hk : (recursiveChildren d)[k]? with
    | none => simp [codeAt, hk] at h
    | some e =>
      have he : codeAt a e ≠ none := by simpa [codeAt, hk] using h
      have hl : ∀ j, linePerimeter d (k :: a) (j+1) = linePerimeter e a j := by
        intro j; simp [linePerimeter, codeAt, hk]
      rw [List.length_cons, Finset.sum_range_succ']
      cases i with
      | zero =>
        simp only [lineCost, hk, ih 0 e he, hl, Nat.zero_le, ite_true]
        rw [show linePerimeter e a 0 = e.perimeter by simp [linePerimeter, codeAt]]
        ring
      | succ i =>
        simp only [lineCost, hk, ih i e he, hl, Nat.add_le_add_iff_right]
        simp

/-- The perimeters of the line are those of the recursion tree. -/
theorem linePerimeter_tree {d : DiskCode} (hd : d.WellFormed) (a : List ℕ) (j : ℕ) :
    nodePerimeter (diskRecursion d) (a.take j) = linePerimeter d a j := by
  unfold nodePerimeter linePerimeter
  rw [P504.recursion_address _ d hd, Option.map_map]
  rfl

/-- One recursion tree without a crossing and with few visits of each band. -/
def TameCode (P A δ : ℝ) (d : DiskCode) : Prop :=
  (¬ ∃ a, FirstCrossing P (diskRecursion d) a) ∧
  ∀ (a : List ℕ) (k : ℕ), BeforeCrossing P (diskRecursion d) a →
    (bandVisits P k (diskRecursion d) a : ℝ) ≤ A * Real.exp (δ*k)

theorem code_perimeter_pos {d : DiskCode} {a : List ℕ} (h : codeAt a d ≠ none)
    (hd : 0 < d.perimeter) : ∀ j, 0 < linePerimeter d a j := by
  induction a generalizing d with
  | nil => intro j; simpa [linePerimeter, codeAt] using hd
  | cons k a ih =>
    intro j
    cases hk : (recursiveChildren d)[k]? with
    | none => simp [codeAt, hk] at h
    | some e =>
      cases j with
      | zero => simpa [linePerimeter, codeAt] using hd
      | succ j =>
        have he : codeAt a e ≠ none := by simpa [codeAt, hk] using h
        have hp : 0 < e.perimeter := by
          simpa using (List.mem_filter.1 (List.mem_of_getElem? hk)).2
        have := ih he hp j
        simpa [linePerimeter, codeAt, hk] using this

theorem visits_card {P : ℝ} {k : ℕ} {d : DiskCode} (hd : d.WellFormed) (a : List ℕ) (i : ℕ) :
    ((((Finset.range a.length).filter (i ≤ ·)).filter fun j =>
      InPerimeterBand P k (linePerimeter d a (j+1))).card) ≤
      bandVisits P k (diskRecursion d) a := by
  have h : bandVisits P k (diskRecursion d) a =
      ((Finset.range (a.length+1)).filter fun j => InPerimeterBand P k (linePerimeter d a j)).card := by
    unfold bandVisits
    simp only [linePerimeter_tree hd]
    rfl
  rw [h]
  refine Finset.card_le_card_of_injOn (· + 1) ?_ (fun _ _ _ _ h => Nat.succ_injective h)
  intro j hj
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq] at hj ⊢
  exact ⟨by omega, hj.2⟩

/-- **Covering, one sample.** -/
theorem covers_of {S : StartRule} {n : ℕ} {x : I01.FiniteSample n} (hS : (S n x).2 = false)
    {D K : ℕ} {β δ A G C : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hδβ : δ < β) (hA : 0 < A) (hG : 0 ≤ G)
    (hC : 1 ≤ C) (hu : 1 ≤ perimeterUnit n)
    (hD : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative x.1.1).1.val) a ≤ D)
    (hF : ∀ w ∈ sphereCodes S x, ∀ u ∈ Icc 0 (originalTrunk x.1 w).lifetime,
      ∀ v ∈ Icc 0 (originalTrunk x.1 w).lifetime, primalDistance x.1 (siteAt x w u) (siteAt x w v) ≤
        G * Real.exp (-β * (originalTrunk x.1 w).band))
    (hroot : ∀ z ∈ rootCodes S x, 0 < z.1.perimeter ∧
      ⌊Real.log (perimeterUnit n / z.1.perimeter)⌋₊ ≤ K ∧ TameCode (C * perimeterUnit n) A δ z.1) :
    P1256.Covers x.1 (linkCost D + tailBound β δ A G C (perimeterUnit n) (linkCost D) K) K
      (sphereCodes S x) := by
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop ⟨n, x, S n x⟩) hS
  obtain ⟨g1, g2⟩ := P1253.embeddedCut_geometry _ hS hp
  have he : rootCodes S x = [
      (diskCode pair.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),pair.1),
      (diskCode pair.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),pair.2)] := by
    unfold rootCodes
    dsimp only
    rw [hp]
    rfl
  have e1 := P503.DiskEncoding_of.1 _ pair.1.filling.2
    (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2))
  have e2 := P503.DiskEncoding_of.1 _ pair.2.filling.2
    (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2))
  have hpos : 0 < pair.1.filling.1 := by
    have h := (hroot _ (by rw [he]; exact List.mem_cons_self)).1
    rwa [P503.represents_perimeter e1.2.1] at h
  intro d
  obtain ⟨y, hd, -, hy⟩ := root_cover _ hS hp hpos d
  obtain ⟨z, hz, gz, hzy⟩ : ∃ z ∈ rootCodes S x, P1253.Good z ∧ Has z.2 y := by
    rw [he]
    rcases hy with hy | hy
    · exact ⟨_, List.mem_cons_self, ⟨e1.1, e1.2.1, g1⟩, hy⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ⟨e2.1, e2.2.1, g2⟩, hy⟩
  obtain ⟨hzp, hzK, hcr, hvis⟩ := hroot z hz
  have hmem : ∀ w ∈ balancedNodes (z.1.nodes+1) z, 0 < w.1.perimeter → w ∈ sphereCodes S x :=
    fun w hw hp => List.mem_flatMap.2 ⟨z, hz, List.mem_filter.2 ⟨hw, by simpa using hp⟩⟩
  set F : ℕ → ℝ := fun p => G * Real.exp (-β * ⌊Real.log (perimeterUnit n / p)⌋₊) with hFdef
  obtain ⟨a, ha, hw⟩ := climb hD F (z.1.nodes+1) z gz hzp (Nat.lt_succ_self _)
    (fun w hw hp u hu v hv => hF w (hmem w hw hp) u hu v hv) d y hd hzy
  let good : ℕ → Prop := fun i => ⌊Real.log (perimeterUnit n / linePerimeter z.1 a i)⌋₊ ≤ K
  have h0 : good 0 := by simpa [good, linePerimeter, codeAt] using hzK
  set i := Nat.findGreatest good a.length with hi
  have hgi : good i := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hil : i ≤ a.length := Nat.findGreatest_le _
  obtain ⟨w, hw1, -, hw2, hw3, t, ht, hdist⟩ := hw i hil
  refine ⟨w, hmem w hw1 hw3, ?_, t, ht, hdist.trans ?_⟩
  · have : linePerimeter z.1 a i = w.1.perimeter := by simp [linePerimeter, hw2]
    change ⌊Real.log (perimeterUnit n / w.1.perimeter)⌋₊ ≤ K
    rw [← this]; exact hgi
  · have hbefore : BeforeCrossing (C * perimeterUnit n) (diskRecursion z.1) a := by
      by_contra hc
      refine hcr (P1259.crossing_exists ?_ hc)
      rw [P504.recursion_address a z.1 gz.wf]
      simpa using ha
    rw [lineCost_eq F _ a i z.1 ha, ← Finset.sum_filter]
    have hc0 : 0 ≤ linkCost D := by unfold linkCost; positivity
    refine add_le_add le_rfl (line_sum hβ hδ hδβ hA hG hC hu hc0 _
      (fun j => linePerimeter z.1 a (j+1)) ?_ ?_)
    · intro j hj
      obtain ⟨hj, hij⟩ := Finset.mem_filter.1 hj
      refine ⟨code_perimeter_pos ha hzp _, ?_⟩
      have := Nat.findGreatest_is_greatest (P := good) (n := a.length) (k := j+1)
        (by rw [← hi]; omega) (by have := Finset.mem_range.1 hj; omega)
      exact not_le.1 this
    · intro k
      refine le_trans ?_ (hvis a k hbefore)
      exact_mod_cast visits_card gz.wf a i

end CriticalFK.P1260
