import CriticalFK.S48StatementsFan
import CriticalFK.P485Mesh

/-! P654: deterministic reduction of fan mesh to its positive and negative rays. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P654
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {T : TreeSpace Ω} (Φ : FanSpace T Z) (z : Z)

lemma viewFrom_append (a b c : List ℕ) :
    Φ.viewFrom z a (b ++ c) = Φ.viewFrom z a b ∘ Φ.viewFrom z (a ++ b) c := by
  induction b generalizing a with
  | nil => simp [FanSpace.viewFrom]
  | cons i b ih =>
    simp only [List.cons_append, FanSpace.viewFrom]
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, Function.comp_assoc]

lemma sizeFrom_append (a b c : List ℕ) :
    Φ.sizeFrom z a (b ++ c) = Φ.sizeFrom z a b * Φ.sizeFrom z (a ++ b) c := by
  induction b generalizing a with
  | nil => simp [FanSpace.sizeFrom]
  | cons i b ih =>
    simp only [List.cons_append, FanSpace.sizeFrom]
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, mul_assoc]

lemma view_snoc (a : List ℕ) (i : ℕ) :
    Φ.view z (a ++ [i]) = Φ.view z a ∘ T.map (Φ.node z a) (bySize (Φ.path z a) i) := by
  rw [FanSpace.view, viewFrom_append]
  simp [FanSpace.viewFrom]

lemma size_snoc (a : List ℕ) (i : ℕ) :
    Φ.size z (a ++ [i]) = Φ.size z a * S07.jumpSize (Φ.path z a) (bySize (Φ.path z a) i) := by
  rw [FanSpace.size, sizeFrom_append]
  simp [FanSpace.sizeFrom]

lemma viewFrom_chart
    (h : ∀ a i, P485.Chart (T.map (Φ.node z a) (bySize (Φ.path z a) i)))
    (a b : List ℕ) : P485.Chart (Φ.viewFrom z a b) := by
  induction b generalizing a with
  | nil => exact ⟨continuousOn_id, mapsTo_id _, mapsTo_id _, differentiableOn_id, injOn_id _⟩
  | cons i b ih => exact (h a i).comp (ih _)

def cell (a : List ℕ) : Set ℂ := Φ.view z a '' closedBall 0 1

lemma cell_nested
    (h : ∀ a i, MapsTo (T.map (Φ.node z a) (bySize (Φ.path z a) i))
      (closedBall 0 1) (closedBall 0 1)) (a : List ℕ) (i : ℕ) :
    cell Φ z (a ++ [i]) ⊆ cell Φ z a := by
  rw [cell, view_snoc, image_comp]
  exact image_mono (h a i).image_subset

lemma cell_children_finite
    (h : ∀ a i, P485.Chart (T.map (Φ.node z a) (bySize (Φ.path z a) i)))
    (hf : ∀ a ε, 0 < ε →
      {i | ENNReal.ofReal ε ≤ ediam
        (T.map (Φ.node z a) (bySize (Φ.path z a) i) '' closedBall 0 1)}.Finite)
    (a : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    {i | ENNReal.ofReal ε ≤ ediam (cell Φ z (a ++ [i]))}.Finite := by
  obtain ⟨δ, hδ, hd⟩ := P485.small_image (viewFrom_chart Φ z h [] a).cont hε
  refine (hf a δ hδ).subset fun i hi => ?_
  change ENNReal.ofReal ε ≤ ediam (Φ.view z (a ++ [i]) '' closedBall 0 1) at hi
  rw [view_snoc, image_comp] at hi
  exact hd _ (h a i).closed.image_subset hi

/-- Positive cells may be controlled globally, while negative rays may have
different starting depths. No uniform bound on a change-of-law density occurs. -/
theorem nullTree_of_rays
    (hn : ∀ a i, cell Φ z (a ++ [i]) ⊆ cell Φ z a)
    (hs : ∀ a ε, 0 < ε →
      {i | ENNReal.ofReal ε ≤ ediam (cell Φ z (a ++ [i]))}.Finite)
    (hp : ∀ ε > 0,
      {a | Φ.positive z a = true ∧ ENNReal.ofReal ε ≤ ediam (cell Φ z a)}.Finite)
    (hr : ∀ β : ℕ → ℕ,
      (∀ᶠ d in atTop, Φ.positive z (List.ofFn fun i : Fin d => β i) = false) →
      Tendsto (fun d => ediam (cell Φ z (List.ofFn fun i : Fin d => β i))) atTop (𝓝 0)) :
    S07.NestedNullTree (cell Φ z) := by
  refine ⟨hn, hs, fun β => ?_⟩
  by_cases hb : ∀ᶠ d in atTop, Φ.positive z (List.ofFn fun i : Fin d => β i) = false
  · exact hr β hb
  let a : ℕ → List ℕ := fun d => List.ofFn fun i : Fin d => β i
  have ha : Function.Injective a := by
    intro m n h
    simpa [a] using congrArg List.length h
  have hanti : Antitone fun d => cell Φ z (a d) :=
    antitone_nat_of_succ_le fun d => by
      simpa only [a, List.ofFn_succ_last, Fin.coe_castSucc, Fin.val_last] using hn (a d) (β d)
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨r, hr0, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hf : {d | Φ.positive z (a d) = true ∧
      ENNReal.ofReal (r : ℝ) ≤ ediam (cell Φ z (a d))}.Finite :=
    (hp r hr').preimage ha.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hfpos : ∃ n ≥ N + 1, Φ.positive z (a n) = true := by
    by_contra h
    apply hb
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    have hne : Φ.positive z (a n) ≠ true := fun ht => h ⟨n, hn, ht⟩
    exact Bool.eq_false_iff.2 hne
  obtain ⟨n, hn, hpos⟩ := hfpos
  have hsmall : ediam (cell Φ z (a n)) < ENNReal.ofReal (r : ℝ) := by
    by_contra h
    have := hN ⟨hpos, not_lt.1 h⟩
    omega
  refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  exact (((ediam_mono (hanti hm)).trans_lt hsmall).trans (by simpa using hre)).le

/-- The deterministic compactness step produces exactly the finiteness asked
for by `FanMesh`, using real diameter. -/
theorem finite_diam_of_nullTree (h : S07.NestedNullTree (cell Φ z)) {ε : ℝ} (hε : 0 < ε) :
    {a | ε ≤ diam (cell Φ z a)}.Finite := by
  refine (P140.NullTree_finite_of _ h ε hε).subset fun a ha => ?_
  exact (ENNReal.ofReal_le_ofReal ha).trans ENNReal.ofReal_toReal_le

end CriticalFK.P654

#print axioms CriticalFK.P654.nullTree_of_rays
#print axioms CriticalFK.P654.finite_diam_of_nullTree
