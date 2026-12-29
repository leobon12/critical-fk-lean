import CriticalFK.P157Set
import CriticalFK.P157Marks

/-! P157: almost surely finitely many large domains among the children of a node, and among its
descendants by downward jumps (p. 66). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S04 S06 S07 P156

variable {c s p : ℝ} {Q : Measure Smp}

lemma mp_fin (h1 : L5_1) (hT : TreeMarkedLaw s Q c) [IsFiniteMeasure Q] (hs : 0 < s) (hp : 0 < p)
    (hn : negativeMean p ≠ ⊤) (hq : positiveMean p ≠ ⊤) (m : ℕ) (a : List ℕ) : Mp s c p Q m a ≠ ⊤ := by
  induction a using List.reverseRecOn with
  | nil =>
    have : Mp s c p Q m [] = ENNReal.ofReal (s ^ p) * Q univ := by
      unfold Mp; rw [Ev_nil, Measure.restrict_univ]
      change ∫⁻ _, ENNReal.ofReal (s ^ p) ∂Q = _
      rw [lintegral_const]
    rw [this]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  | append_singleton a k ih =>
    refine ne_top_of_le_ne_top ?_ ((ENNReal.le_tsum k).trans (mp_children h1 hT hs hp m a))
    refine ENNReal.mul_ne_top ?_ ih
    unfold fac
    split_ifs <;> simp [hn, hq]

/-- All continuations of one length by downward jumps. -/
lemma mp_gen (h1 : L5_1) (hT : TreeMarkedLaw s Q c) (hs : 0 < s) (hp : 0 < p) (a : List ℕ) (n : ℕ) :
    ∑' b : {b : List ℕ // b.length = n}, Mp s c p Q a.length (a ++ b.1) ≤ negativeMean p ^ n * Mp s c p Q a.length a := by
  induction n with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : {b : List ℕ // b.length = 0}) fun b hb =>
      absurd (Subtype.ext (List.length_eq_zero_iff.1 b.2)) hb]
    simp
  | succ n ih =>
    have hne : ∀ b : {b : List ℕ // b.length = n + 1}, b.1 ≠ [] := fun b h => by
      have := b.2; rw [h] at this; simp at this
    set f : {b : List ℕ // b.length = n + 1} → {b : List ℕ // b.length = n} × ℕ := fun b =>
      (⟨b.1.dropLast, by rw [List.length_dropLast, b.2]; rfl⟩, b.1.getLast (hne b)) with hf
    have hinj : Function.Injective f := fun b b' h => by
      have h1 := congrArg (fun q => q.1.1) h
      have h2 := congrArg Prod.snd h
      simp only [hf] at h1 h2
      refine Subtype.ext ?_
      rw [← List.dropLast_append_getLast (hne b), ← List.dropLast_append_getLast (hne b'), h1, h2]
    calc ∑' b : {b : List ℕ // b.length = n + 1}, Mp s c p Q a.length (a ++ b.1)
        = ∑' b, (fun q : {b : List ℕ // b.length = n} × ℕ => Mp s c p Q a.length ((a ++ q.1.1) ++ [q.2])) (f b) := by
          refine tsum_congr fun b => ?_
          simp only [hf, List.append_assoc, List.dropLast_append_getLast]
      _ ≤ ∑' q : {b : List ℕ // b.length = n} × ℕ, Mp s c p Q a.length ((a ++ q.1.1) ++ [q.2]) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun q : {b : List ℕ // b.length = n} × ℕ => Mp s c p Q a.length ((a ++ q.1.1) ++ [q.2]))
      _ = ∑' b : {b : List ℕ // b.length = n}, ∑' k, Mp s c p Q a.length ((a ++ b.1) ++ [k]) :=
          ENNReal.tsum_prod (f := fun (b : {b : List ℕ // b.length = n}) k => Mp s c p Q a.length ((a ++ b.1) ++ [k]))
      _ ≤ ∑' b : {b : List ℕ // b.length = n}, negativeMean p * Mp s c p Q a.length (a ++ b.1) :=
          ENNReal.tsum_le_tsum fun b => by
            have := mp_children h1 hT hs hp a.length (a ++ b.1)
            rwa [fac, ite_eq_right (by simp), add_zero] at this
      _ = negativeMean p * ∑' b : {b : List ℕ // b.length = n}, Mp s c p Q a.length (a ++ b.1) := ENNReal.tsum_mul_left
      _ ≤ negativeMean p * (negativeMean p ^ n * Mp s c p Q a.length a) := by gcongr
      _ = negativeMean p ^ (n + 1) * Mp s c p Q a.length a := by rw [pow_succ', mul_assoc]

lemma mp_desc (h1 : L5_1) (hT : TreeMarkedLaw s Q c) [IsFiniteMeasure Q] (hs : 0 < s) (hp : 0 < p)
    (hn : negativeMean p < 1) (hq : positiveMean p ≠ ⊤) (a : List ℕ) :
    ∑' b : List ℕ, Mp s c p Q a.length (a ++ b) ≠ ⊤ := by
  have e : ∑' b : List ℕ, Mp s c p Q a.length (a ++ b) =
      ∑' n, ∑' b : {b : List ℕ // b.length = n}, Mp s c p Q a.length (a ++ b.1) := by
    rw [← (Equiv.sigmaFiberEquiv (List.length : List ℕ → ℕ)).tsum_eq, ENNReal.tsum_sigma']
    rfl
  rw [e]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => mp_gen h1 hT hs hp a n)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hn).ne') ?_
  exact mp_fin h1 hT hs hp (hn.trans ENNReal.one_lt_top).ne hq _ _

/-- A good exponent. -/
lemma exists_power : ∃ p : ℝ, 0 < p ∧ negativeMean p < 1 ∧ positiveMean p < ⊤ := by
  obtain ⟨-, p₀, h1, h2, h3⟩ := P156.L5_8a_of
  have := moment_bounds P149.L5_1_of (p := (p₀ + 2) / 2) (by linarith) (by linarith) (h3 _ (by linarith) (by linarith)).1
  exact ⟨(p₀ + 2) / 2, by linarith, this.2.1, this.2.2.1⟩

/-- A family with small constants has finitely many large domains. -/
lemma family_large {w : Smp} (hw : AllOk c w) (hp : RecursiveProxy c w)
    (hI : InteriorMetric (points dWin) (unitProxy 2 w.1.1.1.1))
    (hlow : ∀ n : ℕ, 0 < lowerCost (points dWin) (unitProxy 2 w.1.1.1.1) (1 / ((n : ℝ) + 1) / 2))
    {ι : Type} (m : ℕ) (g : ι → List ℕ)
    (hb : ∀ n : ℕ, {i | w ∈ Ev c m (g i) ∧ ¬ ImageBound 2 (dn c w (g i)).1.1 boundaryCircle
      (ENNReal.ofReal (1 / ((n : ℝ) + 1) / 8))}.Finite) :
    ∀ ε > 0, {i | w ∈ Ev c m (g i) ∧ ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (g i))}.Finite := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hlow n)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < x by exact_mod_cast hx0)
  have hlow' : ENNReal.ofReal (1 / ((j : ℝ) + 1)) < lowerCost (points dWin) (unitProxy 2 w.1.1.1.1) (1 / ((n : ℝ) + 1) / 2) :=
    (((ENNReal.ofReal_le_ofReal hj.le).trans (ENNReal.ofReal_coe_nnreal).le)).trans_lt hx
  refine (hb j).subset ?_
  rintro i ⟨h1, h2⟩
  refine ⟨h1, fun h3 => ?_⟩
  have := dl_small hw hp (a := g i) (ε := 1 / ((n : ℝ) + 1)) (by positivity) (by positivity) hI hlow' h3
  exact absurd h2 (not_le.2 (this.trans_le (ENNReal.ofReal_le_ofReal hn.le)))

/-- **Finitely many large siblings, and finitely many large descendants by downward jumps.** -/
theorem large_ae (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (h9 : S06.L4_9) (hw : S06.U4_7_whole) (hs : 0 < s)
    [IsFiniteMeasure Q] (hQ : Q.map Prod.fst = recursiveInputLaw s c) (hT : TreeMarkedLaw s Q c) (hF : NodeField Q c)
    (hP : ∀ᵐ w ∂Q, RecursiveProxy c w) (hA : ∀ᵐ w ∂Q, AllOk c w) :
    ∀ᵐ w ∂Q, (∀ a : List ℕ, ∀ ε > 0, {k : ℕ | w ∈ Ev c (a.length + 1) (a ++ [k]) ∧
        ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (a ++ [k]))}.Finite) ∧
      (∀ a : List ℕ, ∀ ε > 0, {b : List ℕ | w ∈ Ev c a.length (a ++ b) ∧
        ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (a ++ b))}.Finite) := by
  obtain ⟨p, hp, hn, hq⟩ := exists_power
  have L := P149.L5_1_of
  have hn' := (hn.trans ENNReal.one_lt_top).ne
  have r := ae_all_iff.2 fun n : ℕ => root_ae h2 hs hQ (root_low h1 h2 h9 hs (ε := 1 / ((n : ℝ) + 1) / 2) (by positivity))
  have k1 : ∀ᵐ w ∂Q, ∀ a : List ℕ, ∀ n : ℕ, {k : ℕ | w ∈ Ev c (a.length + 1) (a ++ [k]) ∧
      ¬ ImageBound 2 (dn c w (a ++ [k])).1.1 boundaryCircle (ENNReal.ofReal (1 / ((n : ℝ) + 1) / 8))}.Finite :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun n => family_bound h1 h2 hw hs hp hT hF (a.length + 1) (fun k => a ++ [k])
      (fun k => by simp) (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by unfold fac; split_ifs <;> simp [hn', hq.ne])
        (mp_fin L hT hs hp hn' hq.ne _ a)) (mp_children L hT hs hp (a.length + 1) a)) (by positivity)
  have k2 : ∀ᵐ w ∂Q, ∀ a : List ℕ, ∀ n : ℕ, {b : {b : List ℕ // b ≠ []} | w ∈ Ev c a.length (a ++ b.1) ∧
      ¬ ImageBound 2 (dn c w (a ++ b.1)).1.1 boundaryCircle (ENNReal.ofReal (1 / ((n : ℝ) + 1) / 8))}.Finite :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun n => family_bound h1 h2 hw hs hp hT hF a.length
      (fun b : {b : List ℕ // b ≠ []} => a ++ b.1) (fun b => by simp [b.2])
      (ne_top_of_le_ne_top (mp_desc L hT hs hp hn hq.ne a)
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun b => Mp s c p Q a.length (a ++ b))) (by positivity)
  filter_upwards [r, k1, k2, hP, hA] with w r k1 k2 hP hA
  refine ⟨fun a => family_large hA hP (r 0).1 (fun n => (r n).2) _ _ (k1 a), fun a ε hε => ?_⟩
  have := family_large hA hP (r 0).1 (fun n => (r n).2) _ _ (k2 a) ε hε
  refine ((this.image Subtype.val).insert []).subset ?_
  intro b hb
  by_cases h0 : b = []
  · exact Or.inl h0
  · exact Or.inr ⟨⟨b, h0⟩, hb, rfl⟩

end CriticalFK.P157
