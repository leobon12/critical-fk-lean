import CriticalFK.P287Chain
import MoT.S28C5I

/-! P287, 6: the main bead of a finite chain, and the integral formula for the big chain with its curves. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-! ## The largest entry -/

theorem exists_max {q : ℕ → ℝ≥0∞} (h0 : ∑' n, q n ≠ 0) (h1 : ∑' n, q n ≠ ⊤) : ∃ n, q n ≠ 0 ∧ ∀ m, q m ≤ q n := by
  obtain ⟨n₀, hn⟩ : ∃ n, q n ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [h])
  have hf : {m | q n₀ ≤ q m}.Finite := ENNReal.finite_const_le_of_tsum_ne_top h1 hn
  obtain ⟨n, hn1, hn2⟩ := Set.exists_max_image _ q hf ⟨n₀, show q n₀ ≤ q n₀ from le_rfl⟩
  refine ⟨n, (pos_iff_ne_zero.2 hn |>.trans_le hn1).ne', fun m => ?_⟩
  rcases le_total (q n₀) (q m) with h | h
  · exact hn2 m h
  · exact h.trans hn1

variable {γ : ℝ}

/-- The perimeter of a chain. -/
def tper (γ : ℝ) (r : RawChain HField) : ℝ≥0∞ := chainLen γ .left r + chainLen γ .right r

theorem tper_eq (γ : ℝ) (r : RawChain HField) : tper γ r = ∑' n, perim γ r n := by
  unfold tper chainLen
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  unfold perim; cases r n <;> simp

theorem mainIdx_spec {r : RawChain HField} (h0 : tper γ r ≠ 0) (h1 : tper γ r ≠ ⊤) :
    (r (mainIdx γ r)).isSome ∧ (∀ m, perim γ r m ≤ perim γ r (mainIdx γ r)) ∧ perim γ r (mainIdx γ r) ≠ 0 := by
  rw [tper_eq] at h0 h1
  obtain ⟨n, hn, hm⟩ := exists_max h0 h1
  have hs : (r n).isSome := by
    by_contra h
    rw [Option.not_isSome_iff_eq_none] at h
    exact hn (by simp [perim, h])
  have H : ∃ n, (r n).isSome ∧ ∀ m, perim γ r m ≤ perim γ r n := ⟨n, hs, hm⟩
  have e : mainIdx γ r = H.choose := by unfold mainIdx; rw [dite_eq_left H]
  rw [e]
  exact ⟨H.choose_spec.1, H.choose_spec.2, ((pos_iff_ne_zero.2 hn).trans_le (H.choose_spec.2 n)).ne'⟩

theorem tper_split (r : RawChain HField) : tper γ r = perim γ r (mainIdx γ r) + restLen γ r := by
  rw [tper_eq, ENNReal.tsum_eq_add_tsum_ite (mainIdx γ r)]
  refine congrArg _ (tsum_congr fun n => ?_)
  by_cases h : n = mainIdx γ r <;> simp [h]

/-- Both lengths of a chain. -/
def lens2 (γ : ℝ) (r : RawChain HField) : ℝ≥0∞ × ℝ≥0∞ := (chainLen γ .left r, chainLen γ .right r)

/-- The square, in `[0,∞]²`. -/
def sq2 (α β : ℝ) : Set (ℝ≥0∞ × ℝ≥0∞) := Icc (ENNReal.ofReal α) (ENNReal.ofReal β) ×ˢ Icc (ENNReal.ofReal α) (ENNReal.ofReal β)

theorem measurableSet_sq2 (α β : ℝ) : MeasurableSet (sq2 α β) := measurableSet_Icc.prod measurableSet_Icc

theorem mem_Icc_toReal {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ≥0∞) :
    x.toReal ∈ Icc α β ↔ x ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β) := by
  by_cases hx : x = ⊤
  · simp [hx, not_le.2 hα]
  · rw [mem_Icc, mem_Icc, ENNReal.ofReal_le_iff_le_toReal hx, ENNReal.le_ofReal_iff_toReal_le hx (hα.trans hαβ).le]

theorem mem_square {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (z : ℝ≥0∞ × ℝ≥0∞) : (z.1.toReal, z.2.toReal) ∈ square α β ↔ z ∈ sq2 α β := by
  show (_ ∈ Icc α β ∧ _ ∈ Icc α β) ↔ (_ ∈ Icc _ _ ∧ _ ∈ Icc _ _)
  rw [mem_Icc_toReal hα hαβ, mem_Icc_toReal hα hαβ]

theorem sq2_sum {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {z : ℝ≥0∞ × ℝ≥0∞} (h : z ∈ sq2 α β) :
    ENNReal.ofReal (2 * α) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ ENNReal.ofReal (2 * β) := by
  rw [two_mul, two_mul, ENNReal.ofReal_add hα.le hα.le, ENNReal.ofReal_add (hα.trans hαβ).le (hα.trans hαβ).le]
  exact ⟨add_le_add h.1.1 h.2.1, add_le_add h.1.2 h.2.2⟩

/-! ## The two counting functions -/

abbrev D1Bead : Type := Dec hWin 1

/-- The sum over the beads of `f · g(bead, lengths of the chain)`. -/
def count (γ : ℝ) (f : D1Bead → ℝ≥0∞) (g : HField × (ℝ≥0∞ × ℝ≥0∞) → ℝ≥0∞) (r : RawChain D1Bead) : ℝ≥0∞ :=
  ∑' n, (r n).elim 0 fun x => f x.2 * g (x.2.1, lens2 γ (fields r))

/-- The rest without the bead is at most `ε`; the chain is in the square. -/
def smallRest (γ α β ε : ℝ) (q : HField × (ℝ≥0∞ × ℝ≥0∞)) : ℝ≥0∞ :=
  {q : HField × (ℝ≥0∞ × ℝ≥0∞) | q.2 ∈ sq2 α β ∧ q.2.1 + q.2.2 ≤ ENNReal.ofReal ε + (len γ .left q.1 + len γ .right q.1)}.indicator 1 q
/-- The perimeter of the bead, if the rest without it is larger than `ε`. -/
def bigRest (γ α β ε : ℝ) (q : HField × (ℝ≥0∞ × ℝ≥0∞)) : ℝ≥0∞ :=
  {q : HField × (ℝ≥0∞ × ℝ≥0∞) | q.2 ∈ sq2 α β ∧ ENNReal.ofReal ε + (len γ .left q.1 + len γ .right q.1) < q.2.1 + q.2.2}.indicator
    (fun q => len γ .left q.1 + len γ .right q.1) q

/-- The chains in the square with a long rest. -/
def Tail (γ α β ε : ℝ) : Set (RawChain D1Bead) := {r | lens2 γ (fields r) ∈ sq2 α β ∧ ENNReal.ofReal ε < restLen γ (fields r)}

theorem fields_none {r : RawChain D1Bead} {n : ℕ} (h : r n = none) : fields r n = none := by simp [fields, RawChain.map, h]
theorem fields_some {r : RawChain D1Bead} {n : ℕ} {x : ℝ × D1Bead} (h : r n = some x) : fields r n = some (x.1, x.2.1) := by
  simp [fields, RawChain.map, h]
theorem perim_some {r : RawChain D1Bead} {n : ℕ} {x : ℝ × D1Bead} (h : r n = some x) :
    perim γ (fields r) n = len γ .left x.2.1 + len γ .right x.2.1 := by simp [perim, fields_some h]

variable {α β ε : ℝ}

theorem basic (hα : 0 < α) (hαβ : α < β) {r : RawChain D1Bead} (h : lens2 γ (fields r) ∈ sq2 α β) :
    ENNReal.ofReal (2 * α) ≤ tper γ (fields r) ∧ tper γ (fields r) ≠ 0 ∧ tper γ (fields r) ≠ ⊤ := by
  have h1 := sq2_sum hα hαβ h
  exact ⟨h1.1, ((ENNReal.ofReal_pos.2 (by linarith)).trans_le h1.1).ne', (h1.2.trans_lt ENNReal.ofReal_lt_top).ne⟩

/-- A long rest is long for every bead. -/
theorem tail_le (hα : 0 < α) (hαβ : α < β) {r : RawChain D1Bead} (h : r ∈ Tail γ α β ε) :
    ENNReal.ofReal (2 * α) ≤ count γ (fun _ => 1) (bigRest γ α β ε) r := by
  obtain ⟨h1, h2, h3⟩ := basic hα hαβ h.1
  obtain ⟨m1, m2, m3⟩ := mainIdx_spec h2 h3
  refine h1.trans ?_
  rw [tper_eq]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rcases hn : r n with _ | x
  · simp [perim, fields_none hn]
  · rw [perim_some hn, Option.elim_some, one_mul, bigRest, indicator_of_mem]
    refine ⟨h.1, ?_⟩
    have h4 := m2 n
    rw [perim_some hn] at h4
    show _ < tper γ (fields r)
    have hfin : perim γ (fields r) (mainIdx γ (fields r)) ≠ ⊤ := ne_top_of_le_ne_top h3 (by rw [tper_split (γ := γ) (fields r)]; exact le_self_add)
    rw [tper_split, add_comm]
    exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hfin h4) h4 h.2

theorem main_eq (r : RawChain D1Bead) {x : ℝ × D1Bead} (h : r (mainIdx γ (fields r)) = some x) : mainBead γ r = x.2 := by
  simp [mainBead, h]

/-- With a short rest only the main bead counts. -/
theorem count_le (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) (hεα : ε < α) (F : D1Bead → ℝ≥0∞) {r : RawChain D1Bead}
    (h : lens2 γ (fields r) ∈ sq2 α β) : count γ F (smallRest γ α β ε) r ≤ F (mainBead γ r) := by
  obtain ⟨h1, h2, h3⟩ := basic hα hαβ h
  obtain ⟨m1, m2, m3⟩ := mainIdx_spec h2 h3
  unfold count
  rw [tsum_eq_single (mainIdx γ (fields r))]
  · rcases hn : r (mainIdx γ (fields r)) with _ | x
    · simp
    · rw [Option.elim_some, main_eq r hn]
      refine (mul_le_mul_right (indicator_le_self' (fun _ _ => zero_le) _ |>.trans ?_) _).trans (mul_one _).le
      exact le_rfl
  · intro n hne
    rcases hn : r n with _ | x
    · simp
    · rw [Option.elim_some, smallRest, indicator_of_notMem, mul_zero]
      rintro ⟨-, h5⟩
      have h6 : tper γ (fields r) ≤ ENNReal.ofReal ε + perim γ (fields r) n := by rw [perim_some hn]; exact h5
      have h7 : perim γ (fields r) n + perim γ (fields r) (mainIdx γ (fields r)) ≤ tper γ (fields r) := by
        rw [tper_eq]
        have := ENNReal.sum_le_tsum (f := perim γ (fields r)) {n, mainIdx γ (fields r)}
        rwa [Finset.sum_pair hne] at this
      have hfin : perim γ (fields r) n ≠ ⊤ := ne_top_of_le_ne_top h3 (le_self_add.trans h7)
      have h8 : perim γ (fields r) (mainIdx γ (fields r)) ≤ ENNReal.ofReal ε := by
        have h9 := h7.trans h6
        rw [add_comm (ENNReal.ofReal ε)] at h9
        exact (ENNReal.add_le_add_iff_left hfin).1 h9
      have h10 : ENNReal.ofReal (2 * α) ≤ ENNReal.ofReal (2 * ε) := by
        refine (h1.trans h6).trans ?_
        rw [two_mul ε, ENNReal.ofReal_add hε.le hε.le]
        exact add_le_add_right ((m2 n).trans h8) _
      exact absurd ((ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h10) (by linarith)

/-- The main bead counts if the rest is short. -/
theorem le_count (hα : 0 < α) (hαβ : α < β) (F : D1Bead → ℝ≥0∞) {r : RawChain D1Bead}
    (h : lens2 γ (fields r) ∈ sq2 α β) (hr : r ∉ Tail γ α β ε) : F (mainBead γ r) ≤ count γ F (smallRest γ α β ε) r := by
  obtain ⟨h1, h2, h3⟩ := basic hα hαβ h
  obtain ⟨m1, -, -⟩ := mainIdx_spec h2 h3
  rcases hn : r (mainIdx γ (fields r)) with _ | x
  · rw [fields_none hn] at m1; simp at m1
  · refine le_trans ?_ (ENNReal.le_tsum (mainIdx γ (fields r)))
    have h4 : restLen γ (fields r) ≤ ENNReal.ofReal ε := not_lt.1 fun h5 => hr ⟨h, h5⟩
    rw [hn, Option.elim_some, main_eq r hn, smallRest, indicator_of_mem, Pi.one_apply, mul_one]
    refine ⟨h, ?_⟩
    show tper γ (fields r) ≤ _
    rw [tper_split, perim_some hn, add_comm]
    exact add_le_add_left h4 _

/-! ## The integral over the big chain -/

theorem measurable_lens2 (hl : ∀ s, Measurable (len γ s)) : Measurable (lens2 γ) :=
  (measurable_tot (hl .left)).prodMk (measurable_tot (hl .right))

theorem measurable_fields : Measurable (fields : RawChain D1Bead → RawChain HField) :=
  measurable_pi_iff.2 fun n => (measurable_option_map (measurable_fst.prodMk measurable_snd.fst)).comp (measurable_pi_apply n)

theorem measurable_count (hl : ∀ s, Measurable (len γ s)) {f : D1Bead → ℝ≥0∞} (hf : Measurable f)
    {g : HField × (ℝ≥0∞ × ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) : Measurable (count γ f g) := by
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun q : (ℝ × D1Bead) × RawChain D1Bead => f q.1.2 * g (q.1.2.1, lens2 γ (fields q.2)) :=
    (hf.comp measurable_fst.snd).mul (hg.comp (measurable_fst.snd.fst.prodMk (((measurable_lens2 hl).comp measurable_fields).comp measurable_snd)))
  have h0 : Measurable fun r : RawChain D1Bead => ((r n, r) : Option (ℝ × D1Bead) × RawChain D1Bead) :=
    Measurable.prodMk (measurable_pi_apply n) measurable_id
  have h2 := (S04J0.measurable_elim (0 : ℝ≥0∞) h1).comp ((S15O1.measurable_option_pair (X := ℝ × D1Bead) (Y := RawChain D1Bead)).comp h0)
  convert h2 using 1
  funext r
  simp only [Function.comp_apply]
  cases r n <;> rfl

theorem fields_attach (r : RawChain HField) (c : ℕ → Fin 1 → Curve) : fields (attach (r, c)) = r := by
  funext n; simp only [fields, RawChain.map, attach]; cases r n <;> rfl

theorem upTo_attach (u : ℝ) (r : RawChain HField) (c : ℕ → Fin 1 → Curve) : upTo u (attach (r, c)) = attach (upTo u r, c) := by
  funext n
  simp only [upTo, attach, lab]
  have e : ∀ o : Option (ℝ × HField), (Option.map Prod.fst (Option.map (fun q => (q.1, q.2, c n)) o)).getD 0 = (Option.map Prod.fst o).getD 0 := by
    intro o; cases o <;> rfl
  simp only [e]
  by_cases h : (Option.map Prod.fst (r n)).getD 0 ≤ u <;> simp only [h, ite_true, ite_false, Option.map_none]

theorem trunk_prob (hγ : NearBelow γ) : IsProbabilityMeasure (trunkLaw γ) := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hw : 0 < chainWeight γ := by unfold chainWeight; nlinarith [hγ.1, Real.sqrt_nonneg 3]
  exact S28C5.prob_adj ⟨h0, hγ.2⟩ hw hw

/-- The mean over the curve. -/
def avg (γ : ℝ) (f : D1Bead → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ c, f (h, fun _ => c) ∂trunkLaw γ

theorem lint_disks (hγ : NearBelow γ) (hl : ∀ s, Measurable (len γ s)) [SigmaFinite (beadLaw γ 2)]
    {f : D1Bead → ℝ≥0∞} (hf : Measurable f) {g : HField × (ℝ≥0∞ × ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, count γ f g r ∂disksUpTo γ =
      ∫⁻ y, ∫⁻ z, avg γ f y * g (y, z + (len γ .left y, len γ .right y)) ∂massZ (beadLaw γ 2) (fun h => (len γ .left h, len γ .right h))
        ∂beadLaw γ 2 := by
  have := trunk_prob hγ
  have p1 : IsProbabilityMeasure (oneCurve (trunkLaw γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance
  have hav : Measurable (avg γ f) := by
    refine Measurable.lintegral_prod_right' (f := fun q : HField × Curve => f (q.1, fun _ => q.2)) ?_
    exact hf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
  have hc := measurable_count hl hf hg
  have hp : Measurable fun h => (len γ .left h, len γ .right h) := (hl .left).prodMk (hl .right)
  have ew : chainLaw γ (2 * chainWeight γ) = PC (beadLaw γ 2) := by
    unfold chainLaw PC
    have : γ ^ 2 - 2 * chainWeight γ = 2 := by unfold chainWeight; ring
    simp only [this]
  have e1 : ∀ (u : ℝ) (r : RawChain HField), ∫⁻ c, count γ f g (upTo u (attach (r, c))) ∂(Measure.infinitePi fun _ : ℕ => oneCurve (trunkLaw γ)) =
      ∑' n, (upTo u r n).elim 0 fun q => avg γ f q.2 * g (q.2, lens2 γ (upTo u r)) := by
    intro u r
    simp only [upTo_attach, count, fields_attach]
    have hterm : ∀ n, (fun c : ℕ → Fin 1 → Curve => (attach (upTo u r, c) n).elim 0 fun x => f x.2 * g (x.2.1, lens2 γ (upTo u r))) =
        fun c => (upTo u r n).elim 0 fun q => f (q.2, c n) * g (q.2, lens2 γ (upTo u r)) := by
      intro n; funext c; simp only [attach]; cases upTo u r n <;> rfl
    have hfc : ∀ (h : HField) (n : ℕ), Measurable fun c : ℕ → Fin 1 → Curve => f (h, c n) := fun h n =>
      hf.comp (measurable_const.prodMk (measurable_pi_apply n))
    rw [lintegral_tsum fun n => by
      rw [hterm n]
      rcases upTo u r n with _ | q
      · exact aemeasurable_const
      · exact ((hfc q.2 n).mul_const _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [hterm n]
    rcases upTo u r n with _ | q
    · simp
    · simp only [Option.elim_some]
      rw [lintegral_mul_const _ (hfc q.2 n)]
      congr 1
      have h2 := (measurePreserving_eval_infinitePi (fun _ : ℕ => oneCurve (trunkLaw γ)) n).lintegral_comp
        (f := fun d : Fin 1 → Curve => f (q.2, d)) (hf.comp (measurable_const.prodMk measurable_id))
      refine h2.trans ?_
      unfold oneCurve avg
      exact lintegral_map (f := fun d : Fin 1 → Curve => f (q.2, d)) (hf.comp (measurable_const.prodMk measurable_id)) (measurable_pi_iff.2 fun _ => measurable_id)
  have hm := mecke_chain (ν := beadLaw γ 2) hp (g := fun q => avg γ f q.1 * g q) ((hav.comp measurable_fst).mul hg)
  refine Eq.trans ?_ hm
  have ma : Measurable (attach (U := hWin) (n := 1)) := S15O1.measurable_attach
  have mu : Measurable fun q : ℝ × RawChain D1Bead => count γ f g (upTo q.1 q.2) := hc.comp measurable_upTo
  unfold disksUpTo disksLaw
  rw [lintegral_map hc measurable_upTo, lintegral_prod _ mu.aemeasurable]
  refine lintegral_congr fun u => ?_
  have mv : Measurable fun q : RawChain D1Bead => count γ f g (upTo u q) := mu.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map mv ma, lintegral_prod (fun q => count γ f g (upTo u (attach q))) (mv.comp ma).aemeasurable, ew]
  exact lintegral_congr fun r => e1 u r

end CriticalFK.P287
