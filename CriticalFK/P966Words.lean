import CriticalFK.P562RawMass
import CriticalFK.P1505Free
import CriticalFK.P574Blocks
import CriticalFK.P163FinitePath
import CriticalFK.P163JumpIntensity

/-! P966: the law of one list of the first reference stage. Its length has the positive Gaussian weight, its letters are
independent. An event of the list is compared with an event of one infinite independent sequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P966
open I01

section lists
variable {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] (ρ : Measure S)

/-- The weight of a list with independent letters and random length. -/
def listMass (τ : ℝ) (l : List S) : ℝ≥0∞ := S13.positiveCountMass τ l.length * (l.map fun a => ρ {a}).prod

/-- The weight of all lengths. -/
def countTotal (τ : ℝ) : ℝ≥0∞ := ∑' n, S13.positiveCountMass τ n

/-- The first letters of a sequence. -/
def start (n : ℕ) (x : ℕ → S) : List S := (List.range n).map x

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem start_eq (l : List S) : {x : ℕ → S | start l.length x = l} =
    (Finset.range l.length : Set ℕ).pi fun i => {a | l[i]? = some a} := by
  ext x
  simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range]
  constructor
  · intro h i hi
    conv_lhs => rw [← h]
    simp [start, List.getElem?_range (show i < l.length from hi)]
  · intro h
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < l.length
    · rw [h i hi]; simp [start, hi]
    · simp [start, hi]

theorem start_measurable (n : ℕ) (l : List S) : MeasurableSet {x : ℕ → S | start n x = l} := by
  by_cases h : l.length = n
  · subst h
    rw [start_eq]
    exact .pi (Finset.countable_toSet _) fun i _ => (Set.to_countable _).measurableSet
  · have : {x : ℕ → S | start n x = l} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl; simp [start] at h
    rw [this]; exact .empty

variable [IsProbabilityMeasure ρ]

theorem start_prob (n : ℕ) (l : List S) : P574.iid ρ ℕ {x | start n x = l} =
    if l.length = n then (l.map fun a => ρ {a}).prod else 0 := by
  split_ifs with h
  · subst h
    rw [start_eq, P574.iid, Measure.infinitePi_pi _ fun i _ => (Set.to_countable _).measurableSet,
      ← List.ofFn_getElem_eq_map, List.prod_ofFn, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ext a; simp [eq_comm]
  · have : {x : ℕ → S | start n x = l} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl; simp [start] at h
    rw [this, measure_empty]

theorem list_sum (τ : ℝ) (E : Set (List S)) : ∑' l, E.indicator (listMass ρ τ) l =
    ∑' n, S13.positiveCountMass τ n * P574.iid ρ ℕ {x | start n x ∈ E} := by
  have h1 : ∀ n, P574.iid ρ ℕ {x | start n x ∈ E} = ∑' l, E.indicator (fun l => P574.iid ρ ℕ {x | start n x = l}) l := by
    intro n
    have e : {x : ℕ → S | start n x ∈ E} = ⋃ l ∈ E, {x | start n x = l} := by ext x; simp
    rw [e, measure_biUnion E.to_countable, tsum_subtype E fun l => P574.iid ρ ℕ {x | start n x = l}]
    · intro a _ b _ hab
      exact disjoint_left.2 fun x hx hy => hab (hx.symm.trans hy)
    · exact fun l _ => start_measurable n l
  simp only [h1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  by_cases hl : l ∈ E
  · simp only [indicator_of_mem hl, start_prob]
    rw [tsum_eq_single l.length fun n hn => by rw [ite_eq_right (Ne.symm hn), mul_zero], ite_eq_left rfl]
    rfl
  · simp [indicator_of_notMem hl]

theorem list_total (τ : ℝ) : ∑' l, listMass ρ τ l = countTotal τ := by
  have := list_sum ρ τ univ
  simpa [countTotal] using this
end lists

/-! ### Lengths -/

theorem total_lower {τ : ℝ} (hτ : 2 ≤ τ) : ENNReal.ofReal (Real.exp (-1 / 2) * (τ / 2)) ≤ countTotal τ := by
  have h1 : ∀ n ∈ Finset.Icc 1 ⌊τ⌋₊, ENNReal.ofReal (Real.exp (-1 / 2)) ≤ S13.positiveCountMass τ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    rw [S13.positiveCountMass, ite_eq_right (by omega)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 : (n : ℝ) ≤ τ := (Nat.cast_le.2 h2).trans (Nat.floor_le (by linarith))
    have h4 : (n : ℝ) / τ ≤ 1 := (div_le_one (by linarith)).2 h3
    have h5 : 0 ≤ (n : ℝ) / τ := by positivity
    nlinarith
  calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊τ⌋₊, ENNReal.ofReal (Real.exp (-1 / 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm (Real.exp _),
          ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_natCast]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have := Nat.lt_floor_add_one τ
        linarith
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊τ⌋₊, S13.positiveCountMass τ n := Finset.sum_le_sum h1
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- The constant of the tail of a length. -/
def tailC : ℝ := 8 * Real.exp 2 * Real.exp (1 / 2)

theorem count_tail {τ : ℝ} (hτ : 2 ≤ τ) (R : ℝ) : ∑' n : ℕ, (if (n : ℝ) ≤ R * τ then 0 else S13.positiveCountMass τ n) ≤
    ENNReal.ofReal (tailC * Real.exp (-R / 2)) * countTotal τ := by
  have h1 : ∀ n : ℕ, (if (n : ℝ) ≤ R * τ then 0 else S13.positiveCountMass τ n) ≤
      ENNReal.ofReal (Real.exp (-R / 2)) * P1505.wideCount τ n := by
    intro n
    split_ifs with h
    · exact zero_le
    · exact P1505.count_gain τ n R ((lt_div_iff₀ (by linarith)).2 (not_le.1 h))
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  calc _ ≤ ENNReal.ofReal (Real.exp (-R / 2)) * ENNReal.ofReal (4 * Real.exp 2 * τ) :=
        mul_le_mul_right (P1505.wideCount_sum τ (by linarith)) _
    _ = ENNReal.ofReal (tailC * Real.exp (-R / 2)) * ENNReal.ofReal (Real.exp (-1 / 2) * (τ / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by unfold tailC; positivity)]
        congr 1
        have : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        unfold tailC
        linear_combination (-(4 * Real.exp 2 * Real.exp (-R / 2) * τ)) * this
    _ ≤ _ := mul_le_mul_right (total_lower hτ) _

/-- **An event of the list from an event of the sequence.** -/
theorem list_tail {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] (ρ : Measure S)
    [IsProbabilityMeasure ρ] {τ : ℝ} (hτ : 2 ≤ τ) (R : ℝ) {E : Set (List S)} {B : Set (ℕ → S)}
    (h : ∀ n : ℕ, (n : ℝ) ≤ R * τ → ∀ x ∉ B, start n x ∉ E) :
    ∑' l, E.indicator (listMass ρ τ) l ≤ (P574.iid ρ ℕ B + ENNReal.ofReal (tailC * Real.exp (-R / 2))) * countTotal τ := by
  rw [list_sum, add_mul]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun n => P574.iid ρ ℕ B * S13.positiveCountMass τ n +
    if (n : ℝ) ≤ R * τ then 0 else S13.positiveCountMass τ n) fun n => ?_) ?_
  · split_ifs with hn
    · rw [add_zero, mul_comm]
      exact mul_le_mul_left (measure_mono fun x hx => by_contra fun hB => h n hn x hB hx) _
    · exact ((mul_le_mul_right prob_le_one _).trans_eq (mul_one _)).trans le_add_self
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add le_rfl (count_tail hτ R)

/-! ### The first stage -/

abbrev DecoStep := S08.RawMove × StepDecoration

def decoMass (z : DecoStep) : ℝ≥0∞ :=
  ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) * stepDecorationMass z.1 z.2

/-- The law of one decorated step. -/
def decoLaw : Measure DecoStep := S13.atomicLaw decoMass

/-- The law of one geometric run. -/
def geoLaw : Measure ℕ := S13.atomicLaw S13.geometricRunMass

theorem atomic_single {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] (w : A → ℝ≥0∞) (a : A) :
    S13.atomicLaw w {a} = w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a fun b hb => by simp [hb]]
  simp

theorem atomic_apply {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (w : A → ℝ≥0∞) (E : Set A) :
    S13.atomicLaw w E = ∑' a, E.indicator w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ E.to_countable.measurableSet]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ E <;> simp [h, Measure.dirac_apply' _ E.to_countable.measurableSet]

theorem step_holds : S08.E5_1 := P161.E5_1_of P73.E3_3_of

instance : IsProbabilityMeasure decoLaw := ⟨by rw [decoLaw, P309.atomicLaw_univ]; exact P562.decorated_step_sum step_holds⟩
instance : IsProbabilityMeasure geoLaw := ⟨by rw [geoLaw, P309.atomicLaw_univ]; exact P309.geometricRunMass_sum⟩

theorem sweeps_sum {S : Type} {s : ℕ} (u : Fin s → List S → ℝ≥0∞) :
    ∑' a : (Σ len : Fin s → ℕ, ∀ i, Fin (len i) → S), ∏ i, u i (List.ofFn (a.2 i)) = ∏ i, ∑' l, u i l := by
  rw [ENNReal.tsum_sigma']
  calc _ = ∑' len : Fin s → ℕ, ∏ i, ∑' w : Fin (len i) → S, u i (List.ofFn w) :=
        tsum_congr fun len => P562.tsum_fin_dependent_prod fun i (w : Fin (len i) → S) => u i (List.ofFn w)
    _ = ∏ i, ∑' n, ∑' w : Fin n → S, u i (List.ofFn w) :=
        P309.tsum_fin_prod s fun i n => ∑' w : Fin n → S, u i (List.ofFn w)
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [← List.equivSigmaTuple.symm.tsum_eq (u i), ENNReal.tsum_sigma']; rfl

theorem chunks_sum {t : ℕ} (v : Fin t → ℕ → List ℕ → ℝ≥0∞) :
    ∑' a : (Σ _ : Fin t → ℕ, Fin t → List ℕ), ∏ j, v j (a.1 j) (a.2 j) = ∏ j, ∑' n, ∑' r, v j n r := by
  rw [ENNReal.tsum_sigma']
  exact (tsum_congr fun n : Fin t → ℕ => P309.tsum_fin_prod t fun j r => v j (n j) r).trans
    (P309.tsum_fin_prod t fun j n => ∑' r, v j n r)

/-- The law of the first stage. -/
def stageLaw (s t : ℕ) (P : ℝ) : Measure (ReferenceRaw s t) :=
  S13.normalizeOr (referenceCemetery s t) (S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P))

def runMass (P : ℝ) (n : ℕ) (r : List ℕ) : ℝ≥0∞ := S13.positiveCountMass P n * S13.chunkMass n r

theorem stage_mass {s t : ℕ} (P : ℝ) (a : ReferenceRaw s t) : S13.rawReferenceMass stepDecorationMass P a =
    (∏ i, listMass decoLaw (F05.peelingTime P) (List.ofFn (a.1.2 i))) * ∏ j, runMass P (a.2.1 j) (a.2.2 j) := by
  unfold S13.rawReferenceMass runMass
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [listMass, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (atomic_single decoMass _).symm

theorem run_sum (P : ℝ) (E : Set (List ℕ)) :
    ∑' n, ∑' r, (if r ∈ E ∨ r.length ≠ n then runMass P n r else 0) = ∑' r, E.indicator (listMass geoLaw P) r := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single r.length fun n hn => by simp [runMass, S13.chunkMass, Ne.symm hn]]
  by_cases h : r ∈ E
  · simp only [h, true_or, ite_true, indicator_of_mem, runMass, S13.chunkMass, listMass]
    congr 3
    exact funext fun a => (atomic_single S13.geometricRunMass a).symm
  · simp [h]

theorem run_total (P : ℝ) : ∑' n, ∑' r, runMass P n r = countTotal P := by
  rw [← list_total geoLaw P]
  simpa using run_sum P univ

theorem total_pos {τ : ℝ} (h : 0 < τ) : countTotal τ ≠ 0 := (P308.D7_14_counts_of _ h).1.ne'
theorem total_top {τ : ℝ} (h : 0 < τ) : countTotal τ ≠ ⊤ := (P308.D7_14_counts_of _ h).2.ne

theorem stage_total {s t : ℕ} (P : ℝ) : ∑' a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass P a =
    (∏ _i : Fin s, countTotal (F05.peelingTime P)) * ∏ _j : Fin t, countTotal P := by
  simp only [stage_mass]
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [sweeps_sum fun _ => listMass decoLaw (F05.peelingTime P), chunks_sum fun _ => runMass P]
  simp only [list_total, run_total]

/-- A weighted event is an event of the normalized law. -/
theorem stage_le {s t : ℕ} {P : ℝ} (hP : 1 < P) {E : Set (ReferenceRaw s t)} {δ : ℝ≥0∞}
    (h : ∑' a, E.indicator (S13.rawReferenceMass stepDecorationMass P) a ≤
      δ * ((∏ _i : Fin s, countTotal (F05.peelingTime P)) * ∏ _j : Fin t, countTotal P)) : stageLaw s t P E ≤ δ := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  set Z := (∏ _i : Fin s, countTotal (F05.peelingTime P)) * ∏ _j : Fin t, countTotal P with hZ
  have h0 : Z ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hT)
    (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hP0)
  have h1 : Z ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => total_top hT) (ENNReal.prod_ne_top fun _ _ => total_top hP0)
  have hu : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ = Z := by
    rw [P309.atomicLaw_univ, stage_total]
  rw [stageLaw, S13.normalizeOr, hu, ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, atomic_apply, smul_eq_mul]
  calc _ ≤ Z⁻¹ * (δ * Z) := mul_le_mul_right h _
    _ = δ := by rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 h1, mul_one]

/-- **One sweep of the first stage.** -/
theorem stage_sweep {s t : ℕ} {P : ℝ} (hP : 1 < P) (i : Fin s) {E : Set (List DecoStep)} {δ : ℝ≥0∞}
    (h : ∑' l, E.indicator (listMass decoLaw (F05.peelingTime P)) l ≤ δ * countTotal (F05.peelingTime P)) :
    stageLaw s t P {a | List.ofFn (a.1.2 i) ∈ E} ≤ δ := by
  refine stage_le hP ?_
  let u : Fin s → List DecoStep → ℝ≥0∞ := fun k =>
    if k = i then E.indicator (listMass decoLaw (F05.peelingTime P)) else listMass decoLaw (F05.peelingTime P)
  have h1 : ∀ a : ReferenceRaw s t, {a : ReferenceRaw s t | List.ofFn (a.1.2 i) ∈ E}.indicator
      (S13.rawReferenceMass stepDecorationMass P) a ≤
      (∏ k, u k (List.ofFn (a.1.2 k))) * ∏ j, runMass P (a.2.1 j) (a.2.2 j) := by
    intro a
    by_cases ha : List.ofFn (a.1.2 i) ∈ E
    · rw [indicator_of_mem (show a ∈ {a : ReferenceRaw s t | List.ofFn (a.1.2 i) ∈ E} from ha), stage_mass]
      refine mul_le_mul_left (le_of_eq (Finset.prod_congr rfl fun k _ => ?_)) _
      by_cases hk : k = i
      · subst hk; simp [u, ha]
      · simp [u, hk]
    · rw [indicator_of_notMem (show a ∉ {a : ReferenceRaw s t | List.ofFn (a.1.2 i) ∈ E} from ha)]; exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [sweeps_sum u, chunks_sum fun _ => runMass P]
  simp only [run_total]
  rw [← mul_assoc]
  refine mul_le_mul_left (P1505.prod_gain _ _ (fun k => ?_) i _ (by simpa [u] using h)) _
  rw [← list_total decoLaw]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases hk : k = i
  · simp only [u, hk, ite_true]; exact indicator_le_self _ _ _
  · simp [u, hk]

/-- **One chunk of the first stage.** -/
theorem stage_chunk {s t : ℕ} {P : ℝ} (hP : 1 < P) (j : Fin t) {E : Set (List ℕ)} {δ : ℝ≥0∞}
    (h : ∑' l, E.indicator (listMass geoLaw P) l ≤ δ * countTotal P) :
    stageLaw s t P {a | a.2.2 j ∈ E ∨ (a.2.2 j).length ≠ a.2.1 j} ≤ δ := by
  refine stage_le hP ?_
  let v : Fin t → ℕ → List ℕ → ℝ≥0∞ := fun k n r =>
    if k = j then (if r ∈ E ∨ r.length ≠ n then runMass P n r else 0) else runMass P n r
  have h1 : ∀ a : ReferenceRaw s t, {a : ReferenceRaw s t | a.2.2 j ∈ E ∨ (a.2.2 j).length ≠ a.2.1 j}.indicator
      (S13.rawReferenceMass stepDecorationMass P) a ≤
      (∏ k, listMass decoLaw (F05.peelingTime P) (List.ofFn (a.1.2 k))) * ∏ k, v k (a.2.1 k) (a.2.2 k) := by
    intro a
    by_cases ha : a.2.2 j ∈ E ∨ (a.2.2 j).length ≠ a.2.1 j
    · rw [indicator_of_mem (show a ∈ {a : ReferenceRaw s t | a.2.2 j ∈ E ∨ (a.2.2 j).length ≠ a.2.1 j} from ha), stage_mass]
      refine mul_le_mul_right (le_of_eq (Finset.prod_congr rfl fun k _ => ?_)) _
      by_cases hk : k = j
      · subst hk; simp only [v, ite_true, ite_eq_left ha]
      · simp [v, hk]
    · rw [indicator_of_notMem (show a ∉ {a : ReferenceRaw s t | a.2.2 j ∈ E ∨ (a.2.2 j).length ≠ a.2.1 j} from ha)]
      exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [sweeps_sum fun _ => listMass decoLaw (F05.peelingTime P), chunks_sum v]
  simp only [list_total]
  rw [mul_left_comm]
  refine mul_le_mul_right (P1505.prod_gain _ _ (fun k => ?_) j _ ?_) _
  · rw [← run_total]
    refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun r => ?_
    by_cases hk : k = j
    · simp only [v, hk, ite_true]; split_ifs
      · exact le_rfl
      · exact zero_le
    · simp [v, hk]
  · simp only [v, ite_true]
    rw [run_sum]; exact h

end CriticalFK.P966
