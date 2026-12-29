import CriticalFK.I01DefsReference
import CriticalFK.P309Raw
import CriticalFK.P309Gaussian
import CriticalFK.P309Fiber

/-! P1402: the first stage of a block with the size-biased first run (K32). Sums of the block mass which
are weighted chunk by chunk depend on the conditional means of the weights given the sizes only
(`raw_mono`). The bias has mean 1, so masses of events of words and sizes do not change (`block_event`). -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1402
open I01

abbrev Words (s : ℕ) := Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration

/-- The mass of the first stage of one block, as in `localReferenceRecipe`. -/
def blockMass {k : ℕ} (l : ReferenceLayout k) (P : ℝ)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) : ℝ≥0∞ :=
  S13.rawReferenceMass stepDecorationMass P a * headBias l a

theorem first_run_sum : ∑' a : ℕ, S13.geometricRunMass a * (((a : ℝ≥0∞) + 1) / 2) = 1 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have h2 := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (((a : ℝ) + 1) / 2)) 1 := by
    have h3 := (h1.add h2).mul_left (1 / 4)
    have e : (1 / 4 : ℝ) * (1 / 2 / (1 - 1 / 2) ^ 2 + (1 - 1 / 2)⁻¹) = 1 := by norm_num
    rw [e] at h3
    have e' : (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (((a : ℝ) + 1) / 2)) =
        fun a : ℕ => 1 / 4 * ((a : ℝ) * (1 / 2) ^ a + (1 / 2) ^ a) :=
      funext fun a => by rw [pow_succ]; ring
    rw [e']; exact h3
  have hE := ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) h.summable
  rw [h.tsum_eq, ENNReal.ofReal_one] at hE
  refine Eq.trans ?_ hE.symm
  refine tsum_congr fun a => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast]
  simp [S03.geometricMass]

/-- A weight of the first run and a weight of the others. -/
theorem head_sum (g : ℕ → ℝ≥0∞) (f : List ℕ → ℝ≥0∞) (n d : ℕ) :
    ∑' r : List ℕ, S13.chunkMass (n + 1) r * (g (r.headD d) * f r.tail) =
      (∑' a, S13.geometricRunMass a * g a) * ∑' r, S13.chunkMass n r * f r := by
  rw [P161.tsum_list_cons _ (by simp [S13.chunkMass])]
  have h : ∀ (a : ℕ) (w : List ℕ),
      S13.chunkMass (n + 1) (a :: w) * (g ((a :: w).headD d) * f (a :: w).tail) =
      S13.geometricRunMass a * g a * (S13.chunkMass n w * f w) := by
    intro a w
    by_cases hw : w.length = n
    · simp only [S13.chunkMass, List.length_cons, hw, ite_true, List.map_cons, List.prod_cons,
        List.headD_cons, List.tail_cons]
      ring
    · simp [S13.chunkMass, hw]
  simp_rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem head_mean {g : ℕ → ℝ≥0∞} (hg : ∑' a, S13.geometricRunMass a * g a = 1) (n d : ℕ) :
    ∑' r : List ℕ, S13.chunkMass (n + 1) r * g (r.headD d) = 1 := by
  have h := head_sum g (fun _ => 1) n d
  simpa [hg, P309.D7_14_raw_of.1 n] using h

/-- The factor of one chunk. -/
def runFactor (h : Prop) (r : List ℕ) : ℝ≥0∞ := if h then ((r.headD 0 : ℝ≥0∞) + 1) / 2 else 1

theorem headBias_eq {k : ℕ} (l : ReferenceLayout k)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    headBias l a = ∏ j, runFactor (l.chunks[j] ∈ l.heads) (a.2.2 j) := by
  unfold headBias runFactor
  exact Finset.prod_congr rfl fun j _ => by congr

/-- The factor has mean 1 for every nonempty chunk. -/
theorem runFactor_mean (h : Prop) {n : ℕ} (hn : n ≠ 0) :
    ∑' r : List ℕ, S13.chunkMass n r * runFactor h r = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  unfold runFactor
  by_cases hh : h
  · simp only [hh, ite_true]
    exact head_mean (g := fun a => ((a : ℝ≥0∞) + 1) / 2) first_run_sum m 0
  · simp only [hh, ite_false, mul_one]; exact P309.D7_14_raw_of.1 _

theorem runFactor_ge (h : Prop) (r : List ℕ) : 2⁻¹ ≤ runFactor h r := by
  unfold runFactor
  split_ifs
  · rw [ENNReal.div_eq_inv_mul]
    calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact le_add_self
  · exact ENNReal.inv_le_one.2 (by norm_num)

theorem headBias_ge {k : ℕ} (l : ReferenceLayout k)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    (2⁻¹ : ℝ≥0∞) ^ l.chunks.length ≤ headBias l a := by
  rw [headBias_eq]
  have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin l.chunks.length)))
    fun j _ => runFactor_ge (l.chunks[j] ∈ l.heads) (a.2.2 j)
  simpa using this

theorem headBias_ne_zero {k : ℕ} (l : ReferenceLayout k)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) : headBias l a ≠ 0 := fun h => by
  have := headBias_ge l a
  rw [h] at this
  exact pow_ne_zero _ (by simp) (le_antisymm this zero_le)

/-- A common upper bound of the plain and of the biased run weight, with mean 1. -/
def mixFactor (r : List ℕ) : ℝ≥0∞ := ((r.headD 1 : ℝ≥0∞) + 3) / 4

theorem mixFactor_mean (n : ℕ) : ∑' r : List ℕ, S13.chunkMass n r * mixFactor r = 1 := by
  cases n with
  | zero =>
    rw [tsum_eq_single [] fun r hr => by simp [S13.chunkMass, hr]]
    rw [S13.chunkMass_empty, one_mul, mixFactor, List.headD_nil, Nat.cast_one,
      show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  | succ n =>
    refine head_mean (g := fun a => ((a : ℝ≥0∞) + 3) / 4) ?_ n 1
    have e : ∀ a : ℕ, S13.geometricRunMass a * (((a : ℝ≥0∞) + 3) / 4) =
        2⁻¹ * (S13.geometricRunMass a * (((a : ℝ≥0∞) + 1) / 2)) + 2⁻¹ * S13.geometricRunMass a := by
      intro a
      have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
      have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
      rw [div_eq_mul_inv, div_eq_mul_inv, h4]
      calc _ = S13.geometricRunMass a * (((a : ℝ≥0∞) + 1) * (2⁻¹ * 2⁻¹) + (2 * 2⁻¹) * 2⁻¹) := by ring
        _ = _ := by rw [h2]; ring
    simp_rw [e]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, first_run_sum,
      P309.geometricRunMass_sum, mul_one]
    exact ENNReal.inv_two_add_inv_two

theorem runFactor_le (h : Prop) (n : ℕ) (r : List ℕ) :
    S13.chunkMass n r * runFactor h r ≤ 2 * (S13.chunkMass n r * mixFactor r) := by
  have h4 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have e : 2 * mixFactor r = ((r.headD 1 : ℝ≥0∞) + 3) * 2⁻¹ := by
    rw [mixFactor, div_eq_mul_inv, mul_left_comm, h4]
  have : runFactor h r ≤ 2 * mixFactor r := by
    rw [e]
    unfold runFactor
    split_ifs
    · rw [div_eq_mul_inv]
      gcongr
      · cases r <;> simp
      · norm_num
    · calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
        _ ≤ _ := by
          gcongr
          exact le_trans (by norm_num) (le_add_self (a := (3 : ℝ≥0∞)))
  calc _ ≤ S13.chunkMass n r * (2 * mixFactor r) := by gcongr
    _ = _ := by ring

/-- Weights of the runs count through their means given the sizes. -/
theorem raw_mono {s t : ℕ} (P : ℝ) (g g' : Fin t → ℕ → List ℕ → ℝ≥0∞)
    (h : ∀ j n, n ≠ 0 → ∑' r, S13.chunkMass n r * g j n r ≤ ∑' r, S13.chunkMass n r * g' j n r)
    (G : Words s → (Fin t → ℕ) → ℝ≥0∞) :
    ∑' a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass P a *
        (∏ j, g j (a.2.1 j) (a.2.2 j)) * G a.1 a.2.1 ≤
      ∑' a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass P a *
        (∏ j, g' j (a.2.1 j) (a.2.2 j)) * G a.1 a.2.1 := by
  let fw (w : Words s) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (w.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w.2 i k).1) *
        stepDecorationMass (w.2 i k).1 (w.2 i k).2
  have e : ∀ (g : Fin t → ℕ → List ℕ → ℝ≥0∞), ∑' a : ReferenceRaw s t,
      S13.rawReferenceMass stepDecorationMass P a * (∏ j, g j (a.2.1 j) (a.2.2 j)) * G a.1 a.2.1 =
      ∑' w : Words s, ∑' n : Fin t → ℕ, fw w * G w n *
        ∏ j, (S13.positiveCountMass P (n j) * ∑' r, S13.chunkMass (n j) r * g j (n j) r) := by
    intro g
    change ∑' a : Words s × (Σ _ : Fin t → ℕ, Fin t → List ℕ), _ = _
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun w => ?_
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    simp_rw [← ENNReal.tsum_mul_left (a := S13.positiveCountMass P _)]
    rw [← P309.tsum_fin_prod t (fun j r =>
      S13.positiveCountMass P (n j) * (S13.chunkMass (n j) r * g j (n j) r)), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    change fw w * (∏ j, S13.positiveCountMass P (n j) * S13.chunkMass (n j) (r j)) *
      (∏ j, g j (n j) (r j)) * G w n = _
    simp only [Finset.prod_mul_distrib]
    ring
  rw [e g, e g']
  refine ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun n => ?_
  refine mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => ?_)
  by_cases hn : n j = 0
  · rw [hn, S13.positiveCountMass_zero, zero_mul]; exact zero_le
  · exact mul_le_mul' le_rfl (h j _ hn)

/-- The bias is not seen by weights of the words and of the sizes. -/
theorem biased_sum {k : ℕ} (l : ReferenceLayout k) (P : ℝ)
    (G : Words l.sweeps.length → (Fin l.chunks.length → ℕ) → ℝ≥0∞) :
    ∑' a, blockMass l P a * G a.1 a.2.1 =
      ∑' a : ReferenceRaw l.sweeps.length l.chunks.length,
        S13.rawReferenceMass stepDecorationMass P a * G a.1 a.2.1 := by
  have h1 := raw_mono P (fun j _ r => runFactor (l.chunks[j] ∈ l.heads) r) (fun _ _ _ => 1)
    (fun j n hn => by rw [runFactor_mean _ hn]; simp [P309.D7_14_raw_of.1 n]) G
  have h2 := raw_mono P (fun _ _ _ => 1) (fun j _ r => runFactor (l.chunks[j] ∈ l.heads) r)
    (fun j n hn => by rw [runFactor_mean _ hn]; simp [P309.D7_14_raw_of.1 n]) G
  simp only [Finset.prod_const_one, mul_one] at h1 h2
  simp only [blockMass, headBias_eq]
  exact le_antisymm h1 h2

theorem atomic_apply {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (S : Set A) : S13.atomicLaw w S = ∑' a, if a ∈ S then w a else 0 := by
  rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  refine tsum_congr fun a => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases ha : a ∈ S <;> simp [ha]

/-- Events of the words and of the sizes keep their mass. -/
theorem block_event {k : ℕ} (l : ReferenceLayout k) (P : ℝ)
    (T : Words l.sweeps.length → (Fin l.chunks.length → ℕ) → Prop) :
    S13.atomicLaw (blockMass l P) {a | T a.1 a.2.1} =
      S13.atomicLaw (S13.rawReferenceMass (sweeps := l.sweeps.length) (chunks := l.chunks.length)
        stepDecorationMass P) {a | T a.1 a.2.1} := by
  have h := biased_sum l P fun w n => if T w n then 1 else 0
  rw [atomic_apply, atomic_apply]
  have e : ∀ w : ReferenceRaw l.sweeps.length l.chunks.length → ℝ≥0∞,
      (∑' a, if a ∈ {a : ReferenceRaw l.sweeps.length l.chunks.length | T a.1 a.2.1} then w a else 0) =
        ∑' a, w a * if T a.1 a.2.1 then 1 else 0 := fun w =>
    tsum_congr fun a => by by_cases ha : T a.1 a.2.1 <;> simp [ha]
  rw [e, e]
  exact h

/-- The same for a set which does not see the runs. -/
theorem block_sees {k : ℕ} (l : ReferenceLayout k) (P : ℝ)
    (S : Set (ReferenceRaw l.sweeps.length l.chunks.length))
    (hS : ∀ a a', a.1 = a'.1 → a.2.1 = a'.2.1 → a ∈ S → a' ∈ S) :
    S13.atomicLaw (blockMass l P) S = S13.atomicLaw (S13.rawReferenceMass (sweeps := l.sweeps.length)
      (chunks := l.chunks.length) stepDecorationMass P) S := by
  have e : S = {a | ∃ a' ∈ S, a'.1 = a.1 ∧ a'.2.1 = a.2.1} := by
    ext a
    exact ⟨fun h => ⟨a, h, rfl, rfl⟩, fun ⟨a', h, h1, h2⟩ => hS a' a h1 h2 h⟩
  rw [e]
  exact block_event l P fun w n => ∃ a' ∈ S, a'.1 = w ∧ a'.2.1 = n

/-- The normalizer of the first stage does not change. -/
theorem block_total {k : ℕ} (l : ReferenceLayout k) (P : ℝ) :
    S13.atomicLaw (blockMass l P) univ =
      S13.atomicLaw (S13.rawReferenceMass (sweeps := l.sweeps.length) (chunks := l.chunks.length)
        stepDecorationMass P) univ := by
  simpa using block_event l P fun _ _ => True

/-- Mass of any event against the common upper weight. -/
theorem block_le_mix {k : ℕ} (l : ReferenceLayout k) (P : ℝ)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    blockMass l P a ≤ 2 ^ l.chunks.length *
      (S13.rawReferenceMass stepDecorationMass P a * ∏ j, mixFactor (a.2.2 j)) := by
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin l.chunks.length))) fun j _ =>
    runFactor_le (l.chunks[j] ∈ l.heads) (a.2.1 j) (a.2.2 j)
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, S13.rawReferenceMass stepDecorationMass P a =
      W * ∏ j, S13.positiveCountMass P (a.2.1 j) * S13.chunkMass (a.2.1 j) (a.2.2 j) := ⟨_, rfl⟩
  rw [blockMass, headBias_eq, hW]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h ⊢
  calc _ = W * (∏ j, S13.positiveCountMass P (a.2.1 j)) * ((∏ j, S13.chunkMass (a.2.1 j) (a.2.2 j)) *
        ∏ j, runFactor (l.chunks[j] ∈ l.heads) (a.2.2 j)) := by ring
    _ ≤ _ := mul_le_mul_right h _
    _ = _ := by ring

end CriticalFK.P1402
