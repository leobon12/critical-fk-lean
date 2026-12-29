import CriticalFK.P512Pair
import CriticalFK.P509Laws
import CriticalFK.P574Assemble

/-! P512: the letters of the main word on both sides of an interior base. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

/-- Letters after the base `m`. -/
def future (z : FiniteBalancedSample) (m i : ℕ) : RawMove := z.increment (m+i)
/-- Letters before the base `m`, read backwards. -/
def past (z : FiniteBalancedSample) (m i : ℕ) : RawMove :=
  if i < m then z.increment (m-1-i) else (.left,0)
/-- Both in one sequence. -/
def tape (z : FiniteBalancedSample) (m i : ℕ) : RawMove :=
  if i % 2 = 0 then future z m (i/2) else past z m (i/2)

lemma evens_tape (z : FiniteBalancedSample) (m : ℕ) : evens (tape z m) = future z m := by
  funext i
  have h1 : 2*i % 2 = 0 := by omega
  have h2 : 2*i/2 = i := by omega
  simp only [evens, tape, h1, h2, ite_true]

lemma odds_tape (z : FiniteBalancedSample) (m : ℕ) : odds (tape z m) = past z m := by
  funext i
  have h1 : ¬ (2*i+1) % 2 = 0 := by omega
  have h2 : (2*i+1)/2 = i := by omega
  simp only [odds, tape, h1, h2, ite_false]

lemma path_eq (z : FiniteBalancedSample) (t : ℤ) (a : Fin 2) :
    z.path t a = walk z.increment t.toNat a := rfl

lemma path_future (z : FiniteBalancedSample) (m k : ℕ) (a : Fin 2) :
    z.path (m + k) a - z.path m a = walk (future z m) k a := by
  have h1 : ((m:ℤ) + k).toNat = m + k := by omega
  have h2 : (m:ℤ).toNat = m := by omega
  rw [path_eq, path_eq, h1, h2, walk_shift]; rfl

lemma path_past (z : FiniteBalancedSample) (m k : ℕ) (a : Fin 2) :
    z.path (m - k) a - z.path m a = -walk (past z m) k a := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have hw : walk (past z m) (k+1) a = walk (past z m) k a + moveCoord (past z m k) a :=
      Finset.sum_range_succ _ _
    rw [hw, neg_add, ← ih]
    by_cases h : k < m
    · have h1 : ((m:ℤ) - k).toNat = (m-1-k) + 1 := by omega
      have h2 : ((m:ℤ) - (k+1 : ℕ)).toNat = m-1-k := by omega
      have h3 : walk z.increment ((m-1-k)+1) a = walk z.increment (m-1-k) a +
        moveCoord (z.increment (m-1-k)) a := Finset.sum_range_succ _ _
      simp only [path_eq, h1, h2, h3, past, h, ite_true]
      ring
    · have h1 : ((m:ℤ) - k).toNat = 0 := by omega
      have h2 : ((m:ℤ) - (k+1 : ℕ)).toNat = 0 := by omega
      rw [path_eq, path_eq, path_eq, h1, h2]
      simp [past, h, moveCoord]

/-- Position and cut window of both directions, the past reflected. -/
def pairObs (j κ : ℕ) (w : S20.TangentRecord) : Half × Half :=
  (((fun i => (w.offsets j true i).toReal), cut κ (w.windows j true)),
    ((fun i => -(w.offsets j false i).toReal), flip (cut κ (w.windows j false))))

lemma step_flip (t₀ : ℝ≥0) (f g : ℕ → EuclideanSpace ℝ (Fin 2)) (h : ∀ k, f k = -g k) :
    (GMCTilings.stepPath t₀ f : VectorPath) = flip (GMCTilings.stepPath t₀ g) := by
  refine path_ext fun t => ?_
  rw [flip_apply]
  simp only [GMCTilings.stepPath]
  split_ifs with h0
  · exact h _
  · exact h 0

lemma low_floor (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : ⌊S20.windowInner j * r⌋ = (lowAt j r : ℤ) :=
  (Int.natCast_floor_eq_floor (by unfold S20.windowInner; positivity)).symm

lemma sign_false (n : ℤ) : S20.directionSign false * n = -n := by simp [S20.directionSign]
lemma sign_true (n : ℤ) : S20.directionSign true * n = n := by simp [S20.directionSign]

lemma window_future (z : FiniteBalancedSample) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ) :
    (S20.observeTangent z.path m r P).windows j true = win r P (lowAt j r) (future z m) := by
  unfold S20.observeTangent win
  dsimp only
  rw [low_floor j hr]
  congr 1; funext k; congr 1; funext a
  have h1 := path_future z m (lowAt j r + k) a
  have h2 := path_future z m (lowAt j r) a
  rw [Nat.cast_add] at h1
  rw [sign_true, sign_true, ← h1, ← h2]
  congr 2; ring

lemma window_past (z : FiniteBalancedSample) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ) :
    (S20.observeTangent z.path m r P).windows j false =
      flip (win r P (lowAt j r) (past z m)) := by
  unfold S20.observeTangent win
  dsimp only
  rw [low_floor j hr]
  refine step_flip _ _ _ fun k => ?_
  rw [← WithLp.toLp_neg]
  congr 1; funext a
  have h1 := path_past z m (lowAt j r + k) a
  have h2 := path_past z m (lowAt j r) a
  rw [Nat.cast_add] at h1
  rw [sign_false, sign_false, ← sub_eq_add_neg, ← sub_eq_add_neg, Pi.neg_apply, ← neg_div,
    ← Int.cast_neg]
  congr 2; linarith

lemma offset_future (z : FiniteBalancedSample) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ)
    (a : Fin 2) : (S20.observeTangent z.path m r P).offsets j true a =
      (((walk (future z m) (lowAt j r) a : ℝ) / P : ℝ) : EReal) := by
  unfold S20.observeTangent
  dsimp only
  rw [low_floor j hr, sign_true, path_future]

lemma offset_past (z : FiniteBalancedSample) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ)
    (a : Fin 2) : (S20.observeTangent z.path m r P).offsets j false a =
      ((-((walk (past z m) (lowAt j r) a : ℝ) / P) : ℝ) : EReal) := by
  unfold S20.observeTangent
  dsimp only
  rw [low_floor j hr, sign_false, ← sub_eq_add_neg, path_past, Int.cast_neg, neg_div]

lemma pairObs_letters (z : FiniteBalancedSample) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (j κ : ℕ) :
    pairObs j κ (S20.observeTangent z.path m r (perAt r)) =
      (side j κ r (evens (tape z m)), side j κ r (odds (tape z m))) := by
  rw [evens_tape, odds_tape]
  unfold pairObs side
  rw [window_future z m hr, window_past z m hr, cut_flip, flip_flip]
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun i => ?_) rfl)
  · dsimp only
    rw [offset_future z m hr, EReal.toReal_coe]; rfl
  · dsimp only
    rw [offset_past z m hr, EReal.toReal_coe, neg_neg]; rfl

/-! ### Comparison with the raw law -/

/-- Place in the word of the letter `i` of the tape; injective by a dummy continuation. -/
def place (m l L i : ℕ) : ℕ := if i < 2*l then (if i % 2 = 0 then m + i/2 else m-1-i/2) else L+i

lemma place_injective {m l L : ℕ} (h1 : l ≤ m) (h2 : m + l ≤ L) :
    Function.Injective (place m l L) := by
  intro i i' h
  unfold place at h
  split_ifs at h <;> omega

lemma tape_bound {C : ℝ≥0∞} {p : ℕ}
    (hC : (finiteBalancedLaw p).map (fun z => fun i : Fin (F14.segmentBudget p) =>
      z.increment i) ≤ C • rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p))
    {m l : ℕ} (h1 : l ≤ m) (h2 : m + l ≤ F14.segmentBudget p) {V : Set (ℕ → RawMove)}
    (hV : MeasurableSet V) (hVd : Dep (Iio (2*l)) V) :
    finiteBalancedLaw p {z | tape z m ∈ V} ≤ C * raw V := by
  set L := F14.segmentBudget p
  let ex : (Fin L → RawMove) → ℕ → RawMove := fun b i =>
    if h : place m l L i < L then b ⟨_,h⟩ else (.left,0)
  have hin : ∀ i < 2*l, place m l L i < L := fun i hi => by
    unfold place; split_ifs <;> omega
  have hz : ∀ z : FiniteBalancedSample, tape z m ∈ V ↔ ex (fun i => z.increment i) ∈ V := by
    intro z
    refine hVd _ _ fun i hi => ?_
    have hi' : i < 2*l := hi
    have h4 : i/2 < m := by omega
    simp only [ex, hin i hi', dite_true]
    unfold tape place future past
    split_ifs <;> rfl
  have hr : raw.map (fun (x : ℕ → RawMove) (i : Fin L) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde L := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  calc finiteBalancedLaw p {z | tape z m ∈ V}
      = (finiteBalancedLaw p).map (fun z => fun i : Fin L => z.increment i) (ex ⁻¹' V) := by
        rw [Measure.map_apply (measurable_of_countable _) .of_discrete]
        congr 1; ext z; exact hz z
    _ ≤ C * rawWordLaw S03.cStar S03.f S03.gTilde L (ex ⁻¹' V) := hC _
    _ = C * raw V := by
        congr 1
        have h3 : raw V = raw ((fun (x : ℕ → RawMove) i => x (place m l L i)) ⁻¹' V) := by
          rw [← Measure.map_apply (by fun_prop) hV]
          exact congrArg (fun μ => μ V) (iid_comp rho (place_injective h1 h2)).symm
        rw [h3, ← hr, Measure.map_apply (by fun_prop) .of_discrete]
        congr 1; ext x
        refine hVd _ _ fun i hi => ?_
        simp only [ex, hin i hi, dite_true]

end CriticalFK.P512
