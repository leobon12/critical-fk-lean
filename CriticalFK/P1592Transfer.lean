import CriticalFK.P1592Kids
import CriticalFK.P1592Sum
import CriticalFK.P1592Squeeze
import CriticalFK.P1661Dip
import CriticalFK.P1161Area
import CriticalFK.P1589Defs

/-! P1592: tools for the first step: averages over the children as averages over coupled words, volumes, equality of the trees. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

abbrev Room := (S08.Filling × Seeds) × P1193.Word × (ℕ → S08.Filling × Seeds)

theorem transfer {μ : Measure Room} {n : ℕ} {m : EntryMode} (hR : μ.map Prod.snd = (rootLaw n m).bind fun q =>
      (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i))).map (Prod.mk q))
    {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} (hQ : IsProbabilityMeasure Q) {w : Z → P1193.Word} (mw : Measurable w)
    (hw : Q.map w = rootLaw n m) {G : P1193.Word × (ℕ → S08.Filling × Seeds) → ℝ} (mG : Measurable G) {c : ℝ} (hG : ∀ x, ‖G x‖ ≤ c) :
    ∫ ω : Room, G (ω.2) ∂μ = ∫ z, ∫ y, G (w z, y) ∂kidsLaw (w z) ∂Q := by
  have : IsProbabilityMeasure (rootLaw n m) := hw ▸ prob_map hQ mw
  have e : μ.map Prod.snd = rootLaw n m ⊗ₘ kidsLaw := hR.trans (pair_eq _ kidsLaw)
  rw [← im measurable_snd mG, e, Measure.integral_compProd (Integrable.of_bound mG.aestronglyMeasurable c (.of_forall hG)), ← hw]
  exact im mw (Measurable.of_discrete (f := fun q => ∫ y, G (q, y) ∂kidsLaw q))

theorem root_words (n : ℕ) (m : EntryMode) : ∀ᵐ q ∂rootLaw n m, ∀ i, ∃ c, S08.runLengths q.1 (q.2.take i) = some c := by
  have h : Measurable fun s : S08.PeelingSequence => ((splitAt n m, S48.stopWord s) : P1193.Word) :=
    measurable_const.prodMk P488.measurable_stopWord
  refine (ae_map_iff h.aemeasurable .of_discrete).2 ?_
  exact P1661.admissible_word (splitAt n m)

theorem first_le (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) (q : P1193.Word) (y : ℕ → S08.Filling × Seeds) (x : S08.Filling × Seeds)
    (h : ∑ i ∈ Finset.range q.2.length, S03.diskVolume (y i).1.2 ≤ S03.diskVolume x.1.2) (k : ℕ) :
    ∑ i ∈ Finset.range k, (childPair d P n m q y i).1 ≤ area P x := by
  have e : ∀ i, (childPair d P n m q y i).1 = if i < q.2.length then area P (y (P909.pick q i)) else 0 := fun i => by
    unfold childPair
    split_ifs <;> rfl
  simp only [e]
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun l => area P (y l)) (g := P909.pick q) fun i hi j hj h =>
    pick_inj (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 h]
  have hs : ((Finset.range k).filter fun i => i < q.2.length).image (P909.pick q) ⊆ Finset.range q.2.length := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    have hi := (Finset.mem_filter.1 hi).2
    exact Finset.mem_range.2 (P1589.pick_lt hi)
  refine (Finset.sum_le_sum_of_subset hs).trans ?_
  unfold area
  have hu := P1161.unit_nonneg P
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hu)
  exact_mod_cast h

/-- The tree with area, cut below depth `d`, from area, root and children. -/
def whole (d : ℕ) (z : ℝ≥0∞ × RootData × (ℕ → S12.PrimaryInput)) : Pair := (z.1, cutTree (d + 1) (build z))

theorem whole_continuous (d : ℕ) : Continuous (whole d) :=
  continuous_fst.prodMk ((cutTree_continuous _).comp build_continuous)

/-- The first `k₀` children suffice for the addresses of `I`. -/
def Covers (k₀ : ℕ) (I : Finset S12.Address) : Prop := ∀ i a, (i :: a) ∈ I → i < k₀

theorem covers_exists (I : Finset S12.Address) : ∃ k₀, Covers k₀ I :=
  ⟨I.sup (fun a => a.headD 0) + 1, fun _ _ h => Nat.lt_succ_of_le (Finset.le_sup (f := fun a : S12.Address => a.headD 0) h)⟩

theorem whole_congr {k₀ : ℕ} {I : Finset S12.Address} (h : Covers k₀ I) (d : ℕ) (A : ℝ≥0∞) (ρ : RootData) {t t' : ℕ → S12.PrimaryInput}
    (ht : ∀ i < k₀, t i = t' i) : P564.cut I (whole d (A, ρ, t)) = P564.cut I (whole d (A, ρ, t')) := by
  refine Prod.ext rfl (funext fun ⟨a, ha⟩ => ?_)
  change cutTree (d + 1) (build (A, ρ, t)) a = cutTree (d + 1) (build (A, ρ, t')) a
  cases a with
  | nil => rfl
  | cons i a =>
    have : build (A, ρ, t) (i :: a) = build (A, ρ, t') (i :: a) := by
      change rebirth _ (t i a) = rebirth _ (t' i a)
      rw [ht i (h i a ha)]
    unfold cutTree
    rw [this]

/-- **The tree of one entry is built from its root and its children.** -/
theorem tree_built {k₀ : ℕ} {I : Finset S12.Address} (h : Covers k₀ I) {d n : ℕ} {m : EntryMode} {x : S08.Filling × Seeds} {q : P1193.Word}
    {y : ℕ → S08.Filling × Seeds} (hs : Splits n m x q y)
    (hq : ∀ i < k₀, i < q.2.length ∧ survivor q < P909.sizeAt q (P909.pick q i)) (P : ℝ) :
    P564.cut I (readE (d + 1) P m x) =
      P564.cut I (whole d (area P x, rootData P n m q, fun i => if i < k₀ then (childPair d P n m q y i).2 else S12.emptyPrimary)) := by
  refine Prod.ext rfl (funext fun ⟨a, ha⟩ => ?_)
  change cutTree (d + 1) (entryTree P x.1 x.2 m) a = cutTree (d + 1) (build _) a
  obtain ⟨h1, h2⟩ := hs.2 P
  unfold cutTree
  split_ifs with hd
  · cases a with
    | nil => exact h1.trans (build_root P n m q _ _).symm
    | cons i a =>
      have hi := h i a ha
      obtain ⟨b1, b2⟩ := hq i hi
      rw [h2 i b1 b2 a]
      have hd' : a.length < d := by simpa using hd
      have e : (childPair d P n m q y i).2 a = entryTree P (y (P909.pick q i)).1 (y (P909.pick q i)).2 (childMode n m q (P909.pick q i)) a := by
        unfold childPair
        rw [ite_eq_left b1]
        exact ite_eq_left hd'
      change _ = rebirth (i :: a) ((if i < k₀ then (childPair d P n m q y i).2 else S12.emptyPrimary) a)
      rw [ite_eq_left hi, e]
  · rfl

end CriticalFK.P1592
