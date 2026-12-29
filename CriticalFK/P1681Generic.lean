import CriticalFK.P1681Words

/-! P1681: a combination in which a mark cuts a ring, and nothing else reads this mark, does not vanish in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P564

variable {Ω : Type} [MeasurableSpace Ω]

/-- The relation which must not hold. -/
def Rel (p : PrimaryData Ω) (h : ℕ) (z : Ω × MosaicMarks) (w : Word) (l : List (ℤ × ℕ × MosaicTime)) (E : ℤ) (i : ℕ) (lo hi : ℚ) (k : ℕ) (η : ℚ) : Prop :=
  Tendsto (fun j => rest (p.finite j z.1) (p.scale j) h z.2 w l +
      (E : ℝ) * mosaicTime z.2 (.mark lo hi k) * ((ringLen (p.finite j z.1) (p.scale j) h z.2 i : ℝ) / p.scale j)) atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (η : ℝ) ≤ (ringLen (p.finite j z.1) (p.scale j) h z.2 i : ℝ) / p.scale j

theorem sum_measurable (p : PrimaryData Ω) (h j : ℕ) (mN : ∀ i, Measurable fun z : Ω × MosaicMarks => (ringLen (p.finite j z.1) (p.scale j) h z.2 i : ℝ))
    (l : List (ℤ × ℕ × MosaicTime)) : Measurable fun z : Ω × MosaicMarks =>
      (l.map fun a => (a.1 : ℝ) * mosaicTime z.2 a.2.2 * ringLen (p.finite j z.1) (p.scale j) h z.2 a.2.1).sum := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((measurable_const.mul ((P564.mosaicTime_measurable a.2.2).comp measurable_snd)).mul (mN _)).add ih

theorem ringLen_ranks (x : PalmSample) (P : ℝ) (h i : ℕ) (u v : Seeds) (r : List ℕ) : ringLen x P h (u, r) i = ringLen x P h (v, r) i := by
  have e : ∀ n, requestStep x P (mosaicRequests h) (u, r) n (.beforeJump i) = requestStep x P (mosaicRequests h) (v, r) n (.beforeJump i) :=
    fun n => by simp only [requestStep, designatedStep]
  unfold ringLen
  simp only [e]

theorem rest_unread {k : ℕ} {u v : Seeds} (huv : ∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) (r : List ℕ) (x : PalmSample) (P : ℝ) (h : ℕ)
    {w : Word} {l : List (ℤ × ℕ × MosaicTime)} (h1 : ∀ a ∈ w, a.2.Avoids k) (h2 : ∀ a ∈ l, Avoids k a.2.2) :
    rest x P h (u, r) w l = rest x P h (v, r) w l := by
  unfold rest
  rw [eval_unread huv r x P h h1]
  congr 3
  refine List.map_congr_left fun a ha => ?_
  rw [time_unread huv r (h2 a ha), ringLen_ranks x P h a.2.1 u v r]

theorem pair_measurable {p : PrimaryData Ω} (hp : ∀ j, Measurable (p.finite j)) (j : ℕ) : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1, z.2) :=
  ((hp j).comp measurable_fst).prodMk measurable_snd

theorem along {B : Type} [MeasurableSpace B] {p : PrimaryData Ω} (hp : ∀ j, Measurable (p.finite j)) (j : ℕ) {f : PalmSample → MosaicMarks → B}
    (hf : Measurable fun z : PalmSample × MosaicMarks => f z.1 z.2) : Measurable fun z : Ω × MosaicMarks => f (p.finite j z.1) z.2 :=
  hf.comp (pair_measurable hp j)

theorem cast_nat {A : Type} [MeasurableSpace A] {f : A → ℕ} (hf : Measurable f) : Measurable fun a => (f a : ℝ) :=
  (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hf

theorem cast_int {A : Type} [MeasurableSpace A] {f : A → ℤ} (hf : Measurable f) : Measurable fun a => (f a : ℝ) :=
  (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hf

theorem len_measurable {p : PrimaryData Ω} (hp : ∀ j, Measurable (p.finite j)) (h j i : ℕ) :
    Measurable fun z : Ω × MosaicMarks => (ringLen (p.finite j z.1) (p.scale j) h z.2 i : ℝ) :=
  cast_nat (along hp j (f := fun x m => ringLen x (p.scale j) h m i) (ringLen_measurable (p.scale j) h i))

theorem rest_measurable {p : PrimaryData Ω} (hp : ∀ j, Measurable (p.finite j)) (h j : ℕ) (w : Word) (l : List (ℤ × ℕ × MosaicTime)) :
    Measurable fun z : Ω × MosaicMarks => rest (p.finite j z.1) (p.scale j) h z.2 w l := by
  have h2 := cast_int (along hp j (f := fun x m => evalW x (p.scale j) h m w) (eval_measurable (p.scale j) h w))
  unfold rest
  exact (h2.add (sum_measurable p h j (len_measurable hp h j) l)).div_const _

theorem generic_one (p : PrimaryData Ω) [SFinite p.law] (hp : ∀ j, Measurable (p.finite j)) (h : ℕ)
    {w : Word} {l : List (ℤ × ℕ × MosaicTime)} {E : ℤ} (i : ℕ) {lo hi : ℚ} {k : ℕ} {η : ℚ}
    (h1 : ∀ a ∈ w, a.2.Avoids k) (h2 : ∀ a ∈ l, Avoids k a.2.2) (h3 : E ≠ 0) (h4 : lo < hi) (h5 : 0 < η) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ¬ Rel p h z w l E i lo hi k η := by
  have e3 : (E : ℝ) ≠ 0 := by exact_mod_cast h3
  have e5 : (0:ℝ) < η := by exact_mod_cast h5
  have g1 : ∀ (j : ℕ) (ω : Ω) (r : List ℕ) (u v : Seeds), (∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) →
      rest (p.finite j ω) (p.scale j) h (u, r) w l = rest (p.finite j ω) (p.scale j) h (v, r) w l := fun j ω r u v huv => rest_unread huv r _ _ h h1 h2
  have g2 : ∀ (j : ℕ) (ω : Ω) (r : List ℕ) (u v : Seeds), (∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) →
      (ringLen (p.finite j ω) (p.scale j) h (u, r) i : ℝ) / p.scale j = (ringLen (p.finite j ω) (p.scale j) h (v, r) i : ℝ) / p.scale j :=
    fun j ω r u v _ => by rw [ringLen_ranks _ _ h i u v r]
  have key := mark_generic p.law h4 k (E := (E : ℝ)) (η := (η : ℝ)) (G := fun j z => rest (p.finite j z.1) (p.scale j) h z.2 w l)
    (N := fun j z => (ringLen (p.finite j z.1) (p.scale j) h z.2 i : ℝ) / p.scale j) (fun j => rest_measurable hp h j w l)
    (fun j => (len_measurable hp h j i).div_const _) g1 g2 e3 e5
  exact key

/-- **No accidental relation with a ring cut**: at almost every sample and choice of marks, for all combinations at once. -/
theorem generic_ae (p : PrimaryData Ω) [SFinite p.law] (hp : ∀ j, Measurable (p.finite j)) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (w : Word) (l : List (ℤ × ℕ × MosaicTime)) (E : ℤ) (i : ℕ) (lo hi : ℚ) (k : ℕ) (η : ℚ),
      (∀ a ∈ w, a.2.Avoids k) → (∀ a ∈ l, Avoids k a.2.2) → E ≠ 0 → lo < hi → 0 < η → ¬ Rel p h z w l E i lo hi k η := by
  have key : ∀ q : Word × List (ℤ × ℕ × MosaicTime) × ℤ × ℕ × ℚ × ℚ × ℕ × ℚ, ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
      (∀ a ∈ q.1, a.2.Avoids q.2.2.2.2.2.2.1) → (∀ a ∈ q.2.1, Avoids q.2.2.2.2.2.2.1 a.2.2) → q.2.2.1 ≠ 0 → q.2.2.2.2.1 < q.2.2.2.2.2.1 →
        0 < q.2.2.2.2.2.2.2 → ¬ Rel p h z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 := by
    rintro ⟨w, l, E, i, lo, hi, k, η⟩
    dsimp only
    by_cases h1 : ∀ a ∈ w, a.2.Avoids k
    swap; · exact .of_forall fun z h => absurd h h1
    by_cases h2 : ∀ a ∈ l, Avoids k a.2.2
    swap; · exact .of_forall fun z _ h => absurd h h2
    by_cases h3 : E ≠ 0
    swap; · exact .of_forall fun z _ _ h => absurd h h3
    by_cases h4 : lo < hi
    swap; · exact .of_forall fun z _ _ _ h => absurd h h4
    by_cases h5 : 0 < η
    swap; · exact .of_forall fun z _ _ _ _ h => absurd h h5
    filter_upwards [generic_one p hp h i h1 h2 h3 h4 h5] with z hz _ _ _ _ _ using hz
  filter_upwards [ae_all_iff.2 key] with z hz w l E i lo hi k η using hz (w, l, E, i, lo, hi, k, η)

end CriticalFK.P1681
#print axioms CriticalFK.P1681.generic_ae
