import CriticalFK.P1447Lists

/-! P1447: the coins of prescription `k` are independent of the disk and of all earlier coins. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1447
open I01 F14 S19 P573

instance raw_probability (n : ℕ) :
    IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) := by
  unfold S08.rawWordLaw; infer_instance

abbrev coinPi (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ => I01.coinLaw

/-- A finite tape is the beginning of the infinite one. -/
theorem prefix_law {m n : ℕ} (h : m ≤ n) (C : Set (Fin m → Bool)) :
    coinPi n {b | (fun i : Fin m => b ⟨i, i.2.trans_le h⟩) ∈ C} =
      directionLaw {u | (fun i : Fin m => u i) ∈ C} := by
  have h1 : ∀ n : ℕ, directionLaw.map (fun u (i : Fin n) => u i) = coinPi n := fun n => by
    have := P574.iid_comp I01.coinLaw (f := fun i : Fin n => i.val) Fin.val_injective
    refine Eq.trans this ?_
    exact Measure.infinitePi_eq_pi _
  rw [← h1 n, Measure.map_apply (by fun_prop) .of_discrete]
  rfl

abbrev Row (J : S08.Filling) : Type :=
  (Fin (S03.diskLoops J.2) → Bool) × (Fin (localLength J) → S08.RawMove)

def sample (d : ℕ) (J : S08.Filling) (w : Fin (2*d) → Row J) : LocalSample :=
  (J, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩)

theorem sample_coins {d : ℕ} (J : S08.Filling) (w : Fin (2*d) → Row J) {k : ℕ} (hk : k < 2*d) :
    (localTape (sample d J w) k).coins = List.ofFn (w ⟨k,hk⟩).1 := by
  simp [localTape, sample, hk]

/-- `A` reads the disk and the coins before `k`. -/
def Early (k : ℕ) (A : Set LocalSample) : Prop :=
  ∀ x y : LocalSample, x.1 = y.1 → (∀ i < k, (localTape x i).coins = (localTape y i).coins) →
    (x ∈ A → y ∈ A)

theorem tapes_apply (d : ℕ) (J : S08.Filling) (A : Set LocalSample) : localTapes d J A =
    (Measure.pi fun _ : Fin (2*d) => (coinPi (S03.diskLoops J.2)).prod
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (localLength J))) (sample d J ⁻¹' A) :=
  Measure.map_apply (measurable_of_countable _) .of_discrete

theorem coins_independent {d k : ℕ} (hk : k < 2*d) (J : S08.Filling) {A : Set LocalSample}
    (hA : Early k A) (C : Set (List Bool)) :
    localTapes d J {x | x ∈ A ∧ (localTape x k).coins ∈ C} =
      localTapes d J A * coinPi (S03.diskLoops J.2) {b | List.ofFn b ∈ C} := by
  let ν : Measure (Row J) := (coinPi (S03.diskLoops J.2)).prod
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (localLength J))
  have hν : IsProbabilityMeasure ν := inferInstance
  let I : Finset (Fin (2*d)) := Finset.univ.filter fun i => i.val < k
  have hd : Disjoint I {⟨k,hk⟩} := by simp [I]
  have hi : iIndepFun (fun (i : Fin (2*d)) (w : Fin (2*d) → Row J) => w i)
      (Measure.pi fun _ : Fin (2*d) => ν) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h := hi.indepFun_finset I {⟨k,hk⟩} hd fun i => measurable_pi_apply i
  obtain ⟨A', hA'⟩ : ∃ A' : Set (I → Row J),
      sample d J ⁻¹' A = (fun w (i : I) => w i) ⁻¹' A' := by
    refine ⟨(fun w (i : I) => w i) '' (sample d J ⁻¹' A), Subset.antisymm
      (subset_preimage_image _ _) ?_⟩
    rintro w ⟨w', hw', he⟩
    refine hA (sample d J w') (sample d J w) rfl (fun i hi => ?_) hw'
    rw [sample_coins J w' (hi.trans hk), sample_coins J w (hi.trans hk)]
    have := congrFun he ⟨⟨i, hi.trans hk⟩, by simp [I, hi]⟩
    exact congrArg (fun r : Row J => List.ofFn r.1) this
  let C' : Set (({⟨k,hk⟩} : Finset (Fin (2*d))) → Row J) :=
    {y | List.ofFn (y ⟨⟨k,hk⟩, by simp⟩).1 ∈ C}
  have hC : sample d J ⁻¹' {x | (localTape x k).coins ∈ C} =
      (fun w (i : ({⟨k,hk⟩} : Finset (Fin (2*d)))) => w i) ⁻¹' C' := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, sample_coins J w hk, C']
  have h1 := h.measure_inter_preimage_eq_mul A' C' .of_discrete .of_discrete
  rw [← hA', ← hC] at h1
  rw [tapes_apply, tapes_apply]
  refine Eq.trans h1 (congrArg _ ?_)
  have h2 : sample d J ⁻¹' {x | (localTape x k).coins ∈ C} = (fun w => w ⟨k,hk⟩) ⁻¹'
      (({b | List.ofFn b ∈ C} : Set (Fin (S03.diskLoops J.2) → Bool)) ×ˢ
        (univ : Set (Fin (localLength J) → S08.RawMove))) := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, sample_coins J w hk, mem_prod, mem_univ, and_true]
  rw [h2, (measurePreserving_eval (fun _ : Fin (2*d) => ν) ⟨k,hk⟩).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet, Measure.prod_prod, measure_univ, mul_one]

theorem law_apply (d q : ℕ) (A : Set LocalSample) :
    localLaw d q A = ∑' D : S03.Disk q, localTapes d ⟨q,D⟩ A * crit ⟨q,D⟩ := by
  rw [localLaw, Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  rfl

/-- The disk of the sample is the given one. -/
theorem law_disk (d q : ℕ) (S : Set S08.Filling) :
    localLaw d q {x | x.1 ∈ S} = S03.criticalDisk q {D | (⟨q,D⟩ : S08.Filling) ∈ S} := by
  rw [law_apply, ← Measure.tsum_indicator_apply_singleton _ {D | (⟨q,D⟩ : S08.Filling) ∈ S}
    .of_discrete]
  refine tsum_congr fun D => ?_
  rw [tapes_apply]
  by_cases h : (⟨q,D⟩ : S08.Filling) ∈ S
  · have : sample d ⟨q,D⟩ ⁻¹' {x | x.1 ∈ S} = univ := eq_univ_of_forall fun _ => h
    rw [this, measure_univ, one_mul, indicator_of_mem (show D ∈ {D | (⟨q,D⟩ : S08.Filling) ∈ S} from h)]
    rfl
  · have : sample d ⟨q,D⟩ ⁻¹' {x | x.1 ∈ S} = ∅ := eq_empty_of_forall_notMem fun _ hw => h hw
    rw [this, measure_empty, zero_mul, indicator_of_notMem
      (show D ∉ {D | (⟨q,D⟩ : S08.Filling) ∈ S} from h)]

theorem law_perimeter (d q : ℕ) : localLaw d q {x | x.1.1 = q}ᶜ = 0 := by
  have := law_disk d q {J | J.1 ≠ q}
  refine Eq.trans this ?_
  convert measure_empty (μ := S03.criticalDisk q)
  ext D; simp

/-- **One step.** An early event on which the filling `F` has at most as many loops as the
disk is independent of the run in `F` with the new coins. -/
theorem run_independent {d q k : ℕ} (hk : k < 2*d) {A : Set LocalSample} (hA : Early k A)
    (F : S08.Filling) (hF : ∀ x ∈ A, P574.loops F ≤ P574.loops x.1) (s : ℕ) (w : Word)
    (G : List S08.Filling) :
    localLaw d q {x | x ∈ A ∧ Hits F s w G (localTape x k).coins} =
      localLaw d q A * hitMass F s w G := by
  rw [law_apply, law_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun D => ?_
  have h := coins_independent hk ⟨q,D⟩ hA {c | Hits F s w G c}
  simp only [mem_ofPred_eq] at h
  rw [h]
  by_cases h0 : P574.loops F ≤ S03.diskLoops D
  · have h1 : ∀ b : Fin (S03.diskLoops D) → Bool, Hits F s w G (List.ofFn b) ↔
        Hits F s w G (List.ofFn fun i : Fin (P574.loops F) => b ⟨i, i.2.trans_le h0⟩) := by
      intro b
      unfold Hits
      rw [P574.segmentFrom_congr F s (c := List.ofFn b)
        (c' := List.ofFn fun i : Fin (P574.loops F) => b ⟨i, i.2.trans_le h0⟩)
        fun i hi => by simp [hi, hi.trans_le h0]]
    have h2 := prefix_law h0 {b | Hits F s w G (List.ofFn b)}
    simp only [mem_ofPred_eq, ← h1] at h2
    rw [h2, hitMass]
    ring
  · have : localTapes d ⟨q,D⟩ A = 0 := by
      rw [tapes_apply]
      convert measure_empty
      · refine eq_empty_of_forall_notMem fun y hy => h0 (hF _ hy)
      · infer_instance
    simp [this]

end CriticalFK.P1447
