import CriticalFK.P576Abs

/-! A finite forward half of a helper record is almost surely strictly positive or dips:
the infimum over a rational interval is not exactly zero, because the position has a density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

abbrev RatIn (q₁ q₂ : ℚ≥0) := {q : ℚ≥0 // q₁ ≤ q ∧ q ≤ q₂}

/-- Infimum of one coordinate over the rational times in an interval. -/
def lowest (e : Fin 2) (q₁ q₂ : ℚ≥0) (z : VectorPath) : ℝ :=
  ⨅ q : RatIn q₁ q₂, z ((q : ℚ≥0) : ℝ≥0) e

lemma measurable_lowest (e : Fin 2) (q₁ q₂ : ℚ≥0) : Measurable (lowest e q₁ q₂) :=
  Measurable.iInf fun q => (EuclideanSpace.proj e).continuous.measurable.comp
    (GMCTilings.CadlagPath.measurable_eval _)

def touching (e : Fin 2) (q₁ q₂ : ℚ≥0) : Set (Plane × VectorPath) :=
  {z | z.1 e = -lowest e q₁ q₂ z.2}

lemma measurableSet_touching (e : Fin 2) (q₁ q₂ : ℚ≥0) : MeasurableSet (touching e q₁ q₂) :=
  measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_fst)
    ((measurable_lowest e q₁ q₂).comp measurable_snd).neg

instance (κ : ℕ) : SFinite (limLaw κ) := by unfold limLaw; infer_instance

lemma touching_null (κ : ℕ) (e : Fin 2) (q₁ q₂ : ℚ≥0) : pairRef κ (touching e q₁ q₂) = 0 := by
  unfold pairRef
  rw [Measure.prod_apply_symm (measurableSet_touching e q₁ q₂)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
  exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) e (-lowest e q₁ q₂ z)

lemma cut_eq {κ : ℕ} {t : ℝ≥0} (ht : (t:ℝ) ≤ κ) (z : VectorPath) : cut κ z t = z t := by
  rw [cut_apply, GMCTilings.cutoff_eq_one ht, one_smul]

lemma winLen_le (j : ℕ) : winLen j ≤ ((j+1 : ℕ) : ℝ) := by
  unfold winLen S20.windowOuter S20.windowInner
  push_cast
  have : (0:ℝ) ≤ 1/((j:ℝ)+1) := by positivity
  linarith

/-- No dip and no exact contact gives strict positivity. -/
lemma positive_of_untouched (w : S20.TangentRecord) (e : Fin 2) (hd : ¬ S20.TangentDip w ⟨e,true⟩)
    (h : ∀ (j : ℕ) (q₁ q₂ : ℚ≥0), ((fun i => (w.offsets j true i).toReal),
      cut (j+1) (w.windows j true)) ∉ touching e q₁ q₂) : S20.TangentPositive w ⟨e,true⟩ := by
  rw [positive_iff]
  intro j q₁ q₂ h0 h1 h2
  have hle : ∀ q : RatIn q₁ q₂, (((q : ℚ≥0) : ℝ≥0) : ℝ) ≤ ((j+1 : ℕ) : ℝ) := fun q => by
    have : (((q : ℚ≥0) : ℝ≥0) : ℝ) ≤ ((q₂ : ℝ≥0) : ℝ) := by exact_mod_cast q.2.2
    exact (this.trans h2.le).trans (winLen_le j)
  have hne : Nonempty (RatIn q₁ q₂) := ⟨⟨q₁,le_rfl,by exact_mod_cast h1.le⟩⟩
  obtain ⟨B,hB0,hB⟩ := GMCTilings.CadlagPath.exists_bound (w.windows j true) (q₂ : ℝ≥0)
  have hbd : BddBelow (range fun q : RatIn q₁ q₂ =>
      w.windows j true ((q : ℚ≥0) : ℝ≥0) e) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨q,rfl⟩
    have h3 := hB ((q : ℚ≥0) : ℝ≥0) (by exact_mod_cast q.2.2)
    have h4 := PiLp.norm_apply_le (w.windows j true ((q : ℚ≥0) : ℝ≥0)) e
    exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (h4.trans h3))).1
  set m := ⨅ q : RatIn q₁ q₂, w.windows j true ((q : ℚ≥0) : ℝ≥0) e with hm
  have hval : ∀ q : ℚ≥0, ratValue w j ⟨e,true⟩ q =
      (w.offsets j true e).toReal + w.windows j true (q : ℝ≥0) e := fun q => rfl
  have hnn : ∀ q : RatIn q₁ q₂, 0 ≤ (w.offsets j true e).toReal +
      w.windows j true ((q : ℚ≥0) : ℝ≥0) e := by
    intro q
    by_contra hneg
    refine hd ((dip_iff w ⟨e,true⟩).mpr ⟨j,q,h0.trans_le (by exact_mod_cast q.2.1),?_,?_⟩)
    · exact lt_of_le_of_lt (by exact_mod_cast q.2.2) h2
    · rw [hval]; exact not_le.mp hneg
  have hm0 : 0 ≤ (w.offsets j true e).toReal + m := by
    have : -(w.offsets j true e).toReal ≤ m := le_ciInf fun q => by linarith [hnn q]
    linarith
  have hm1 : (w.offsets j true e).toReal + m ≠ 0 := by
    intro h3
    refine h j q₁ q₂ ?_
    have h4 : lowest e q₁ q₂ (cut (j+1) (w.windows j true)) = m := by
      unfold lowest
      exact iInf_congr fun q => by rw [cut_eq (hle q)]
    show (w.offsets j true e).toReal = _
    rw [h4]; linarith
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne hm0 hm1.symm)
  refine ⟨n,fun q hq1 hq2 => ?_⟩
  rw [hval]
  have := ciInf_le hbd ⟨q,by exact_mod_cast hq1,by exact_mod_cast hq2⟩
  linarith

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

theorem positive_or_dip (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    {C : ℝ≥0∞} (hC : C < ∞) {p₀ : ℕ} (hF : Fresh C p₀)
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) :
    ∀ᵐ w ∂ν, ∀ (i : Fin 2) (b : Bool) (k : Fin (2*c.moment)),
      (∀ j, helperAt a i b k 0 w ∈ FiniteAt j) → ∀ e : Fin 2,
        S20.TangentPositive (helperAt a i b k 0 w).record ⟨e,true⟩ ∨
          S20.TangentDip (helperAt a i b k 0 w).record ⟨e,true⟩ := by
  have hall : ∀ᵐ w ∂ν, ∀ (i : Fin 2) (b : Bool) (k : Fin (2*c.moment)) (e : Fin 2) (j : ℕ)
      (q₁ q₂ : ℚ≥0), ¬ (helperAt a i b k 0 w ∈ FiniteAt j ∧
        pairOf j (j+1) (helperAt a i b k 0 w) ∈ touching e q₁ q₂) := by
    simp only [ae_all_iff]
    intro i b k e j q₁ q₂
    rw [ae_iff]
    simpa only [not_not] using pair_null hs hl hC hF hν 0 a i b k j (j+1)
      (measurableSet_touching e q₁ q₂) (touching_null _ e q₁ q₂)
  filter_upwards [hall] with w hw i b k hf e
  by_cases hd : S20.TangentDip (helperAt a i b k 0 w).record ⟨e,true⟩
  · exact Or.inr hd
  · exact Or.inl (positive_of_untouched _ e hd fun j q₁ q₂ h => hw i b k e j q₁ q₂ ⟨hf j,h⟩)

end CriticalFK.P576
