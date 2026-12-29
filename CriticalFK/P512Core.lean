import CriticalFK.P512Point
import CriticalFK.P512Abs
import CriticalFK.P512CoreInf
import CriticalFK.P511Final
import CriticalFK.P509Admissible

/-! P512: the core clause of Lemma 10.12 (pp. 182-183), without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

/-- One direction of the record touches 0 exactly, as an event of the pair. -/
def touchAt (b : Bool) (e : Fin 2) (q₁ q₂ : ℚ≥0) : Set (Half × Half) :=
  if b then {q | q.1 ∈ touching e q₁ q₂}
    else {q | (-q.2.1, flip q.2.2) ∈ touching e q₁ q₂}

lemma measurable_reflect : Measurable fun q : Half => ((-q.1, flip q.2) : Half) :=
  measurable_fst.neg.prodMk (measurable_flip.comp measurable_snd)

lemma measurableSet_touchAt (b : Bool) (e : Fin 2) (q₁ q₂ : ℚ≥0) :
    MeasurableSet (touchAt b e q₁ q₂) := by
  cases b
  · exact (measurable_reflect.comp measurable_snd) (measurableSet_touching e q₁ q₂)
  · exact measurable_fst (measurableSet_touching e q₁ q₂)

lemma reflect_null (κ : ℕ) (e : Fin 2) (q₁ q₂ : ℚ≥0) :
    pairRef κ {q | (-q.1, flip q.2) ∈ touching e q₁ q₂} = 0 := by
  unfold pairRef
  have hm : MeasurableSet {q : Half | ((-q.1, flip q.2) : Half) ∈ touching e q₁ q₂} :=
    measurable_reflect (measurableSet_touching e q₁ q₂)
  rw [Measure.prod_apply_symm hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
  refine measure_mono_null (fun p (hp : -p e = -lowest e q₁ q₂ (flip z)) => ?_)
    (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) e (lowest e q₁ q₂ (flip z)))
  exact neg_injective hp

lemma touchAt_null (κ : ℕ) (b : Bool) (e : Fin 2) (q₁ q₂ : ℚ≥0) :
    twoRef κ (touchAt b e q₁ q₂) = 0 := by
  unfold twoRef
  cases b
  · have h := (Measure.quasiMeasurePreserving_snd (μ := pairRef κ) (ν := pairRef κ)).preimage_null
      (reflect_null κ e q₁ q₂)
    exact h
  · have h := (Measure.quasiMeasurePreserving_fst (μ := pairRef κ) (ν := pairRef κ)).preimage_null
      (touching_null κ e q₁ q₂)
    exact h

/-- No dip and no exact contact gives strict positivity, in each direction. -/
lemma positive_two (w : S20.TangentRecord) (b : S21.Bit) (hd : ¬ S20.TangentDip w b)
    (h : ∀ (j : ℕ) (q₁ q₂ : ℚ≥0), ((fun i => (w.offsets j b.forward i).toReal),
      cut (j+1) (w.windows j b.forward)) ∉ touching b.coordinate q₁ q₂) :
    S20.TangentPositive w b := by
  obtain ⟨e,f⟩ := b
  dsimp only at h
  rw [positive_iff]
  intro j q₁ q₂ h0 h1 h2
  have hle : ∀ q : RatIn q₁ q₂, (((q : ℚ≥0) : ℝ≥0) : ℝ) ≤ ((j+1 : ℕ) : ℝ) := fun q => by
    have : (((q : ℚ≥0) : ℝ≥0) : ℝ) ≤ ((q₂ : ℝ≥0) : ℝ) := by exact_mod_cast q.2.2
    exact (this.trans h2.le).trans (winLen_le j)
  have hne : Nonempty (RatIn q₁ q₂) := ⟨⟨q₁,le_rfl,by exact_mod_cast h1.le⟩⟩
  obtain ⟨B,hB0,hB⟩ := GMCTilings.CadlagPath.exists_bound (w.windows j f) (q₂ : ℝ≥0)
  have hbd : BddBelow (range fun q : RatIn q₁ q₂ =>
      w.windows j f ((q : ℚ≥0) : ℝ≥0) e) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨q,rfl⟩
    have h3 := hB ((q : ℚ≥0) : ℝ≥0) (by exact_mod_cast q.2.2)
    have h4 := PiLp.norm_apply_le (w.windows j f ((q : ℚ≥0) : ℝ≥0)) e
    exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (h4.trans h3))).1
  set m := ⨅ q : RatIn q₁ q₂, w.windows j f ((q : ℚ≥0) : ℝ≥0) e with hm
  have hval : ∀ q : ℚ≥0, ratValue w j ⟨e,f⟩ q =
      (w.offsets j f e).toReal + w.windows j f (q : ℝ≥0) e := fun q => rfl
  have hnn : ∀ q : RatIn q₁ q₂, 0 ≤ (w.offsets j f e).toReal +
      w.windows j f ((q : ℚ≥0) : ℝ≥0) e := by
    intro q
    by_contra hneg
    refine hd ((dip_iff w ⟨e,f⟩).mpr ⟨j,q,h0.trans_le (by exact_mod_cast q.2.1),?_,?_⟩)
    · exact lt_of_le_of_lt (by exact_mod_cast q.2.2) h2
    · rw [hval]; exact not_le.mp hneg
  have hm0 : 0 ≤ (w.offsets j f e).toReal + m := by
    have : -(w.offsets j f e).toReal ≤ m := le_ciInf fun q => by linarith [hnn q]
    linarith
  have hm1 : (w.offsets j f e).toReal + m ≠ 0 := by
    intro h3
    refine h j q₁ q₂ ?_
    have h4 : lowest e q₁ q₂ (cut (j+1) (w.windows j f)) = m := by
      unfold lowest
      exact iInf_congr fun q => by rw [cut_eq (hle q)]
    show (w.offsets j f e).toReal = _
    rw [h4]; linarith
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne hm0 hm1.symm)
  refine ⟨n,fun q hq1 hq2 => ?_⟩
  rw [hval]
  have := ciInf_le hbd ⟨q,by exact_mod_cast hq1,by exact_mod_cast hq2⟩
  linarith

/-- The pair of the record in terms of one direction. -/
lemma touchAt_iff (j : ℕ) (b : Bool) (e : Fin 2) (q₁ q₂ : ℚ≥0) (w : S20.TangentRecord) :
    pairObs j (j+1) w ∈ touchAt b e q₁ q₂ ↔
      ((fun i => (w.offsets j b i).toReal), cut (j+1) (w.windows j b)) ∈ touching e q₁ q₂ := by
  cases b
  · show ((-(fun i => -(w.offsets j false i).toReal) : Plane),
      flip (flip (cut (j+1) (w.windows j false)))) ∈ touching e q₁ q₂ ↔ _
    rw [flip_flip]
    have : (-(fun i => -(w.offsets j false i).toReal) : Plane) =
        fun i => (w.offsets j false i).toReal := funext fun i => neg_neg _
    rw [this]
  · rfl

/-- Lemma 10.12, core and halves. -/
theorem L10_12_core_actual_of : CriticalFK.I01.L10_12_core_actual := by
  intro c buffers s interval φ μ hs hf hμ
  have hP : IsProbabilityMeasure μ := hμ.2.1
  have hR : 2 ≤ c.shellRatio := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  obtain ⟨hshift,-,hdil⟩ := P511.L10_12_stationarity_actual_of c buffers s interval φ μ hs hf hμ
  have hlim : ∀ᵐ w ∂μ, ∀ h a, ∃ (X : ℕ → S20.IntegerPath) (t : ℕ → ℤ) (r : ℕ → ℝ),
      Tendsto r atTop atTop ∧ LimitOf X t r (w h a) := by
    filter_upwards [P1268.extraction_readings c buffers s interval φ μ hμ] with w ⟨X,t,l,hl,hw⟩ h a
    exact ⟨X,fun n => t n a,_,
      (P1268.units_shift (P511.admissible_comp hs hμ.1) hl h).1,hw h a⟩
  have hanti : ∀ᵐ w ∂μ, ∀ h a, Antitone (w h a).oscillation := by
    filter_upwards [hlim] with w hw h a
    obtain ⟨X,t,r,hr,hx⟩ := hw h a
    exact two_anti hr hx
  have hinf := coreInf_zero_or_top μ hR hshift hdil hanti
  have htouch : ∀ᵐ w ∂μ, ∀ (h : ℤ) (a : Fin c.moment) (b : Bool) (e : Fin 2) (j : ℕ)
      (q₁ q₂ : ℚ≥0), ¬ (w h a ∈ FiniteTwo j ∧ pairObs j (j+1) (w h a) ∈ touchAt b e q₁ q₂) := by
    simp only [ae_all_iff]
    intro h a b e j q₁ q₂
    rw [ae_iff]
    simpa only [not_not] using pair_null_two hs hf hμ h a j (j+1)
      (measurableSet_touchAt b e q₁ q₂) (touchAt_null _ b e q₁ q₂)
  filter_upwards [hlim, hanti, hinf, htouch] with w hw ha hi ht h a
  obtain ⟨X,t,r,hr,hx⟩ := hw h a
  refine ⟨core_alternative_of_inf _ (ha h a) (two_finite hr hx) (hi h a), fun hfin => ?_⟩
  have ho := two_offsets hr hx ⟨0,hfin.1 0⟩
  refine ⟨two_coherent hr hx ho, ho, fun b => ?_⟩
  by_cases hd : S20.TangentDip (w h a) b
  · exact Or.inl hd
  · refine Or.inr (positive_two _ b hd fun j q₁ q₂ hq => ht h a b.forward b.coordinate j q₁ q₂
      ⟨fun b' i => ?_,(touchAt_iff j _ _ q₁ q₂ _).mpr hq⟩)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(ho j b' i).2,(ho j b' i).1⟩

end CriticalFK.P512
