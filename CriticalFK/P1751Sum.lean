import CriticalFK.P1751Defs

/-! P1751: the mass of all whole charts with one key at fixed marks, from the exact mass of one class, the split
of its weight and the exchange of the nuisance data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1751
open I01 P1299 P1402

/-- Exact mass of one class. -/
def ClassLaw (z : ℝ → ℝ) : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ m x, Whole c P m x →
  NullMeasurableSet (cls c P m x) (pairLaw P) ∧
  (Live c P m x → pairLaw P (cls c P m x) = ENNReal.ofReal (z P) * fullMass c P m x)

/-- Key, hidden data and nuisance data are coordinates of a class, and its weight is a product. -/
def Splits : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ m x, Live c P m x →
  fullMass c P m x = keyPart c P m x * hiddenMass c (hidden c P m x) * npMass c P m x (npart c P m x) ∧
  ∀ y, Live c P m y →
    ((rawChartKey c y P m = rawChartKey c x P m ∧ hidden c P m y = hidden c P m x ∧
      npart c P m y = npart c P m x) ↔ full c P m y = full c P m x) ∧
    (rawChartKey c y P m = rawChartKey c x P m → hidden c P m y = hidden c P m x →
      keyPart c P m y = keyPart c P m x ∧ npMass c P m y = npMass c P m x)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

theorem cls_eq {x y : PalmSample} (h : full c P m y = full c P m x) : cls c P m y = cls c P m x := by
  unfold cls; rw [h]

/-- Almost every whole chart lies in a class of positive mass. -/
theorem ae_live : pairLaw P {x | Whole c P m x ∧ ¬ Live c P m x} = 0 := by
  have hs : {x | Whole c P m x ∧ ¬ Live c P m x} ⊆
      ⋃ v : FullCode, {x | (Whole c P m x ∧ ¬ Live c P m x) ∧ full c P m x = v} := by
    intro x hx
    rw [mem_iUnion]
    exact ⟨full c P m x, hx, rfl⟩
  refine measure_mono_null hs (measure_iUnion_null fun v => ?_)
  by_cases h : ∃ x, (Whole c P m x ∧ ¬ Live c P m x) ∧ full c P m x = v
  · obtain ⟨x, hx, rfl⟩ := h
    have h0 : pairLaw P (cls c P m x) = 0 := by
      by_contra h
      have hl : Live c P m x := ⟨hx.1, h⟩
      exact hx.2 hl
    refine measure_mono_null (t := cls c P m x) ?_ h0
    intro y hy
    exact ⟨hy.1.1, hy.2⟩
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    intro x hx
    exact (h ⟨x, hx⟩).elim

/-- The cell of whole charts with key k, hidden data h, nuisance data n. -/
def box (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (h : Hidden) (n : NPart c) :
    Set PalmSample :=
  {x | Live c P m x ∧ rawChartKey c x P m = k ∧ hidden c P m x = h ∧ npart c P m x = n}

theorem box_eq (hS : Splits) (hc : c.Separable) (hP : 1 < P) {x : PalmSample} (hx : Live c P m x) :
    box c P m (rawChartKey c x P m) (hidden c P m x) (npart c P m x) = cls c P m x := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy.1, (((hS c hc P hP m x hx).2 y hy).1).1 h⟩
  · rintro ⟨hy, h⟩
    have hl : Live c P m y := ⟨hy, by rw [cls_eq h]; exact hx.2⟩
    exact ⟨hl, (((hS c hc P hP m x hx).2 y hl).1).2 h⟩

theorem box_measurable {z : ℝ → ℝ} (hz : ClassLaw z) (hS : Splits) (hc : c.Separable) (hP : 1 < P)
    (k : RawChartKey c) (h : Hidden) (n : NPart c) : NullMeasurableSet (box c P m k h n) (pairLaw P) := by
  by_cases he : ∃ x, x ∈ box c P m k h n
  · obtain ⟨x, hx, rfl, rfl, rfl⟩ := he
    rw [box_eq hS hc hP hx]
    exact (hz c hc P hP m x hx.1).1
  · rw [eq_empty_of_forall_notMem fun x hx => he ⟨x, hx⟩]
    exact MeasurableSet.empty.nullMeasurableSet

/-- Mass of a box, compared with one whole chart with the same key and hidden data. -/
theorem box_mass {z : ℝ → ℝ} (hz : ClassLaw z) (hS : Splits) (hc : c.Separable) (hP : 1 < P)
    {x : PalmSample} (hx : Live c P m x) (n : NPart c) :
    let w := ENNReal.ofReal (z P) * (keyPart c P m x * hiddenMass c (hidden c P m x) * npMass c P m x n)
    pairLaw P (box c P m (rawChartKey c x P m) (hidden c P m x) n) ≤ w ∧
    ((∃ y, y ∈ box c P m (rawChartKey c x P m) (hidden c P m x) n) →
      pairLaw P (box c P m (rawChartKey c x P m) (hidden c P m x) n) = w) := by
  intro w
  have key : (∃ y, y ∈ box c P m (rawChartKey c x P m) (hidden c P m x) n) →
      pairLaw P (box c P m (rawChartKey c x P m) (hidden c P m x) n) = w := by
    rintro ⟨y, hy, h1, h2, rfl⟩
    have e := (((hS c hc P hP m x hx).2 y hy).2) h1 h2
    rw [← h1, ← h2, box_eq hS hc hP hy, (hz c hc P hP m y hy.1).2 hy, (hS c hc P hP m y hy).1, e.1, e.2, h2]
  refine ⟨?_, key⟩
  by_cases h : ∃ y, y ∈ box c P m (rawChartKey c x P m) (hidden c P m x) n
  · exact (key h).le
  · rw [eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩, measure_empty]
    exact zero_le

instance countableNPart (c : FiniteChartCode) : Countable (NPart c) := by unfold NPart; infer_instance

/-- All whole charts with one key, as a sum over hidden and nuisance data. -/
theorem whole_sum {z : ℝ → ℝ} (hz : ClassLaw z) (hS : Splits) (hc : c.Separable) (hP : 1 < P)
    (k : RawChartKey c) : pairLaw P {x | Whole c P m x ∧ rawChartKey c x P m = k} =
      ∑' h : hiddenOf c P m k, ∑' n, pairLaw P (box c P m k h n) := by
  have e1 : pairLaw P {x | Whole c P m x ∧ rawChartKey c x P m = k} =
      pairLaw P (⋃ q : hiddenOf c P m k × NPart c, box c P m k q.1 q.2) := by
    refine le_antisymm ?_ (measure_mono ?_)
    · refine (measure_mono (t := (⋃ q : hiddenOf c P m k × NPart c, box c P m k q.1 q.2) ∪
        {x | Whole c P m x ∧ ¬ Live c P m x}) ?_).trans ((measure_union_le _ _).trans ?_)
      · rintro x ⟨hx, hk⟩
        by_cases hl : Live c P m x
        · exact .inl (mem_iUnion.2 ⟨(⟨_, x, hl, hk, rfl⟩, npart c P m x), hl, hk, rfl, rfl⟩)
        · exact .inr ⟨hx, hl⟩
      · rw [ae_live, add_zero]
    · intro x hx
      obtain ⟨q, hq⟩ := mem_iUnion.1 hx
      exact ⟨hq.1.1, hq.2.1⟩
  have hd : Pairwise (Function.onFun (AEDisjoint (pairLaw P))
      fun q : hiddenOf c P m k × NPart c => box c P m k q.1.1 q.2) := by
    intro q q' hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hx' => hne ?_)
    exact Prod.ext (Subtype.ext (hx.2.2.1.symm.trans hx'.2.2.1)) (hx.2.2.2.symm.trans hx'.2.2.2)
  have h2 := measure_iUnion₀ hd fun q => box_measurable hz hS hc hP k q.1 q.2
  exact e1.trans (h2.trans (ENNReal.tsum_prod (f := fun h n => pairLaw P (box c P m k (Subtype.val h) n))))

/-- Two bounds for the mass, from bounds of the part which the key fixes. -/
theorem whole_bounds {z : ℝ → ℝ} (hz : ClassLaw z) (hS : Splits) (hc : c.Separable) (hP : 1 < P)
    (k : RawChartKey c) {lo hi t : ℝ≥0∞}
    (hE : ∀ x, Live c P m x → rawChartKey c x P m = k → lo ≤ keyPart c P m x ∧ keyPart c P m x ≤ hi)
    (hN : ∀ x, Live c P m x → rawChartKey c x P m = k → ∑' n, npMass c P m x n ≤ 1 ∧
      t ≤ ∑' n, if Even c P n then npMass c P m x n else 0)
    (hX : ∀ x, Live c P m x → rawChartKey c x P m = k → ∀ n, npMass c P m x n ≠ 0 → Even c P n →
      ∃ y, y ∈ box c P m k (hidden c P m x) n) :
    ENNReal.ofReal (z P) * lo * t * hiddenSum c P m k ≤ pairLaw P {x | Whole c P m x ∧ rawChartKey c x P m = k} ∧
    pairLaw P {x | Whole c P m x ∧ rawChartKey c x P m = k} ≤ ENNReal.ofReal (z P) * hi * hiddenSum c P m k := by
  rw [whole_sum hz hS hc hP k, hiddenSum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor
  · refine ENNReal.tsum_le_tsum ?_
    rintro ⟨h, x, hx, rfl, rfl⟩
    calc _ = ENNReal.ofReal (z P) * lo * hiddenMass c (hidden c P m x) * t := by ring
      _ ≤ ENNReal.ofReal (z P) * keyPart c P m x * hiddenMass c (hidden c P m x) *
            ∑' n, (if Even c P n then npMass c P m x n else 0) := by
          gcongr
          exacts [(hE x hx rfl).1, (hN x hx rfl).2]
      _ ≤ _ := by
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun n => ?_
          by_cases h0 : npMass c P m x n = 0
          · simp [h0]
          by_cases he : Even c P n
          · rw [ite_eq_left he, (box_mass hz hS hc hP hx n).2 (hX x hx rfl n h0 he)]
            exact le_of_eq (by ring)
          · simp [he]
  · refine ENNReal.tsum_le_tsum ?_
    rintro ⟨h, x, hx, rfl, rfl⟩
    calc _ ≤ ∑' n, ENNReal.ofReal (z P) * keyPart c P m x * hiddenMass c (hidden c P m x) * npMass c P m x n :=
          ENNReal.tsum_le_tsum fun n => (box_mass hz hS hc hP hx n).1.trans (le_of_eq (by ring))
      _ ≤ ENNReal.ofReal (z P) * hi * hiddenMass c (hidden c P m x) * 1 := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exacts [(hE x hx rfl).2, (hN x hx rfl).1]
      _ = _ := mul_one _

/-- Arithmetic of the four limits. -/
theorem four_limits {z₀ C : ℝ} (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ z a b : ℝ, |z - z₀| ≤ η → 0 ≤ a → a ≤ C → 0 ≤ b → b ≤ C → ∀ v : ℝ, |v - b| ≤ η →
      0 ≤ z → 0 ≤ v → z * (a + η) * v ≤ z₀ * (a * b) + δ ∧ z₀ * (a * b) - δ ≤ z * (a - η) * (1 - η) * v := by
  let D := |z₀| + 1
  let E := C + 1
  have hD : 0 < D := by positivity
  have hE : 0 < E := by positivity
  let η := min 1 (δ / (E * E + D * E + D * C + D * E * E))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηδ : η * (E * E + D * E + D * C + D * E * E) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨η, hη, hη1, fun z a b hz ha haC hb hbC v hv hz0 hv0 => ?_⟩
  have hzD : z ≤ D := by
    have := (abs_le.1 hz).2; have := le_abs_self z₀; simp only [D]; linarith
  have hvE : v ≤ E := by have := (abs_le.1 hv).2; simp only [E]; linarith
  have haE : a ≤ E := by simp only [E]; linarith
  have t1 : |(z - z₀) * (a * b)| ≤ η * (E * E) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha hb)]
    exact mul_le_mul hz (mul_le_mul haE (by simp only [E]; linarith) hb hE.le) (by positivity) hη.le
  have t2 : |z * a * (v - b)| ≤ η * (D * C) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hz0 ha)]
    calc z * a * |v - b| ≤ D * C * η := mul_le_mul (mul_le_mul hzD haC ha hD.le) hv (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t3 : z * η * v ≤ η * (D * E) := by
    calc z * η * v ≤ D * η * E := by gcongr
      _ = _ := by ring
  have t3' : 0 ≤ z * η * v := by positivity
  have t4 : η * (z * a * v) ≤ η * (D * E * E) := by gcongr
  have t4' : 0 ≤ η * (z * η * v) := by positivity
  have hs : η * (E * E) + η * (D * C) + η * (D * E) + η * (D * E * E) ≤ δ := by
    calc _ = η * (E * E + D * E + D * C + D * E * E) := by ring
      _ ≤ δ := hηδ
  have p4 : 0 ≤ η * (D * E * E) := by positivity
  constructor
  · have e : z * (a + η) * v = z₀ * (a * b) + (z - z₀) * (a * b) + z * a * (v - b) + z * η * v := by ring
    rw [e]
    linarith [(abs_le.1 t1).2, (abs_le.1 t2).2]
  · have e : z * (a - η) * (1 - η) * v = z₀ * (a * b) + (z - z₀) * (a * b) + z * a * (v - b) - z * η * v -
        η * (z * a * v) + η * (z * η * v) := by ring
    rw [e]
    linarith [(abs_le.1 t1).1, (abs_le.1 t2).1]

end CriticalFK.P1751
