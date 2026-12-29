import CriticalFK.P1691Split

/-! P1691: bounds for the maps with exactly n edges by the maps of random size: whole trees of one side; and pairs of perimeters of the two
sides. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1691
open I01 S03 S48 P659 P1160 P910

abbrev View := P191.CutCode × (Bool → Seeds)
def view (x : PalmSample) : View := (readCode x, stapes x)
theorem view_measurable : Measurable view := readCode_measurable.prodMk stapes_measurable

def Fits (n : ℕ) (z : View) : Prop := z.1.2.2 ∈ volumeConstraint n z.1.1.1 z.1.1.2

theorem fits_measurable (n : ℕ) : MeasurableSet {z | Fits n z} :=
  measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2}))

/-- From code and tapes to the two laws of maps. -/
theorem transfer : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, unitScale n = B (n + 1) ∧ ∀ (K : ℝ≥0∞) (W Z : Set View), MeasurableSet W → MeasurableSet Z →
    (((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode (unitScale n)).prod twoTapes) {z | Fits (n + 1) z ∧ z ∈ W} ≤ K * ((mixedCode (unitScale n)).prod twoTapes) Z) →
    exactPalmLaw n (unitScale n) {x | view x ∈ W} ≤ C * K * pairLaw (unitScale n) {x | view x ∈ Z} := by
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h', hB.eventually_ge_atTop 2] with n h2 hB2
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  refine ⟨hP, fun K W Z mW mZ e3 => ?_⟩
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p1 : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP0
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  have mW' : MeasurableSet {z | Fits (n + 1) z ∧ z ∈ W} := (fits_measurable _).inter mW
  have e1 : pairLaw P {x | view x ∈ Z} = ((mixedCode P).prod twoTapes) Z := by
    rw [← code_stapes_law hP0]
    exact (Measure.map_apply view_measurable mZ).symm
  have e2 : pairLaw P ({x | view x ∈ W} ∩ P594.sizeSet n) ≤ ((mixedCode P).prod twoTapes) {z | Fits (n + 1) z ∧ z ∈ W} := by
    rw [← code_stapes_law hP0]
    refine le_trans (measure_mono_ae ?_) (Measure.map_apply view_measurable mW').ge
    filter_upwards [P1161.code_volume P] with x hv
    rintro ⟨h4, h5⟩
    have h5' : x.1 = n := h5
    rw [h5'] at hv
    exact ⟨hv, h4⟩
  have e4 : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod twoTapes) {z | Fits (n + 1) z ∧ z ∈ W} := mul_le_mul' e4 e2
    _ = C * (((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod twoTapes) {z | Fits (n + 1) z ∧ z ∈ W}) := mul_assoc _ _ _
    _ ≤ C * (K * ((mixedCode P).prod twoTapes) Z) := mul_le_mul_right e3 _
    _ = _ := by rw [e1, mul_assoc]

/-- The events of one side. -/
def Seen (s : Bool) (A : Set FanInput) : Set View := {z | sideInput s z ∈ A}
def InWindow (m P : ℝ) (s : Bool) : Set View := {z | Window m P s z.1}

theorem seen_measurable (s : Bool) {A : Set FanInput} (mA : MeasurableSet A) : MeasurableSet (Seen s A) := sideInput_measurable s mA
theorem inWindow_measurable (m P : ℝ) (s : Bool) : MeasurableSet (InWindow m P s) :=
  measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m P s c}))

theorem one_code {m : ℝ} {n : ℕ} {K : ℝ≥0∞} {P : ℝ} (hP0 : 0 < P) (hP : P = B n) {s : Bool}
    (h : ∀ A : Set S08.Filling, (n : ℝ≥0∞) * mixedCode P {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Window m (B n) s c ∧ codeDisk c s ∈ A} ≤
      K * mixedCode P {c | codeDisk c s ∈ A}) {A : Set FanInput} (mA : MeasurableSet A) :
    (n : ℝ≥0∞) * ((mixedCode P).prod twoTapes) {z | Fits n z ∧ z ∈ InWindow m P s ∩ Seen s A} ≤ K * ((mixedCode P).prod twoTapes) (Seen s A) := by
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 := mixedCode_probability P660.ring_law hP0
  have mZ := seen_measurable s mA
  have mW' : MeasurableSet {z : View | Fits n z ∧ z ∈ InWindow m P s ∩ Seen s A} :=
    (fits_measurable _).inter ((inWindow_measurable m P s).inter mZ)
  rw [Measure.prod_apply_symm mW', Measure.prod_apply_symm mZ, ← lintegral_const_mul _ (measurable_measure_prodMk_right mW'),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right mZ)]
  refine lintegral_mono fun u => ?_
  have h2 := h {D | (D, u s) ∈ A}
  rw [← hP] at h2
  exact h2

/-- **One side.** -/
theorem one_side {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (A : Set FanInput), MeasurableSet A →
    exactPalmLaw n (unitScale n) {x | view x ∈ InWindow m (unitScale n) s ∩ Seen s A} ≤
      K * pairLaw (unitScale n) {x | view x ∈ Seen s A} := by
  obtain ⟨K, hK, h⟩ := code_bound hm
  obtain ⟨C, hC, h'⟩ := transfer
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, h'] with n h1 h2 s A mA
  exact h2.2 K _ _ ((inWindow_measurable m _ s).inter (seen_measurable s mA)) (seen_measurable s mA)
    (one_code (lt_of_lt_of_le two_pos (le_max_left _ _)) h2.1 (h1 (unitScale n) s) mA)

/-- Perimeters in the window. -/
def Big (m : ℝ) (n : ℕ) : Set ℕ := {p | m⁻¹ ≤ p / B n ∧ p / B n ≤ m}

theorem big_bound {m : ℝ} (hm : 1 < m) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ Big m n, ∀ j ≤ 2 * n, P480.crit p {D | vol D = j} ≤ C / n := by
  have hm0 : 0 < m⁻¹ := by positivity
  have hmm : m⁻¹ < m := (inv_lt_one_of_one_lt₀ hm).trans hm
  refine ⟨ENNReal.ofReal (4 * Real.exp (-2) / m⁻¹ ^ 2 + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [P191.local_bound reservoir hm0 hmm, eventually_gt_atTop 0] with n h hn p hp j hj
  have h1 := h p (2 * n - j) hp.1 hp.2
  have h2 : (2 * (n : ℤ) - ((2 * n - j : ℕ) : ℤ)) = j := by omega
  rw [h2] at h1
  have h3 : P480.crit p {D | vol D = j} = ENNReal.ofReal (volumeMass p j) := by
    rw [← P191.volume_point, P480.crit, Measure.map_apply (measurable_of_countable _) .of_discrete]
    congr 1; ext D; exact Nat.cast_inj.symm
  rw [h3, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne')) (.inl (by simp)), mul_comm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal h1

/-- The walk side has a sibling of large perimeter. -/
def Sib (m : ℝ) (n : ℕ) (s : Bool) (i i' : ℕ) (z : View) : Prop := 2 ≤ (codeDisk z.1 s).1 ∧ Pair i i' (Big m n) (wordAt none (sideInput s z))
/-- The walk of the side s to i::a ends at a disk whose perimeter forms, with the reading of the other side, a pair in V. -/
def Cross {β : Type} (s : Bool) (i : ℕ) (a : List ℕ) (g : FanInput → β) (V : Set (ℕ × β)) (z : View) : Prop :=
  sideInput s z ∈ Walks none {p | (p, g (sideInput (!s) z)) ∈ V} (i :: a)

theorem cross_measurable {β : Type} [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β] (s i a) {g : FanInput → β} (hg : Measurable g)
    (V : Set (ℕ × β)) : MeasurableSet {z | Cross s i a g V z} := by
  have e : {z | Cross s i a g V z} = ⋃ b : β, {z | g (sideInput (!s) z) = b} ∩ {z | sideInput s z ∈ Walks none {p | (p, b) ∈ V} (i :: a)} := by
    ext z; simp [Cross]
  rw [e]
  exact .iUnion fun b => ((hg.comp (sideInput_measurable _)) (measurableSet_singleton b)).inter (sideInput_measurable s (walks_measurable _ _ _))

theorem sib_measurable (m n s i i') : MeasurableSet {z | Sib m n s i i' z} := by
  have mw : Measurable (wordAt none) := (measurable_fst.prodMk measurable_snd.fst : Measurable P800.wordOf).comp (P798.Gap1_of.1 none)
  exact (measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | 2 ≤ (codeDisk c s).1}))).inter
    ((mw.comp (sideInput_measurable s)) (MeasurableSet.of_discrete (s := {q | Pair i i' (Big m n) q})))

theorem input_walk (s : Bool) (k l : ℕ) (q : RingWord k l × (Disk k × Disk l)) (y x : Seeds) :
    sideInput s (⟨(k, l), q⟩, join s y x) = (codeDisk ⟨(k, l), q⟩ s, x) ∧ sideInput (!s) (⟨(k, l), q⟩, join s y x) = (codeDisk ⟨(k, l), q⟩ (!s), y) := by
  cases s <;> simp [sideInput, join]

theorem fits_iff (s : Bool) (n k l : ℕ) (q : RingWord k l × (Disk k × Disk l)) (u : Bool → Seeds) (h : Fits n (⟨(k, l), q⟩, u)) :
    k + l + vol (codeDisk ⟨(k, l), q⟩ (!s)) ≤ 2 * n ∧ vol (codeDisk ⟨(k, l), q⟩ s) = 2 * n - (k + l + vol (codeDisk ⟨(k, l), q⟩ (!s))) := by
  have h : (diskVolume q.2.1 : ℤ) + diskVolume q.2.2 = 2 * (n : ℤ) - k - l := h
  cases s
  · change k + l + diskVolume q.2.2 ≤ _ ∧ diskVolume q.2.1 = _ - (k + l + diskVolume q.2.2); omega
  · change k + l + diskVolume q.2.1 ≤ _ ∧ diskVolume q.2.2 = _ - (k + l + diskVolume q.2.1); omega

theorem two_ring {m : ℝ} {n : ℕ} (hn : 0 < n) {K : ℝ≥0∞} (hK : K ≠ ⊤) (h1 : ∀ p ∈ Big m n, ∀ j ≤ 2 * n, P480.crit p {D | vol D = j} ≤ K / n)
    {β : Type} [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β] (s : Bool) (i i' : ℕ) (a : List ℕ) {g : FanInput → β} (hg : Measurable g)
    (V : Set (ℕ × β)) (k l : ℕ) :
    ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ {z : View | Fits n z ∧ z ∈ {z | Sib m n s i i' z} ∩ {z | Cross s i a g V z}}} ≤
      K / n * ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ {z : View | Cross s i a g V z}} := by
  have mC := cross_measurable s i a hg V
  have mS := sib_measurable m n s i i'
  have hM : K / (n : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top hK (by exact_mod_cast hn.ne')
  have mE : MeasurableSet {z : View | Fits n z ∧ z ∈ {z | Sib m n s i i' z} ∩ {z | Cross s i a g V z}} := (fits_measurable n).inter (mS.inter mC)
  refine ring_compare s k l mE mC hM fun q y => ?_
  set D := codeDisk ⟨(k, l), q⟩ s with hD
  set E := codeDisk ⟨(k, l), q⟩ (!s) with hE
  by_cases hk : 2 ≤ D.1 ∧ k + l + vol E ≤ 2 * n
  swap
  · refine ⟨∅, ∅, .empty, .empty, by simp, fun q' x h3 h4 => ⟨fun h5 => hk ?_, fun h5 => h5.elim⟩⟩
    have h6 := (fits_iff s n k l q' _ h5.1).1
    rw [h4] at h6
    have h8 : D.1 = (codeDisk ⟨(k, l), q'⟩ s).1 := by cases s <;> rfl
    exact ⟨h8 ▸ h5.2.1.1, h6⟩
  obtain ⟨hk, hv⟩ := hk
  have mw : Measurable (wordAt none) := (measurable_fst.prodMk measurable_snd.fst : Measurable P800.wordOf).comp (P798.Gap1_of.1 none)
  have mL : MeasurableSet {x : FanInput | vol x.1 = 2 * n - (k + l + vol E) ∧ Pair i i' (Big m n) (wordAt none x) ∧ x ∈ Walks none {p | (p, g (E, y)) ∈ V} (i :: a)} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {F : S08.Filling | vol F = 2 * n - (k + l + vol E)}))).inter
      ((mw (MeasurableSet.of_discrete (s := {q | Pair i i' (Big m n) q}))).inter (walks_measurable none _ (i :: a)))
  refine ⟨_, _, mL, walks_measurable none {p | (p, g (E, y)) ∈ V} (i :: a),
    hole_bound hM (fun p hp j hj => h1 p hp j (hj.trans (Nat.sub_le _ _))) hk, fun q' x h5 h6 => ⟨?_, fun h7 => ?_⟩⟩
  · intro h7
    have e0 := (fits_iff s n k l q' _ h7.1).2
    have h8 := h7.2.1.2
    have h9 : sideInput s _ ∈ Walks none {p | (p, g (sideInput (!s) _)) ∈ V} (i :: a) := h7.2.2
    rw [(input_walk s k l q' y x).1] at h8 h9
    rw [(input_walk s k l q' y x).2, h6] at h9
    rw [h6] at e0
    exact ⟨e0, h8, h9⟩
  · change sideInput s _ ∈ Walks none {p | (p, g (sideInput (!s) _)) ∈ V} (i :: a)
    rw [(input_walk s k l q' y x).1, (input_walk s k l q' y x).2, h6]; exact h7

def SibSet (m : ℝ) (n : ℕ) (s : Bool) (i i' : ℕ) : Set View := {z | Sib m n s i i' z}
def CrossSet {β : Type} (s : Bool) (i : ℕ) (a : List ℕ) (g : FanInput → β) (V : Set (ℕ × β)) : Set View := {z | Cross s i a g V z}

theorem two_code {m : ℝ} {n : ℕ} (hn : 0 < n) {K : ℝ≥0∞} (hK : K ≠ ⊤) (h1 : ∀ p ∈ Big m n, ∀ j ≤ 2 * n, P480.crit p {D | vol D = j} ≤ K / n)
    {β : Type} [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β] (s : Bool) (i i' : ℕ) (a : List ℕ) {g : FanInput → β} (hg : Measurable g)
    (V : Set (ℕ × β)) (P : ℝ) :
    (n : ℝ≥0∞) * ((mixedCode P).prod twoTapes) {z | Fits n z ∧ z ∈ SibSet m n s i i' ∩ CrossSet s i a g V} ≤
      K * ((mixedCode P).prod twoTapes) (CrossSet s i a g V) := by
  have mC := cross_measurable s i a hg V
  have mE : MeasurableSet {z : View | Fits n z ∧ z ∈ SibSet m n s i i' ∩ CrossSet s i a g V} := (fits_measurable n).inter ((sib_measurable m n s i i').inter mC)
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  refine code_compare P mE mC fun k l => ?_
  have h := mul_le_mul_right (two_ring hn hK h1 s i i' a hg V k l) (n : ℝ≥0∞)
  rw [← mul_assoc, ENNReal.mul_div_cancel hn' (ENNReal.natCast_ne_top _)] at h
  exact h

/-- **Two sides.** -/
theorem two_sides {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (β : Type) [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (s : Bool) (i i' : ℕ) (a : List ℕ) (g : FanInput → β), Measurable g → ∀ V : Set (ℕ × β),
    exactPalmLaw n (unitScale n) {x | view x ∈ SibSet m (n + 1) s i i' ∩ CrossSet s i a g V} ≤
      K * pairLaw (unitScale n) {x | view x ∈ CrossSet s i a g V} := by
  obtain ⟨K, hK, h⟩ := big_bound hm
  obtain ⟨C, hC, h'⟩ := transfer
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  have h1 := (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [h1, h'] with n h1 h2
  intro β _ _ _ s i i' a g hg V
  have mC : MeasurableSet (CrossSet s i a g V) := cross_measurable s i a hg V
  have mS : MeasurableSet (SibSet m (n + 1) s i i') := sib_measurable m (n + 1) s i i'
  exact h2.2 K (SibSet m (n + 1) s i i' ∩ CrossSet s i a g V) (CrossSet s i a g V) (mS.inter mC) mC
    (two_code (Nat.succ_pos n) hK h1 s i i' a hg V (unitScale n))

end CriticalFK.P1691
