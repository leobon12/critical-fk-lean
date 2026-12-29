import CriticalFK.P1401Past

/-! P1401: the raw kernel of the marks and fillings of a helper word, and the conditional law of
one scale given the retained words of this scale and all records of the smaller scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

/-- What stage 3 reads at one scale; `none` is the dummy. -/
abbrev Prior := Option HelperWords
/-- What stage 4 adds. -/
abbrev Fill := Option (S20.RawBlock S20.DiskPayload)
instance : MeasurableSpace Prior := ⊤
instance : DiscreteMeasurableSpace Prior := ⟨fun _ => trivial⟩
instance : MeasurableSpace Fill := ⊤
instance : DiscreteMeasurableSpace Fill := ⟨fun _ => trivial⟩

theorem prod_discrete {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [Countable A]
    [Countable B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] :
    DiscreteMeasurableSpace (A × B) := inferInstance
instance : DiscreteMeasurableSpace (Hist (Prior × Fill) × Prior) := prod_discrete

def filled (f : ℤ) (L : List Content) : Fill := some ⟨f, L.map plainMove⟩

lemma plain_inj : Function.Injective plainMove := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  simp only [plainMove, S20.RetainedMove.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

lemma filled_inj {f f' : ℤ} {L L' : List Content} : filled f L = filled f' L' ↔ f = f' ∧ L = L' := by
  constructor
  · intro h
    have h1 := Option.some.inj h
    simp only [S20.RawBlock.mk.injEq] at h1
    exact ⟨h1.1,plain_inj.list_map h1.2⟩
  · rintro ⟨rfl,rfl⟩; rfl

def fillLaw : Option PrimitiveBlock → Measure Fill
  | none => Measure.dirac none
  | some (f,v) => if raws v = 0 then Measure.dirac none else
      Measure.sum fun L => given v L • Measure.dirac (filled f L)

lemma fill_bad {f : ℤ} {v : List S08.RawMove} (h : raws v = 0) :
    fillLaw (some (f,v)) = Measure.dirac none := by
  change (if _ then _ else _) = _
  rw [ite_eq_left h]

lemma fill_good {f : ℤ} {v : List S08.RawMove} (h : raws v ≠ 0) :
    fillLaw (some (f,v)) = Measure.sum fun L => given v L • Measure.dirac (filled f L) := by
  change (if _ then _ else _) = _
  rw [ite_eq_right h]

lemma fill_filled {f : ℤ} {v : List S08.RawMove} (h : raws v ≠ 0) (L : List Content) :
    fillLaw (some (f,v)) {filled f L} = given v L := by
  rw [fill_good h, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single L]
  · simp
  · intro L' hL
    have : filled f L' ∉ ({filled f L} : Set Fill) := fun h => hL (filled_inj.1 h).2
    simp [this]

lemma fill_other {f : ℤ} {v : List S08.RawMove} (h : raws v ≠ 0) (b : Fill)
    (hb : ∀ L, filled f L ≠ b) : fillLaw (some (f,v)) {b} = 0 := by
  rw [fill_good h, Measure.sum_apply _ (measurableSet_singleton _)]
  refine ENNReal.tsum_eq_zero.2 fun L => ?_
  have : filled f L ∉ ({b} : Set Fill) := hb L
  simp [this]

lemma fill_probability (o : Option PrimitiveBlock) : IsProbabilityMeasure (fillLaw o) := by
  rcases o with - | ⟨f,v⟩
  · unfold fillLaw; infer_instance
  · by_cases h : raws v = 0
    · rw [fill_bad h]; infer_instance
    · refine ⟨?_⟩
      rw [fill_good h, Measure.sum_apply _ .univ]
      simpa using given_sum h

/-- Raw marks and fillings of the helper window, given its primitive word. -/
def rawFill : Kernel Prior Fill where
  toFun x := fillLaw (Option.bind x fun w => w.2.1)
  measurable' := measurable_of_countable _

instance : IsMarkovKernel rawFill := ⟨fun _ => fill_probability _⟩

/-- Exact slices of the content give the kernel on a class. -/
theorem fresh_class {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
    (R : Measure Ω) (E : Set Ω) (f : ℤ) (v : List S08.RawMove) (W : Ω → List Content) (Y : Ω → Fill)
    (hY : ∀ x ∈ E, Y x = filled f (W x))
    (h : ∀ B, R {x | x ∈ E ∧ W x = B} = R E * given v B) (b : Fill) :
    R {x | x ∈ E ∧ Y x = b} = R E * fillLaw (some (f,v)) {b} := by
  by_cases h0 : raws v = 0
  · have hz : R E = 0 := by
      have e : E = ⋃ B, {x | x ∈ E ∧ W x = B} := by ext x; simp
      rw [e]
      refine measure_iUnion_null fun B => ?_
      rw [h]
      have : given v B = 0 := by
        by_cases hB : prim B = v
        · have h1 := given_mul v B hB
          rw [h0, zero_mul] at h1
          unfold given; rw [ite_eq_left hB, h1, ENNReal.zero_div]
        · unfold given; rw [ite_eq_right hB]
      rw [this, mul_zero]
    rw [hz, zero_mul]
    exact measure_mono_null (fun x hx => hx.1) hz
  · by_cases hb : ∃ B, filled f B = b
    · obtain ⟨B,rfl⟩ := hb
      rw [fill_filled h0, ← h]
      congr 1
      ext x
      refine and_congr_right fun hx => ?_
      rw [hY x hx, filled_inj]
      simp
    · push Not at hb
      rw [fill_other h0 b hb, mul_zero]
      have : {x | x ∈ E ∧ Y x = b} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx
        rw [hY x hx]; exact hb _
      rw [this, measure_empty]

/-! ### One scale -/

variable {d p : ℕ} (e : PassageCase) (a : Fin d) (t : Fin d → ℤ) (g : ℕ) (r P : ℝ)

def priorAt (x : HelperSample) : Prior :=
  if Mask e a t r P g x then some (helperWords (record e a t r P x)) else none
def fillAt (x : HelperSample) : Fill :=
  if Mask e a t r P g x then (record e a t r P x).helper else none

variable {e a t g r P} {x y : HelperSample} {r' P' : ℝ}

/-- The cuts of a smaller scale. -/
structure Below (e : PassageCase) (r' r : ℝ) : Prop where
  outer : ∀ b, outerCut e r' b ≤ outerCut e r b
  inner : helperInner e r' ≤ helperInner e r
  gap : helperOuterCut e r' ≤ helperInner e r

lemma below_mask (hv : e.Valid d) (hh : e.hasHelper = true) (hc : Below e r' r)
    (h : reader t e a r x = reader t e a r y) (hm : Mask e a t r' P' g x) :
    Mask e a t r' P' g y ∧ record e a t r' P' x = record e a t r' P' y := by
  by_cases hx : Good e a t r x
  · exact past_smaller hv hh hc.outer hc.inner hc.gap hx hm ((reader_eq hh hx).1 h.symm)
  · obtain rfl := (reader_bad hx).1 h.symm
    exact ⟨hm,rfl⟩

lemma below_same (hv : e.Valid d) (hh : e.hasHelper = true) (hc : Below e r' r)
    (h : reader t e a r x = reader t e a r y) :
    priorAt e a t g r' P' x = priorAt e a t g r' P' y ∧
      fillAt e a t g r' P' x = fillAt e a t g r' P' y := by
  unfold priorAt fillAt
  by_cases hm : Mask e a t r' P' g x
  · obtain ⟨h1,h2⟩ := below_mask hv hh hc h hm
    simp only [ite_eq_left hm, ite_eq_left h1, h2, and_self]
  · have h1 : ¬ Mask e a t r' P' g y := fun h1 => hm (below_mask hv hh hc h.symm h1).1
    simp only [ite_eq_right hm, ite_eq_right h1, and_self]

lemma self_mask (hv : e.Valid d) (hh : e.hasHelper = true)
    (h : reader t e a r x = reader t e a r y) (hm : Mask e a t r P g x) :
    Mask e a t r P g y ∧ helperWords (record e a t r P x) = helperWords (record e a t r P y) :=
  past_same hv hh hm ((reader_eq hh (mask_good hv hh hm)).1 h.symm)

lemma self_same (hv : e.Valid d) (hh : e.hasHelper = true)
    (h : reader t e a r x = reader t e a r y) : priorAt e a t g r P x = priorAt e a t g r P y := by
  unfold priorAt
  by_cases hm : Mask e a t r P g x
  · obtain ⟨h1,h2⟩ := self_mask hv hh h hm
    simp only [ite_eq_left hm, ite_eq_left h1, h2]
  · have h1 : ¬ Mask e a t r P g y := fun h1 => hm (self_mask hv hh h.symm h1).1
    simp only [ite_eq_right hm, ite_eq_right h1]

/-- The run which carries the helper block. -/
lemma mask_run (hv : e.Valid d) (hh : e.hasHelper = true) (hm : Mask e a t r P g x) :
    ∃ r₀, scheduledRun x t (reach e a t r x) e.prescription = some r₀ ∧
      helperInner e r ≤ r₀.trace.steps.length ∧
      (record e a t r P x).helper = filled (helperInner e r)
        ((r₀.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)) := by
  obtain ⟨-,q,hq⟩ := buffers_charge hv.1 hh hm.1
  have hcq : chargeAt x t (outerCut e r e.half.forward) a e.half.coordinate (!e.half.forward)
      e.prescription = some q := hq
  have hstep : q.aperture.step = reach e a t r x := by
    unfold reach
    rw [(P580.charge_data hcq).1, view_aperture hh]
    unfold P580.readAperture
    rw [Nat.ceil_natCast]
    cases e.half.forward <;> simp
  refine ⟨q.run,by rw [← hstep]; exact (P580.charge_data hcq).2.2.2.2.2,?_,record_helper hh hq⟩
  refine le_trans ?_ (run_long hv.1 hh hq hm.1)
  unfold helperInner helperOuterCut
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hm.1.1.le)
  exact_mod_cast hv.1.2.2.2.1.le

lemma dummy_class {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω) (E : Set Ω) (Y : Ω → Fill)
    (hY : ∀ x ∈ E, Y x = none) (b : Fill) :
    R {x | x ∈ E ∧ Y x = b} = R E * fillLaw none {b} := by
  unfold fillLaw
  by_cases hb : b = none
  · subst hb
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one]
    congr 1; ext x; exact ⟨fun h => h.1, fun h => ⟨h,hY x h⟩⟩
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem (fun h => hb h.symm),
      mul_zero]
    have : {x | x ∈ E ∧ Y x = b} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx h
      exact hb (h.symm.trans (hY x hx))
    rw [this, measure_empty]

/-- The block is raw given the class of the sample. -/
theorem class_law (hp : 0 < p) (hv : e.Valid d) (hh : e.hasHelper = true) (x₀ : HelperSample)
    (b : Fill) : helperLaw d p {x | reader t e a r x = reader t e a r x₀ ∧ fillAt e a t g r P x = b} =
      helperLaw d p {x | reader t e a r x = reader t e a r x₀} *
        rawFill (priorAt e a t g r P x₀) {b} := by
  by_cases hm : Mask e a t r P g x₀
  · obtain ⟨r₀,h1,h2,h3⟩ := mask_run hv hh hm
    let W : HelperSample → List Content := fun x =>
      ((scheduledRun x t (reach e a t r x₀) e.prescription).map fun ρ =>
        (ρ.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)).getD []
    have hG := mask_good hv hh hm
    have hE : ∀ x, reader t e a r x = reader t e a r x₀ ↔
        Past t (reach e a t r x₀) e.prescription (helperInner e r) x₀ x := fun x => reader_eq hh hG
    have hW : ∀ x, reader t e a r x = reader t e a r x₀ →
        (scheduledRun x t (reach e a t r x₀) e.prescription).map (fun ρ =>
          (ρ.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)) =
            some (W x) := fun x hx => by
      have := ((hE x).1 hx).2.2
      rw [h1] at this
      cases h4 : scheduledRun x t (reach e a t r x₀) e.prescription with
      | none => simp [h4] at this
      | some ρ => simp [W, h4]
    have hY : ∀ x ∈ {x | reader t e a r x = reader t e a r x₀},
        fillAt e a t g r P x = filled (helperInner e r) (W x) := fun x hx => by
      have hx' : reader t e a r x = reader t e a r x₀ := hx
      have hmx := (self_mask hv hh hx'.symm hm).1
      obtain ⟨ρ,k1,-,k3⟩ := mask_run hv hh hmx
      have hr : reach e a t r x = reach e a t r x₀ := by
        unfold reach; rw [good_past hh ((hE x).1 hx').1.1]
      rw [hr] at k1
      unfold fillAt
      rw [ite_eq_left hmx, k3]
      simp [W, k1]
    have key := fresh_class (helperLaw d p) {x | reader t e a r x = reader t e a r x₀}
      (helperInner e r) (((prim r₀.trace.steps).drop (helperInner e r)).take
        (helperOuterCut e r - helperInner e r)) W _ hY (fun B => by
          have h5 := actual_slice hp hv.2.2.2.1 x₀ h1 h2
            (helperOuterCut e r - helperInner e r) B
          simp only [← hE] at h5
          rw [← h5]
          congr 1
          ext x
          refine and_congr_right fun hx => ?_
          rw [hW x hx, Option.some.injEq]) b
    have hpr : Option.bind (priorAt e a t g r P x₀) (fun w => w.2.1) =
        some ((helperInner e r : ℤ), ((prim r₀.trace.steps).drop (helperInner e r)).take
          (helperOuterCut e r - helperInner e r)) := by
      unfold priorAt
      rw [ite_eq_left hm]
      change (record e a t r P x₀).helper.map primitiveBlock = _
      rw [h3]
      unfold filled
      rw [Option.map_some]
      simp only [primitiveBlock, block_moves, prim_slice]
    change _ = _ * fillLaw (Option.bind (priorAt e a t g r P x₀) fun w => w.2.1) {b}
    rw [hpr]
    exact key
  · have hpr : priorAt e a t g r P x₀ = none := by unfold priorAt; rw [ite_eq_right hm]
    rw [hpr]
    refine dummy_class (helperLaw d p) {x | reader t e a r x = reader t e a r x₀} _ (fun x hx => ?_) b
    unfold fillAt
    rw [ite_eq_right fun h => hm (self_mask hv hh hx h).1]

/-- The conditional law of one scale in a chain of scales. -/
theorem level_cond (hp : 0 < p) (hv : e.Valid d) (r P : ℕ → ℝ) (j : ℕ)
    (hc : ∀ i < j, Below e (r i) (r j)) :
    Cond (helperLaw d p) (fun x => (hist (fun i => priorAt e a t g (r i) (P i))
        (fun i => fillAt e a t g (r i) (P i)) j x, priorAt e a t g (r j) (P j) x))
      (fillAt e a t g (r j) (P j)) (rawFill.comap Prod.snd measurable_snd) := by
  have := P574.finite_probability p
  have := P574.helper_probability d p
  by_cases hh : e.hasHelper = true
  · refine cond_coarsen _ (reader t e a (r j)) _ _ _ univ (by simp) (fun x _ y _ h => ?_)
      fun x₀ _ b => ?_
    · exact Prod.ext (hist_congr _ _ fun i hi => below_same hv hh (hc i hi) h) (self_same hv hh h)
    · exact class_law hp hv hh x₀ b
  · have hn : ∀ x, Mask e a t (r j) (P j) g x → (record e a t (r j) (P j) x).helper = none := by
      intro x hx
      obtain ⟨-,-,-,-,-,-,-,-,-,-,-,h12⟩ := hx.2
      rw [ite_eq_right hh] at h12
      exact h12.1
    refine cond_coarsen _ id _ _ _ univ (by simp) (fun x _ y _ h => by cases h; rfl) fun x₀ _ b => ?_
    have hpr : Option.bind (priorAt e a t g (r j) (P j) x₀) (fun w => w.2.1) = none := by
      unfold priorAt
      split_ifs with h
      · change (record e a t (r j) (P j) x₀).helper.map primitiveBlock = _
        rw [hn _ h]; rfl
      · rfl
    change _ = _ * fillLaw (Option.bind (priorAt e a t g (r j) (P j) x₀) fun w => w.2.1) {b}
    rw [hpr]
    refine dummy_class (helperLaw d p) {x | id x = id x₀} _ (fun x _ => ?_) b
    unfold fillAt
    split_ifs with h
    · exact hn _ h
    · rfl

end CriticalFK.P1401
