import CriticalFK.P435Weld

/-! P435, second cut, part 33: equal readings give equal laws, inside one window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S05M5 (Occ ob len_occ)
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.S41 (len bank D2 D3 beadBy chainBy chainLen lineTouching diskBy weldInt)
open scoped ENNReal NNReal Classical unitInterval

namespace CriticalFK.P435

abbrev C2n : Type := Chain (Bead 2) × Chain (Bead 2)
abbrev Jd : Type := ℕ × List Cj
abbrev rj (q : Jd) : ℕ × Tst := (q.1, ⟨tl q.2, ct_tl q.2⟩)

/-- One reading, cut at `b`, as a number of the unit interval. -/
def rv (b : ℝ) (y : ℝ≥0∞) : I := projIcc 0 1 zero_le_one ((min y (ENNReal.ofReal b)).toReal / b)

theorem measurable_rv (b : ℝ) : Measurable (rv b) :=
  (continuous_projIcc.measurable).comp (((measurable_id.min measurable_const).ennreal_toReal).div_const b)

theorem rv_val {b : ℝ} (hb : 0 < b) (y : ℝ≥0∞) : ENNReal.ofReal (rv b y : ℝ) = (ENNReal.ofReal b)⁻¹ * min y (ENNReal.ofReal b) := by
  have h1 : min y (ENNReal.ofReal b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have h2 : (min y (ENNReal.ofReal b)).toReal / b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ENNReal.toReal_nonneg hb.le, by
    rw [div_le_one hb]
    calc _ ≤ (ENNReal.ofReal b).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
      _ = b := ENNReal.toReal_ofReal hb.le⟩
  unfold rv
  rw [projIcc_of_mem _ h2]
  show ENNReal.ofReal ((min y (ENNReal.ofReal b)).toReal / b) = _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hb.le), ENNReal.ofReal_toReal h1, ENNReal.ofReal_inv_of_pos hb]

theorem rv_inj {b : ℝ} (hb : 0 < b) {y y' : ℝ≥0∞} (h : y ≤ ENNReal.ofReal b) (h' : y' ≤ ENNReal.ofReal b) (e : rv b y = rv b y') : y = y' := by
  have k := congrArg (fun x : I => ENNReal.ofReal (x : ℝ)) e
  simp only [rv_val hb, min_eq_left h, min_eq_left h'] at k
  exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hb).ne')).1 k

variable (w : Win)

/-- All readings. -/
def Rr (x : C2n) : Jd ⊕ Jd → I := Sum.elim (fun q => rv w.hi (aa (smt q) x.1)) fun q => rv w.hi (bb .right (rj q) x.2)

theorem measurable_Rr : Measurable (Rr w) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | inl q => exact (measurable_rv _).comp ((measurable_aa _).comp measurable_fst)
  | inr q => exact (measurable_rv _).comp ((measurable_bb _ _).comp measurable_snd)

/-- The window. -/
def Ew (x : C2n) : ℝ≥0∞ := w.fn (bb .left (0, one) x.1) * (w.fn (aa one x.1) * w.fn (bb .right (0, one) x.2))

theorem measurable_Ew : Measurable (Ew w) := (w.cont.measurable.comp ((measurable_bb _ _).comp measurable_fst)).mul
  ((w.cont.measurable.comp ((measurable_aa _).comp measurable_fst)).mul (w.cont.measurable.comp ((measurable_bb _ _).comp measurable_snd)))

/-- The test with the lists `Qs`, `Rs`. -/
def Tt (Qs Rs : List Jd) (x : C2n) : ℝ≥0∞ := w.fn (bb .left (0, one) x.1) * (lf w (Qs.map smt) x.1 * rt w (Rs.map rj) x.2)

theorem measurable_Tt (Qs Rs : List Jd) : Measurable (Tt w Qs Rs) := (w.cont.measurable.comp ((measurable_bb _ _).comp measurable_fst)).mul
  (((measurable_lf _ _).comp measurable_fst).mul ((measurable_rt _ _).comp measurable_snd))

def lls : List (Jd ⊕ Jd) → List Jd × List Jd
  | [] => ([], [])
  | .inl q :: l => (q :: (lls l).1, (lls l).2)
  | .inr q :: l => ((lls l).1, q :: (lls l).2)

variable {w}

theorem prod_rr (hb : 0 < w.hi) (l : List (Jd ⊕ Jd)) (x : C2n) :
    ENNReal.ofReal ((l.map fun i => (Rr w x i : ℝ)).prod) = (ENNReal.ofReal w.hi)⁻¹ ^ l.length *
      (((((lls l).1.map smt).map fun Θ => aa Θ x.1).map fun y => min y (ENNReal.ofReal w.hi)).prod *
        ((((lls l).2.map rj).map fun q => bb .right q x.2).map fun y => min y (ENNReal.ofReal w.hi)).prod) := by
  induction l with
  | nil => simp [lls]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (Rr w x a).2.1, ih, List.length_cons, pow_succ]
    cases a with
    | inl q =>
      show ENNReal.ofReal (rv w.hi (aa (smt q) x.1) : ℝ) * _ = _
      rw [rv_val hb]; simp only [lls, List.map_cons, List.prod_cons]; ring
    | inr q =>
      show ENNReal.ofReal (rv w.hi (bb .right (rj q) x.2) : ℝ) * _ = _
      rw [rv_val hb]; simp only [lls, List.map_cons, List.prod_cons]; ring

theorem ew_rr (hb : 0 < w.hi) (l : List (Jd ⊕ Jd)) (x : C2n) :
    Ew w x * ENNReal.ofReal ((l.map fun i => (Rr w x i : ℝ)).prod) = (ENNReal.ofReal w.hi)⁻¹ ^ l.length * Tt w (lls l).1 (lls l).2 x := by
  rw [prod_rr hb]; unfold Ew Tt lf rt pk; ring

/-- **The readings determine a good pair inside the window.** -/
theorem rr_ext (hb : 0 < w.hi) {x x' : C2n} (P : Pr x) (P' : Pr x') (h : Ew w x ≠ 0) (h' : Ew w x' ≠ 0) (e : Rr w x = Rr w x') : x = x' := by
  have k : ∀ {x : C2n}, Ew w x ≠ 0 → aa one x.1 ≤ ENNReal.ofReal w.hi ∧ bb .right (0, one) x.2 ≤ ENNReal.ofReal w.hi := fun {x} h => by
    have h1 := right_ne_zero_of_mul h
    refine ⟨?_, ?_⟩
    · by_contra hn; exact left_ne_zero_of_mul h1 (w.out _ fun hh => hn hh.2)
    · by_contra hn; exact right_ne_zero_of_mul h1 (w.out _ fun hh => hn hh.2)
  refine Prod.ext (lone_ext P.lone P'.lone fun q => ?_) (str_ext P.str P'.str fun q => ?_)
  · exact rv_inj hb ((aa_bd _ P.lone).1.trans (k h).1) ((aa_bd _ P'.lone).1.trans (k h').1) (congrFun e (.inl q))
  · exact rv_inj hb ((bb_bd _ P.str).1.trans (k h).2) ((bb_bd _ P'.str).1.trans (k h').2) (congrFun e (.inr q))

/-- **Equal readings, equal laws**: two families of pairs over standard spaces. -/
theorem law_ext (hb : 0 < w.hi) {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₁] [Nonempty Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {X₁ : Ω₁ → C2n} {X₂ : Ω₂ → C2n} (m₁ : Measurable X₁) (m₂ : Measurable X₂) (p₁ : ∀ᵐ x ∂μ, Pr (X₁ x)) (p₂ : ∀ᵐ x ∂ν, Pr (X₂ x))
    (h : ∀ Qs Rs, ∫⁻ x, Tt w Qs Rs (X₁ x) ∂μ = ∫⁻ x, Tt w Qs Rs (X₂ x) ∂ν) (hf : ∫⁻ x, Tt w [] [] (X₂ x) ∂ν ≠ ⊤) {F : C2n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, Ew w (X₁ x) * F (X₁ x) ∂μ = ∫⁻ x, Ew w (X₂ x) * F (X₂ x) ∂ν := by
  have mE := measurable_Ew w
  have mR := measurable_Rr w
  have mm : ∀ l : List (Jd ⊕ Jd), Measurable fun z : Jd ⊕ Jd → I => ENNReal.ofReal ((l.map fun i => (z i : ℝ)).prod) := fun l =>
    (Continuous.measurable (continuous_list_prod _ fun i _ => by fun_prop)).ennreal_ofReal
  -- the readings under the window
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X : Ω → C2n}, Measurable X → ∀ l : List (Jd ⊕ Jd),
      ∫⁻ z, ENNReal.ofReal ((l.map fun i => (z i : ℝ)).prod) ∂(ρ.withDensity fun x => Ew w (X x)).map (fun x => Rr w (X x)) =
        (ENNReal.ofReal w.hi)⁻¹ ^ l.length * ∫⁻ x, Tt w (lls l).1 (lls l).2 (X x) ∂ρ := fun {Ω} _ {ρ X} mX l => by
    refine (lintegral_map (g := fun x => Rr w (X x)) (mm l) (mR.comp mX)).trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul (f := fun x => Ew w (X x)) (g := fun x => ENNReal.ofReal ((l.map fun i => (Rr w (X x) i : ℝ)).prod)) ρ (mE.comp mX) ((mm l).comp (mR.comp mX)),
      ← lintegral_const_mul (f := fun x => Tt w (lls l).1 (lls l).2 (X x)) _ ((measurable_Tt w _ _).comp mX)]
    exact lintegral_congr fun x => ew_rr hb l (X x)
  set M₁ := μ.withDensity fun x => Ew w (X₁ x) with hM₁
  set M₂ := ν.withDensity fun x => Ew w (X₂ x) with hM₂
  have fin₂ : IsFiniteMeasure (M₂.map fun x => Rr w (X₂ x)) := ⟨by
    have := key (ρ := ν) m₂ []
    simp only [List.map_nil, List.prod_nil, ENNReal.ofReal_one, lintegral_const, one_mul, List.length_nil, pow_zero] at this
    rw [this]; exact lt_top_iff_ne_top.2 hf⟩
  have fin₁ : IsFiniteMeasure (M₁.map fun x => Rr w (X₁ x)) := ⟨by
    have := key (ρ := μ) m₁ []
    simp only [List.map_nil, List.prod_nil, ENNReal.ofReal_one, lintegral_const, one_mul, List.length_nil, pow_zero] at this
    rw [this, h]; exact lt_top_iff_ne_top.2 hf⟩
  have law : (M₁.map fun x => Rr w (X₁ x)) = M₂.map fun x => Rr w (X₂ x) := by
    refine P284.cube_ext fun l => ?_
    have hn : ∀ z : Jd ⊕ Jd → I, 0 ≤ (l.map fun i => (z i : ℝ)).prod := fun z => List.prod_nonneg fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact (z i).2.1
    have hc : Continuous fun z : Jd ⊕ Jd → I => (l.map fun i => (z i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hc.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hc.aestronglyMeasurable,
      key m₁, key m₂, h]
  -- good sets
  let B₁ : Set Ω₁ := {x | Pr (X₁ x) ∧ Ew w (X₁ x) ≠ 0}
  let B₂ : Set Ω₂ := {x | Pr (X₂ x) ∧ Ew w (X₂ x) ≠ 0}
  have a₁ : ∀ᵐ x ∂M₁, x ∈ B₁ := (ae_withDensity_iff (mE.comp m₁)).2 (p₁.mono fun x hx h0 => ⟨hx, h0⟩)
  have a₂ : ∀ᵐ x ∂M₂, x ∈ B₂ := (ae_withDensity_iff (mE.comp m₂)).2 (p₂.mono fun x hx h0 => ⟨hx, h0⟩)
  let A₁ : Set Ω₁ := (toMeasurable M₁ B₁ᶜ)ᶜ
  let A₂ : Set Ω₂ := (toMeasurable M₂ B₂ᶜ)ᶜ
  have hA₁ : MeasurableSet A₁ := (measurableSet_toMeasurable _ _).compl
  have hA₂ : MeasurableSet A₂ := (measurableSet_toMeasurable _ _).compl
  have s₁ : A₁ ⊆ B₁ := fun x hx => by_contra fun hn => hx (subset_toMeasurable _ _ hn)
  have s₂ : A₂ ⊆ B₂ := fun x hx => by_contra fun hn => hx (subset_toMeasurable _ _ hn)
  have t₁ : ∀ᵐ x ∂M₁, x ∈ A₁ := by
    rw [ae_iff]
    show M₁ A₁ᶜ = 0
    rw [show A₁ᶜ = toMeasurable M₁ B₁ᶜ from compl_compl _, measure_toMeasurable]; exact ae_iff.1 a₁
  have t₂ : ∀ᵐ x ∂M₂, x ∈ A₂ := by
    rw [ae_iff]
    show M₂ A₂ᶜ = 0
    rw [show A₂ᶜ = toMeasurable M₂ B₂ᶜ from compl_compl _, measure_toMeasurable]; exact ae_iff.1 a₂
  -- one space for both
  let x₀ : Ω₁ := Classical.arbitrary _
  let y₀ : Ω₂ := Classical.arbitrary _
  let X : Bool × (Ω₁ × Ω₂) → C2n := fun z => if z.1 = true then X₁ z.2.1 else X₂ z.2.2
  have mb : MeasurableSet {z : Bool × (Ω₁ × Ω₂) | z.1 = true} := measurable_fst (measurableSet_singleton true)
  have mX : Measurable X := Measurable.ite mb (m₁.comp measurable_snd.fst) (m₂.comp measurable_snd.snd)
  let A : Set (Bool × (Ω₁ × Ω₂)) := {z | if z.1 = true then z.2.1 ∈ A₁ else z.2.2 ∈ A₂}
  have hA : MeasurableSet A := by
    have : A = ({z | z.1 = true} ∩ {z | z.2.1 ∈ A₁}) ∪ ({z | z.1 = true}ᶜ ∩ {z | z.2.2 ∈ A₂}) := by
      ext ⟨b, x, y⟩; cases b <;> simp [A]
    rw [this]
    exact (mb.inter (measurable_snd.fst hA₁)).union (mb.compl.inter (measurable_snd.snd hA₂))
  let j₁ : Ω₁ → Bool × (Ω₁ × Ω₂) := fun x => (true, x, y₀)
  let j₂ : Ω₂ → Bool × (Ω₁ × Ω₂) := fun y => (false, x₀, y)
  have mj₁ : Measurable j₁ := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have mj₂ : Measurable j₂ := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hAB : ∀ z ∈ A, Pr (X z) ∧ Ew w (X z) ≠ 0 := by
    rintro ⟨b, x, y⟩ hz
    cases b
    · exact s₂ (show y ∈ A₂ from by simpa [A] using hz)
    · exact s₁ (show x ∈ A₁ from by simpa [A] using hz)
  have c₁ : ∀ᵐ z ∂M₁.map j₁, z ∈ A := (ae_map_iff mj₁.aemeasurable hA).2 (t₁.mono fun x hx => by simpa [A, j₁] using hx)
  have c₂ : ∀ᵐ z ∂M₂.map j₂, z ∈ A := (ae_map_iff mj₂.aemeasurable hA).2 (t₂.mono fun x hx => by simpa [A, j₂] using hx)
  have mRX : Measurable fun z => Rr w (X z) := mR.comp mX
  have mFX : Measurable fun z => F (X z) := hF.comp mX
  have res := P284.lintegral_eq_of_factor hA c₁ c₂ (Y := fun z => Rr w (X z)) mRX (by
    rw [Measure.map_map mRX mj₁, Measure.map_map mRX mj₂]; exact law)
    (Φ := fun x => F (X x)) mFX fun x hx y hy e => congrArg F (rr_ext hb (hAB x hx).1 (hAB y hy).1 (hAB x hx).2 (hAB y hy).2 e)
  rw [lintegral_map mFX mj₁, lintegral_map mFX mj₂] at res
  have f₁ := lintegral_withDensity_eq_lintegral_mul μ (mE.comp m₁) (hF.comp m₁)
  have f₂ := lintegral_withDensity_eq_lintegral_mul ν (mE.comp m₂) (hF.comp m₂)
  exact f₁.symm.trans (res.trans f₂)

end CriticalFK.P435
