import CriticalFK.P231LineScale
import CriticalFK.P106Gen
import IGBlueprint.Lib.N29_2ChartPullback

/-! P231: almost every half-plane field is good, i.e. its exploration scales correctly for almost all factors (`ae_allScale`). The
relation "scaled by `c`" is measurable for steady geometries, so Fubini applies. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S44 (crit zeroLaw Steady)

/-- A pair of times or nothing, as a point of `ℝ³`. -/
def code : Option (ℝ≥0 × ℝ≥0) → ℝ × ℝ × ℝ
  | none => (0, 0, 0)
  | some p => (1, p.1, p.2)

theorem code_inj : Function.Injective code := by
  rintro (_ | ⟨a, b⟩) (_ | ⟨a', b'⟩) h
  · rfl
  · exact absurd (congrArg Prod.fst h) (by simp [code])
  · exact absurd (congrArg Prod.fst h) (by simp [code])
  · have h1 := congrArg (fun p => p.2.1) h
    have h2 := congrArg (fun p => p.2.2) h
    simp only [code, NNReal.coe_inj] at h1 h2
    rw [h1, h2]

theorem measurable_code : Measurable code := by
  intro B hB
  have h1 : Measurable fun p : ℝ≥0 × ℝ≥0 => ((1 : ℝ), (p.1 : ℝ), (p.2 : ℝ)) :=
    measurable_const.prodMk (measurable_fst.coe_nnreal_real.prodMk measurable_snd.coe_nnreal_real)
  have h2 := N25_1.measurableSet_option_some_image (h1 hB)
  have h3 := N25_1.measurableSet_option_none (α := ℝ≥0 × ℝ≥0)
  by_cases h0 : code none ∈ B
  · convert h3.union h2 using 1
    ext o; rcases o with _ | p
    · simp [h0]
    · simp [code]
  · convert h2 using 1
    ext o; rcases o with _ | p
    · simp [h0]
    · simp [code]

def times (c : ℝ≥0) (o : Option (ℝ≥0 × ℝ≥0)) : ℝ × ℝ × ℝ := ((code o).1, c * (code o).2.1, c * (code o).2.2)

theorem times_eq (c : ℝ≥0) (o o' : Option (ℝ≥0 × ℝ≥0)) : times c o = code o' ↔ o.map (fun p => (c * p.1, c * p.2)) = o' := by
  have : times c o = code (o.map fun p => (c * p.1, c * p.2)) := by
    rcases o with _ | ⟨a, b⟩
    · simp [times, code]
    · simp [times, code]
  rw [this, code_inj.eq_iff]

/-- The relation "scaled by `c`", tested at countably many places. -/
def Rel (c : ℝ≥0) (g g' : Geometry) : Prop :=
  (∀ n, g'.full (rationalTime n) * (Real.sqrt c : ℂ) = g.full (c * rationalTime n) ∧
    g'.driver (rationalTime n) * Real.sqrt c = g.driver (c * rationalTime n) ∧
    g'.force (rationalTime n) * Real.sqrt c = g.force (c * rationalTime n)) ∧
  (∀ n, code (g'.excursion n) = code none ∨ ∃ m, times c (g'.excursion n) = code (g.excursion m)) ∧
  ∀ m, code (g.excursion m) = code none ∨ ∃ n, times c (g'.excursion n) = code (g.excursion m)

theorem Rel.similar {c : ℝ≥0} (hc : 0 < c) {g g' : Geometry} (hg : Steady g) (hg' : Steady g') (H : Rel c g g') : Similar c g g' := by
  have hr : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
  have hr' : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hd : DenseRange rationalTime := by
    refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    obtain ⟨ε, h1, h2⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hx) (exists_gt x)
    obtain ⟨n, hn⟩ := exists_rational h1
    exact ⟨_, h2 ⟨hn.1.le, hn.2⟩, n, rfl⟩
  have cm : Continuous fun t : ℝ≥0 => c * t := continuous_const.mul continuous_id
  have e1 : (fun s => g'.full s * (Real.sqrt c : ℂ)) = fun s => g.full (c * s) :=
    hd.equalizer (hg'.1.mul continuous_const) (hg.1.comp cm) (funext fun n => (H.1 n).1)
  have e2 : (fun s => g'.driver s * Real.sqrt c) = fun s => g.driver (c * s) :=
    hd.equalizer (hg'.2.2.1.mul continuous_const) (hg.2.2.1.comp cm) (funext fun n => (H.1 n).2.1)
  have e3 : (fun s => g'.force s * Real.sqrt c) = fun s => g.force (c * s) :=
    hd.equalizer (hg'.2.2.2.mul continuous_const) (hg.2.2.2.comp cm) (funext fun n => (H.1 n).2.2)
  refine ⟨hc, fun s => (eq_div_iff hr').2 (congrFun e1 s), fun s => (eq_div_iff hr.ne').2 (congrFun e2 s), fun s => ?_, fun s e => ⟨?_, ?_⟩⟩
  · unfold Neg
    rw [← congrFun e2 s, ← congrFun e3 s, ← sub_mul, mul_neg_iff]
    constructor
    · exact fun h => Or.inr ⟨h, hr⟩
    · rintro (h | h)
      exacts [absurd h.2 (not_lt.2 hr.le), h.1]
  · rintro ⟨n, hn⟩
    rcases H.2.1 n with h | ⟨m, hm⟩
    · rw [code_inj h] at hn; exact absurd hn (by simp)
    · refine ⟨m, ?_⟩
      rw [times_eq, hn] at hm; exact hm.symm
  · rintro ⟨m, hm⟩
    rcases H.2.2 m with h | ⟨n, hn⟩
    · rw [code_inj h] at hm; exact absurd hm (by simp)
    · refine ⟨n, ?_⟩
      rw [times_eq, hm] at hn
      rcases h : g'.excursion n with _ | ⟨a, b⟩
      · rw [h] at hn; exact absurd hn (by simp)
      · rw [h] at hn
        have h2 := Option.some.inj hn
        have h3 : c * a = c * s := congrArg Prod.fst h2
        have h4 : c * b = c * e := congrArg Prod.snd h2
        rw [mul_left_cancel₀ hc.ne' h3, mul_left_cancel₀ hc.ne' h4]

theorem rel_shr {c : ℝ≥0} (hc : 0 < c) {h h' : HField} {ψ : ℝ≥0 ≃o ℝ≥0} {g : Geometry} (H : S44.IsTour h g) :
    Rel c g (shrunkGeo c ψ h' g) := by
  have hr : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
  have hr' : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hx := (similar_shr (ψ := ψ) (h' := h') hc H).exc
  refine ⟨fun n => ⟨div_mul_cancel₀ _ hr', div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne'⟩, fun n => ?_, fun m => ?_⟩
  · rcases e : (shrunkGeo c ψ h' g).excursion n with _ | ⟨a, b⟩
    · exact Or.inl rfl
    · obtain ⟨m, hm⟩ := (hx a b).1 ⟨n, e⟩
      exact Or.inr ⟨m, (times_eq _ _ _).2 hm.symm⟩
  · rcases e : g.excursion m with _ | ⟨a, b⟩
    · exact Or.inl rfl
    · have ea : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ hc.ne' a
      have eb : c * (c⁻¹ * b) = b := mul_inv_cancel_left₀ hc.ne' b
      obtain ⟨n, hn⟩ := (hx (c⁻¹ * a) (c⁻¹ * b)).2 ⟨m, by rw [ea, eb]; exact e⟩
      refine Or.inr ⟨n, (times_eq _ _ _).2 ?_⟩
      rw [hn]; show some (c * _, c * _) = _; rw [ea, eb]

/-! ## Measurability -/

theorem measurable_sq : Measurable sq := by
  have h : Measurable fun v : ℝ => Real.exp v ^ 2 := Real.measurable_exp.pow_const 2
  exact h.real_toNNReal

def dilMap (v : ℝ) (z : ℂ) : ℂ := ((Real.exp v : ℝ) : ℂ) * z
theorem dilMap_conf (v : ℝ) : MoT.Conf (dilMap v) hWin hWin := dil_conf (Real.exp_pos v)
theorem measurable_dilMap (z : ℂ) : Measurable fun v => dilMap v z :=
  (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z
theorem measurable_dilFam0 : Measurable fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1 :=
  N29_2.measurable_pullAdd_chartFamily dilMap (fun _ _ => 0) (fun v => (dilMap_conf v).diff) (fun v => (dilMap_conf v).inj)
    (fun v => (dilMap_conf v).maps) (fun z _ => measurable_dilMap z) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
theorem measurable_dilFam : Measurable fun p : ℝ × HField => dil (Real.exp p.1) p.2 := by
  have e : (fun p : ℝ × HField => dil (Real.exp p.1) p.2) =
      (fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1) ∘ Prod.swap := rfl
  rw [e]
  exact measurable_dilFam0.comp measurable_swap

/-- A steady path at a random time. -/
theorem measurable_at {Y : Type} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Geometry → ℝ≥0 → Y} (hf : ∀ t, Measurable fun g => f g t) (hc : ∀ h, Continuous (f (crit h))) (n : ℕ) :
    Measurable fun p : ℝ × HField => f (crit p.2) (sq p.1 * rationalTime n) := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (h : HField) => f (crit h) t) :=
    measurable_uncurry_of_continuous_of_measurable hc fun t => (hf t).comp S44.measurable_crit
  exact h1.comp (((measurable_sq.comp measurable_fst).mul_const _).prodMk measurable_snd)

theorem measurableSet_rel : MeasurableSet {p : ℝ × HField | Rel (sq p.1) (crit p.2) (crit (dil (Real.exp p.1) p.2))} := by
  have m0 : Measurable fun p : ℝ × HField => crit p.2 := S44.measurable_crit.comp measurable_snd
  have m1 : Measurable fun p : ℝ × HField => crit (dil (Real.exp p.1) p.2) := S44.measurable_crit.comp measurable_dilFam
  have mr : Measurable fun p : ℝ × HField => Real.sqrt (sq p.1) :=
    (measurable_subtype_coe.comp (measurable_sq.comp measurable_fst)).sqrt
  have mc : Measurable fun p : ℝ × HField => ((sq p.1 : ℝ≥0) : ℝ) := measurable_subtype_coe.comp (measurable_sq.comp measurable_fst)
  have ex : ∀ n, Measurable fun p : ℝ × HField => code ((crit p.2).excursion n) := fun n =>
    measurable_code.comp ((P106.measurable_excursion n).comp m0)
  have ex' : ∀ n, Measurable fun p : ℝ × HField => times (sq p.1) ((crit (dil (Real.exp p.1) p.2)).excursion n) := fun n => by
    have := measurable_code.comp ((P106.measurable_excursion n).comp m1)
    exact this.fst.prodMk ((mc.mul this.snd.fst).prodMk (mc.mul this.snd.snd))
  have ex1 : ∀ n, Measurable fun p : ℝ × HField => code ((crit (dil (Real.exp p.1) p.2)).excursion n) := fun n =>
    measurable_code.comp ((P106.measurable_excursion n).comp m1)
  have eqm : ∀ {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {f g : ℝ × HField → Y}, Measurable f → Measurable g →
      Measurable fun p => f p = g p := fun hf hg => measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)
  refine measurableSet_setOfPred.2 ((Measurable.forall fun n => ?_).and ((Measurable.forall fun n => ?_).and (Measurable.forall fun m => ?_)))
  · refine (eqm (((P106.measurable_full _).comp m1).mul (Complex.measurable_ofReal.comp mr)) ?_).and
      ((eqm (((P106.measurable_driver _).comp m1).mul mr) ?_).and (eqm (((P106.measurable_force _).comp m1).mul mr) ?_))
    · exact measurable_at (f := fun g => g.full) P106.measurable_full (fun h => (S44.steady_crit h).1) n
    · exact measurable_at (f := fun g => g.driver) P106.measurable_driver (fun h => (S44.steady_crit h).2.2.1) n
    · exact measurable_at (f := fun g => g.force) P106.measurable_force (fun h => (S44.steady_crit h).2.2.2) n
  · exact (eqm (ex1 n) measurable_const).or (Measurable.exists fun m => eqm (ex' n) (ex m))
  · exact (eqm (ex m) measurable_const).or (Measurable.exists fun n => eqm (ex' n) (ex m))

/-- **Almost every field is good.** -/
theorem ae_allScale (h1 : S10.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) :
    ∀ᵐ h ∂zeroLaw, AllScale h := by
  have k : ∀ᵐ v : ℝ, ∀ᵐ h ∂zeroLaw, Rel (sq v) (crit h) (crit (dil (Real.exp v) h)) := ae_of_all _ fun v => by
    filter_upwards [ae_scaled h1 ht he hu (Real.exp_pos v)] with h ⟨ψ, e, hI⟩
    rw [e]; exact rel_shr (sq_pos v) hI
  have k2 := (Measure.ae_ae_comm measurableSet_rel).1 k
  exact k2.mono fun h hh => hh.mono fun v hv => hv.similar (sq_pos v) (S44.steady_crit _) (S44.steady_crit _)

end CriticalFK.P231
