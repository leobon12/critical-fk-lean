import CriticalFK.P935Close

/-! P935 (9): the bad part of the first coupling is cut off, and the pair of a sphere and a disk is read (`finish`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616 P723
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-- The sphere with its loops from the sample. -/
def ballOf (x : XS) : Ball := (twoEndedAt x.1, x.2)
theorem ballOf_meas : Measurable ballOf := (P602.measurable_twoEndedAt.comp measurable_fst).prodMk measurable_snd
theorem ball_law : muS.map ballOf = ballLaw := by
  rw [ballLaw, twoEnded, (map_left (μ := heightLaw) (ν := whole) P602.measurable_twoEndedAt.aemeasurable).1]; rfl

def tight (m : ℝ) : Set XS := {x | |x.1.1| ≤ m}
theorem tight_meas (m : ℝ) : MeasurableSet (tight m) := measurableSet_le measurable_fst.fst.abs measurable_const

def badS (K m δ : ℝ) : Set (ℝ × S01.ShapeSample) :=
  {q | |q.1| ≤ m ∧ S01.criticalChaos (twoEndedAt q) (points (coreWin K)) + ENNReal.ofReal δ < S49.mass 2 (twoEndedAt q)}
def badD (K l m δ : ℝ) : Set PolarSample :=
  {p | |(centredDisk K l p).1| ≤ m ∧ (lastTime p.1 p.2.2 ≤ K ∨ S49.mass 2 (centredDisk K l p).2 + ENNReal.ofReal δ < S49.mass 2 (polarDisk l p))}

theorem muS_fst (A : Set (ℝ × S01.ShapeSample)) : muS {x | x.1 ∈ A} = heightLaw A := by
  have e : {x : XS | x.1 ∈ A} = A ×ˢ univ := by ext x; simp
  rw [e, muS, Measure.prod_prod, measure_univ, mul_one]
theorem muD_fst (A : Set PolarSample) : muD {x | x.1 ∈ A} = 2 * polarLaw A := by
  have e : {x : XD | x.1 ∈ A} = A ×ˢ univ := by ext x; simp
  rw [e, muD, Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, smul_eq_mul]

/-- The bad part of a coupling is cut off. -/
theorem cut_bad {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} (P : Measure (A × B)) [IsFiniteMeasure P]
    (h1 : P.map Prod.fst ≤ μ) (h2 : P.map Prod.snd ≤ ν) (S : Set A) (T : Set B) :
    ∃ P' : Measure (A × B), IsFiniteMeasure P' ∧ P' ≤ P ∧ (∀ᵐ x ∂P', x.1 ∉ S ∧ x.2 ∉ T) ∧ P univ ≤ P' univ + (μ S + ν T) := by
  let N : Set (A × B) := Prod.fst ⁻¹' toMeasurable μ S ∪ Prod.snd ⁻¹' toMeasurable ν T
  have m1 : MeasurableSet (Prod.fst ⁻¹' toMeasurable μ S : Set (A × B)) := measurable_fst (measurableSet_toMeasurable μ S)
  have m2 : MeasurableSet (Prod.snd ⁻¹' toMeasurable ν T : Set (A × B)) := measurable_snd (measurableSet_toMeasurable ν T)
  have mN : MeasurableSet N := m1.union m2
  refine ⟨P.restrict Nᶜ, inferInstance, Measure.restrict_le_self, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem mN.compl] with x hx
    exact ⟨fun h => hx (Or.inl (subset_toMeasurable _ _ h)), fun h => hx (Or.inr (subset_toMeasurable _ _ h))⟩
  · rw [Measure.restrict_apply_univ, ← measure_add_measure_compl mN, add_comm]
    gcongr
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable μ S), ← measure_toMeasurable S]; exact h1 _
    · rw [← Measure.map_apply measurable_snd (measurableSet_toMeasurable ν T), ← measure_toMeasurable T]; exact h2 _

/-- The final pair. -/
def toPair (r : (XS × XD) × YY) : Ball × Core := (ballOf r.1.1, turnMap r.2)
theorem toPair_meas : Measurable toPair := (ballOf_meas.comp measurable_fst.fst).prodMk (turnMap_meas.comp measurable_snd)

theorem pair_std : StandardBorelSpace ((XS × XD) × YY) ∧ StandardBorelSpace (Ball × Core) := by
  have : StandardBorelSpace S01.ShapeSample := shape_std
  have : StandardBorelSpace S01.VectorPath := inferInstanceAs (StandardBorelSpace (Fin 3 → MoT.HalfPath))
  have : StandardBorelSpace PolarSample := inferInstanceAs (StandardBorelSpace ((S01.VectorPath × S01.VectorPath) × PField × ℝ))
  exact ⟨inferInstance, inferInstance⟩

theorem sphere_ok (ht : E1_twoEnded) : ∀ᵐ x ∂muS, 0 < S49.mass 2 (twoEndedAt x.1) :=
  Measure.quasiMeasurePreserving_fst.ae ((ae_of_ae_map P602.measurable_twoEndedAt.aemeasurable ht.2.2.2.1).mono fun _ h => h.1)

theorem disc_ok {l : ℝ} (hl : 0 < l) : ∀ᵐ y ∂muY l, P47.CriticalGood y.1.2 := by
  have := disc_sfin hl
  have h1 : ∀ᵐ y ∂(angleLaw.prod (discLaw 2 l)).prod nest, P47.CriticalGood y.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun p : ℝ × PField => P47.CriticalGood p.2)
      (Measure.quasiMeasurePreserving_snd.ae (P626.discLaw_good hl))
  exact Measure.ae_smul_measure h1 _

theorem finish {K l δ m : ℝ} {η e : ℝ≥0∞} (hl : 0 < l) (hp : E1_polar) (ht : E1_twoEnded) (hN : S43.NestedDisk) (P : Measure (XS × XD)) [IsFiniteMeasure P]
    (p1 : P.map Prod.fst ≤ muS.restrict (tight m)) (p2 : P.map Prod.snd ≤ muD) (p3 : ∀ᵐ x ∂P, rS K x.1 = rD K l x.2)
    (p4 : muS (tight m) ≤ P univ + η) (b1 : heightLaw (badS K m δ) ≤ e) (b2 : polarLaw (badD K l m δ) ≤ e) :
    ∃ R : Measure (Ball × Core), IsFiniteMeasure R ∧ R.map Prod.fst ≤ ballLaw ∧ R.map Prod.snd ≤ diskLaw l ∧ (∀ᵐ p ∂(R), Close K δ p) ∧
      ∀ E, MeasurableSet E → muS (ballOf ⁻¹' E ∩ tight m) ≤ R (Prod.fst ⁻¹' E) + (3 * e + η) := by
  obtain ⟨P', f1, q1, q2, q3⟩ := cut_bad P p1 p2 {x | x.1 ∈ badS K m δ} {x | x.1 ∈ badD K l m δ}
  have q3' : P univ ≤ P' univ + 3 * e := by
    refine q3.trans ?_
    gcongr
    refine (add_le_add ((Measure.restrict_apply_le _ _).trans ((muS_fst _).trans_le b1)) ((muD_fst _).trans_le (by gcongr))).trans (le_of_eq (by ring : e + 2 * e = 3 * e))
  have g1 : P'.map Prod.fst ≤ muS.restrict (tight m) := (map_le q1 measurable_fst.aemeasurable).trans p1
  have g2 : P'.map Prod.snd ≤ muD := (map_le q1 measurable_snd.aemeasurable).trans p2
  obtain ⟨W, w1, w2, w3, w4⟩ := second hl hp P' g2
  have hWf : IsFiniteMeasure W := ⟨by rw [w4]; exact measure_lt_top _ _⟩
  have u1 : ∀ᵐ x ∂P', x.1 ∈ tight m ∧ 0 < S49.mass 2 (twoEndedAt x.1.1) := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun x : XS => x ∈ tight m ∧ 0 < S49.mass 2 (twoEndedAt x.1)) (ae_mono g1 ?_)
    exact (ae_restrict_mem (tight_meas m)).and (ae_restrict_of_ae (sphere_ok ht))
  have u2 : ∀ᵐ r ∂W, (r.1.1 ∈ tight m ∧ 0 < S49.mass 2 (twoEndedAt r.1.1.1)) ∧ (r.1.1.1 ∉ badS K m δ ∧ r.1.2.1 ∉ badD K l m δ) ∧ rS K r.1.1 = rD K l r.1.2 :=
    ae_of_ae_map measurable_fst.aemeasurable (ae_mono w1 (u1.and (q2.and (ae_mono q1 p3))))
  have u3 : ∀ᵐ r ∂W, P47.CriticalGood r.2.1.2 := ae_of_ae_map measurable_snd.aemeasurable (ae_mono w2 (disc_ok hl))
  have hclose : ∀ᵐ r ∂W, Close K δ (toPair r) := by
    filter_upwards [u2, u3, w3] with r a1 a2 a3
    obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩ := a1
    have d1 : polarDisk l r.1.2.1 = turnBy 2 r.2.1.1 r.2.1.2 := congrArg Prod.fst a3
    have d2 : r.1.2.2 = r.2.2 := congrArg Prod.snd a3
    have d3 : r.1.1.1.1 = (centredDisk K l r.1.2.1).1 := congrArg (fun z : ZZ K => z.1.1) c5
    have d4 : |(centredDisk K l r.1.2.1).1| ≤ m := by rw [← d3]; exact c1
    have key := close_of (θ := r.2.1.1) (δ := δ) (Γ := r.1.1.2) (Δ := r.1.2.2) c5 (fun h => c4 ⟨d4, Or.inl h⟩) (fun h => c3 ⟨c1, h⟩) (fun h => c4 ⟨d4, Or.inr h⟩) c2 a2 d1.symm
    rw [d2] at key
    exact key
  obtain ⟨s1, s2⟩ := pair_std
  refine ⟨W.map toPair, inferInstance, ?_, ?_, S34J1.ae_map' toPair_meas hclose, fun E hE => ?_⟩
  · have e1 : (W.map toPair).map Prod.fst = ((W.map Prod.fst).map Prod.fst).map ballOf := by
      rw [Measure.map_map measurable_fst toPair_meas, Measure.map_map measurable_fst measurable_fst, Measure.map_map ballOf_meas (measurable_fst.comp measurable_fst)]
      rfl
    rw [e1, ← ball_law]
    exact map_le ((map_le w1 measurable_fst.aemeasurable).trans (g1.trans Measure.restrict_le_self)) ballOf_meas.aemeasurable
  · have e1 : (W.map toPair).map Prod.snd = (W.map Prod.snd).map turnMap := by
      rw [Measure.map_map measurable_snd toPair_meas, Measure.map_map turnMap_meas measurable_snd]; rfl
    rw [e1, ← turn_law hN hl]
    exact map_le w2 turnMap_meas.aemeasurable
  · have hν : (W.map Prod.fst).map Prod.fst ≤ muS.restrict (tight m) := (map_le w1 measurable_fst.aemeasurable).trans g1
    have hu : (muS.restrict (tight m)) univ ≤ ((W.map Prod.fst).map Prod.fst) univ + (3 * e + η) := by
      rw [Measure.restrict_apply_univ, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, Measure.map_apply measurable_fst MeasurableSet.univ,
        preimage_univ, w4, ← add_assoc]
      exact p4.trans (by gcongr)
    have := defect hν hu (ballOf_meas hE)
    rw [Measure.restrict_apply (ballOf_meas hE), Measure.map_apply measurable_fst (ballOf_meas hE),
      Measure.map_apply measurable_fst (measurable_fst (ballOf_meas hE))] at this
    rw [Measure.map_apply toPair_meas (measurable_fst hE)]
    exact this

theorem box_finite {K l m e : ℝ} (hc : AEMeasurable (centredDisk K l) polarLaw)
    (hs : ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) → (∀ x, m < |x.1| → F x = 0) →
      S41.Within (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw) (∫⁻ p, F (centredSphere K p) ∂heightLaw) e) : muD (rD K l ⁻¹' box K m) ≠ ⊤ := by
  let A : Set PolarSample := {p | |(centredDisk K l p).1| ≤ m}
  have hA : NullMeasurableSet A polarLaw := hc.nullMeasurableSet_preimage (measurableSet_le (measurable_fst (α := ℝ) (β := Fld (coreWin K))).abs measurable_const)
  have e1 : muD (rD K l ⁻¹' box K m) = 2 * polarLaw A := muD_fst A
  have e2 : polarLaw A = ∫⁻ p, low K m (centredDisk K l p) ∂polarLaw := by
    rw [← lintegral_indicator_one₀ hA]
    refine lintegral_congr fun p => ?_
    show _ = (if |(centredDisk K l p).1| ≤ m then (1 : ℝ≥0∞) else 0)
    rw [indicator_apply]; rfl
  rw [e1, e2]
  exact ((disk_box hs).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne

end CriticalFK.P935
