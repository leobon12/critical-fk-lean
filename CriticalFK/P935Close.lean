import CriticalFK.P935TV
import CriticalFK.P935End
import CriticalFK.P850Spun
import CriticalFK.P601

/-! P935 (8): one coupling (`Step`). The disk is turned back by its angle, which is read from the turned disk by a second gluing. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616 P723
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-! ## Deterministic -/

theorem close_of {K l δ θ : ℝ} {q : ℝ × S01.ShapeSample} {Γ Δ : LoopCollection} {p : PolarSample} {h : PField}
    (e : rS K (q, Γ) = rD K l (p, Δ)) (hT : ¬ lastTime p.1 p.2.2 ≤ K)
    (h1 : ¬ S01.criticalChaos (twoEndedAt q) (points (coreWin K)) + ENNReal.ofReal δ < S49.mass 2 (twoEndedAt q))
    (h2 : ¬ S49.mass 2 (centredDisk K l p).2 + ENNReal.ofReal δ < S49.mass 2 (polarDisk l p)) (hpos : 0 < S49.mass 2 (twoEndedAt q))
    (hg : P47.CriticalGood h) (ht : turnBy 2 θ h = polarDisk l p) : Close K δ ((twoEndedAt q, Γ), (h, turnL θ Δ)) := by
  rw [not_le] at hT
  set T := lastTime p.1 p.2.2 with hTd
  have e1 : (centredSphere K q).2 = (centredDisk K l p).2 := congrArg (fun z : ZZ K => z.1.2) e
  have e2 : near K Γ = near K (bigL T Δ) := congrArg (fun z : ZZ K => z.2) e
  have e3 : (centredDisk K l p).2 = chg 2 (coreWin K) (dil T) (polarDisk l p) := ite_eq_left hT
  have e4 : restrictField (coreWin K) (twoEndedAt q) = chg 2 (coreWin K) (fun z => turnC θ * expC (-T) * z) h := by
    rw [← seen_field hT.le h, ht, ← e3, ← e1]; rfl
  have hc : ‖turnC θ * expC (-T)‖ = Real.exp (-T) := by rw [norm_mul, turnC_norm, one_mul, norm_expC]
  refine ⟨⟨turnC θ * expC (-T), ⟨mul_ne_zero (turnC_ne θ) (expC_ne _), ?_⟩, e4, seen_loops e2⟩, ?_, ?_⟩
  · rw [hc, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  · refine (not_lt.1 h1).trans ?_
    gcongr
    rw [← mass_core hpos, e4]
    exact mass_chg_le hg (conf_seen θ hT.le)
  · show S49.mass 2 h ≤ _
    rw [← mass_turn hg θ, ht]
    refine (not_lt.1 h2).trans ?_
    gcongr
    rw [← e1]
    show S49.mass 2 (restrictField (coreWin K) (twoEndedAt q)) ≤ _
    rw [mass_core hpos]
    unfold S49.mass
    rw [P291.area_two]
    exact measure_mono (subset_univ _)

/-! ## Laws -/

theorem map_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ ν : Measure A} (h : μ ≤ ν) {f : A → B} (hf : AEMeasurable f ν) :
    μ.map f ≤ ν.map f := Measure.le_iff.2 fun s hs => by
  rw [Measure.map_apply_of_aemeasurable hf hs, Measure.map_apply_of_aemeasurable (hf.mono_measure h) hs]; exact h _

theorem turnMap_law (hN : S43.NestedDisk) (M : Measure PField) [SFinite M] : ((angleLaw.prod M).prod nest).map turnMap = M.prod nest := by
  refine Measure.ext fun N hNm => ?_
  rw [Measure.map_apply turnMap_meas hNm, Measure.prod_apply (turnMap_meas hNm), Measure.prod_apply hNm]
  have e : (angleLaw.prod M).map Prod.snd = M := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  conv_rhs => rw [← e]
  rw [lintegral_map (measurable_measure_prodMk_left hNm) measurable_snd]
  exact lintegral_congr fun p => turnMap_section hN hNm p

abbrev YY := (ℝ × PField) × LoopCollection
/-- Angle, disk, loops; the mass is `l⁻²` times. -/
def muY (l : ℝ) : Measure YY := ENNReal.ofReal (l ^ (-2 : ℝ)) • (angleLaw.prod (discLaw 2 l)).prod nest
def spin (y : YY) : PField × LoopCollection := (turnBy 2 y.1.1 y.1.2, y.2)
def flat' (l : ℝ) (x : XD) : PField × LoopCollection := (polarDisk l x.1, x.2)

theorem spin_meas : Measurable spin := (turnBy_meas.comp measurable_fst).prodMk measurable_snd

theorem disc_sfin {l : ℝ} (hl : 0 < l) : SFinite (discLaw 2 l) := (P601.E1_marks_of l hl).1

theorem spin_law {l : ℝ} (hl : 0 < l) : (muY l).map spin = ENNReal.ofReal (l ^ (-2 : ℝ)) • (spunLaw 2 l).prod nest := by
  have := disc_sfin hl
  rw [muY, Measure.map_smul _ spin_meas.aemeasurable, spunLaw, (map_left (ν := nest) turnBy_meas.aemeasurable).1]; rfl

theorem turn_law (hN : S43.NestedDisk) {l : ℝ} (hl : 0 < l) : (muY l).map turnMap = diskLaw l := by
  have := disc_sfin hl
  rw [muY, Measure.map_smul _ turnMap_meas.aemeasurable, turnMap_law hN]; rfl

theorem flat_meas {l : ℝ} (h : AEMeasurable (polarDisk l) polarLaw) : AEMeasurable (flat' l) muD :=
  (fst_aem h).prodMk measurable_snd.aemeasurable

theorem flat_law {l : ℝ} (hl : 0 < l) (hp : E1_polar) : muD.map (flat' l) = (muY l).map spin := by
  obtain ⟨h1, h2⟩ := hp l hl
  have e := (map_left (ν := nest) (polar_two h1)).1
  have e2 : ENNReal.ofReal (l ^ (-2 : ℝ)) * ENNReal.ofReal (2 * l ^ 2) = 2 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
    have : l ^ (-2 : ℝ) * (2 * l ^ 2) = 2 := by
      rw [← Real.rpow_natCast l 2, mul_left_comm, ← Real.rpow_add hl]; norm_num
    rw [this]; simp
  rw [spin_law hl, h2, ← Measure.prod_smul_left, smul_smul, e2, ← Measure.map_smul _ h1, e]; rfl

theorem spun_sigma {l : ℝ} (hl : 0 < l) : SigmaFinite ((muY l).map spin) := by
  have h := P850.area_law hl P601.E1_chart_of P601.E1_marks_of
  have h1 : SigmaFinite (spunLaw 2 l) := by
    refine SigmaFinite.of_map _ h.1 ?_
    rw [h.2.2]
    refine SigmaFinite.withDensity_of_ne_top' fun v => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    unfold S04.areaDensity
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  rw [spin_law hl, ← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

/-- The angle and the disk above the first coupling. -/
theorem second {l : ℝ} (hl : 0 < l) (hp : E1_polar) (P : Measure (XS × XD)) [IsFiniteMeasure P] (h : P.map Prod.snd ≤ muD) :
    ∃ W : Measure ((XS × XD) × YY), W.map Prod.fst ≤ P ∧ W.map Prod.snd ≤ muY l ∧ (∀ᵐ r ∂W, flat' l r.1.2 = spin r.2) ∧ W univ = P univ := by
  have i1 := spun_sigma hl
  have hf := flat_meas (hp l hl).1
  have hT : AEMeasurable (fun x : XS × XD => flat' l x.2) P := (hf.mono_measure h).comp_measurable measurable_snd
  have e : P.map (fun x : XS × XD => flat' l x.2) = (P.map Prod.snd).map (flat' l) :=
    (AEMeasurable.map_map_of_aemeasurable (hf.mono_measure h) measurable_snd.aemeasurable).symm
  have hle : P.map (fun x : XS × XD => flat' l x.2) ≤ (muY l).map spin := by
    rw [e, ← flat_law hl hp]; exact map_le h hf
  have : StandardBorelSpace S01.ShapeSample := shape_std
  have : StandardBorelSpace S01.VectorPath := inferInstanceAs (StandardBorelSpace (Fin 3 → MoT.HalfPath))
  have : StandardBorelSpace PolarSample := inferInstanceAs (StandardBorelSpace ((S01.VectorPath × S01.VectorPath) × PField × ℝ))
  have : Nonempty YY := ⟨((0, 0), ST3.emptyCollection)⟩
  obtain ⟨R, r1, r2, r3, r4⟩ := glue hT spin_meas.aemeasurable le_rfl hle
  exact ⟨R, r1, r2, r3, by rw [r4, Measure.map_apply_of_aemeasurable hT MeasurableSet.univ, preimage_univ]⟩

end CriticalFK.P935
