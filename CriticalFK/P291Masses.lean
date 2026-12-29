import CriticalFK.P291Match
import CriticalFK.P280Density

/-! P291, part 11: `C1_masses`. The law identity is tested with indicators of the two outer lengths. On the left stands the density of the
lengths of `D_2`; on the right, for almost every `T`, the density `n_1(·,T)` of the free length of the chains with trunk length `T`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V

variable {G : Set HField}

/-! ## The free length of a chain with prescribed trunk length -/

/-- Mass of the chains `D_1(·,T)` for a test of the surface. -/
def mass (s : Side) (k : Chain (Bead 2) → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ := ∫⁻ r, k (plainBeads 2 r) ∂chainBy 2 1 s T

theorem measurable_upTo : Measurable fun r : RawChain HField => upTo 1 r :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le (measurable_lab n) measurable_const) (measurable_pi_apply n) measurable_const

theorem measurable_amount (s : Side) : Measurable fun q : ℝ × RawChain HField => 2 / 2 * Real.log (q.1 / (chainLen 2 s q.2).toReal) :=
  measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((measurable_chainLen s).comp measurable_snd).ennreal_toReal))

theorem measurable_entry (s : Side) (n : ℕ) : Measurable fun q : ℝ × RawChain HField =>
    (q.2 n).map fun p => (p.1, IGBlueprint.shift p.2 (2 / 2 * Real.log (q.1 / (chainLen 2 s q.2).toReal))) := by
  have h4 : Measurable fun q : (ℝ × HField) × ℝ => (q.1.1, IGBlueprint.shift q.1.2 q.2) :=
    measurable_fst.fst.prodMk (measurable_sh.comp (measurable_fst.snd.prodMk measurable_snd))
  have h5 : Measurable fun q : ℝ × RawChain HField => (q.2 n, 2 / 2 * Real.log (q.1 / (chainLen 2 s q.2).toReal)) :=
    ((measurable_pi_apply n).comp measurable_snd).prodMk (measurable_amount s)
  exact (measurable_param h4).comp h5

theorem comp₂ {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {F : ℝ → X → Z} {g : X → X} (hF : Measurable fun q : ℝ × X => F q.1 q.2)
    (hg : Measurable g) : Measurable fun q : ℝ × X => F q.1 (g q.2) :=
  hF.comp (measurable_fst.prodMk (hg.comp measurable_snd))

theorem measurable_set₂ (s : Side) : Measurable fun q : ℝ × RawChain HField => setChainLen 2 s q.1 q.2 :=
  measurable_pi_iff.2 fun n => measurable_entry s n

/-- The scaled chain is jointly measurable in the length and the chain. -/
theorem measurable_scaled₂ (s : Side) : Measurable fun q : ℝ × RawChain HField => setChainLen 2 s q.1 (upTo 1 q.2) := by
  exact comp₂ (F := setChainLen 2 s) (g := upTo 1) (measurable_set₂ s) measurable_upTo

theorem measurable_weight (s : Side) : Measurable fun r : RawChain HField => chainLen 2 s (upTo 1 r) ^ (-rate 2 (2 ^ 2 - 1)) :=
  ((measurable_chainLen s).comp measurable_upTo).pow_const _

theorem mass_formula (s : Side) {k : Chain (Bead 2) → ℝ≥0∞} (hk : Measurable k) (T : ℝ) :
    mass s k T = ENNReal.ofReal (rate 2 (2 ^ 2 - 1) * T ^ (rate 2 (2 ^ 2 - 1) - 1)) *
      ∫⁻ r, chainLen 2 s (upTo 1 r) ^ (-rate 2 (2 ^ 2 - 1)) * k (plainBeads 2 (setChainLen 2 s T (upTo 1 r))) ∂chainLaw 2 1 := by
  have hK : Measurable fun r : RawChain HField => k (plainBeads 2 r) := hk.comp (measurable_plainBeads 2)
  have hK' : Measurable fun r : RawChain HField => k (plainBeads 2 (setChainLen 2 s T (upTo 1 r))) := hK.comp (measurable_scaled s T)
  have h := lintegral_withDensity_eq_lintegral_mul (chainLaw 2 1) (measurable_weight s) hK'
  unfold mass chainBy
  rw [lintegral_smul_measure, lintegral_map hK (measurable_scaled s T), smul_eq_mul, h]
  rfl

theorem measurable_mass (s : Side) {k : Chain (Bead 2) → ℝ≥0∞} (hk : Measurable k) : Measurable (mass s k) := by
  have hK : Measurable fun r : RawChain HField => k (plainBeads 2 r) := hk.comp (measurable_plainBeads 2)
  have hK' : Measurable fun q : ℝ × RawChain HField => k (plainBeads 2 (setChainLen 2 s q.1 (upTo 1 q.2))) := hK.comp (measurable_scaled₂ s)
  have hw : Measurable fun q : ℝ × RawChain HField => chainLen 2 s (upTo 1 q.2) ^ (-rate 2 (2 ^ 2 - 1)) := (measurable_weight s).comp measurable_snd
  rw [show mass s k = _ from funext (mass_formula s hk)]
  exact ((measurable_id.pow_const _).const_mul _).ennreal_ofReal.mul (Measurable.lintegral_prod_right' (hw.mul hK'))

/-- The indicator of a length of the chain. -/
def tst (hG : Inv G) (s : Side) (A : Set ℝ) (x : Chain (Bead 2)) : ℝ≥0∞ := A.indicator 1 (tot hG s x).toReal

theorem measurable_tst (hG : Inv G) (s : Side) {A : Set ℝ} (hA : MeasurableSet A) : Measurable (tst hG s A) :=
  (measurable_one.indicator hA).comp (measurable_tot hG s).ennreal_toReal

/-- The coordinate of the bank `s`. -/
def co (s : Side) (p : ℝ × ℝ) : ℝ := s.select p.1 p.2
theorem measurable_co (s : Side) : Measurable (co s) := by cases s; exacts [measurable_fst, measurable_snd]
theorem co_lens (s : Side) (r : RawChain HField) : co s (chainLens 2 r) = (chainLen 2 s r).toReal := by cases s <;> rfl

/-- All beads of `D_1` are in `G`. -/
theorem upto_in (h3 : Q3_chain) (hG : Inv G) (ha : ∀ᵐ h ∂beadLaw 2 3, h ∈ G) : ∀ᵐ r ∂chainUpTo 2 1, ∀ n p, r n = some p → p.2 ∈ G := by
  have h := (h3 2 near_two).2.2.2.1 .right ((allIn G)ᶜ.indicator 1) (measurable_one.indicator (measurable_allIn hG).compl)
  rw [weight_two] at h
  have h0 : ∫⁻ T in Ioi (0 : ℝ), ∫⁻ r, (allIn G)ᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) ∂chainBy 2 1 .right T = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    refine (lintegral_congr_ae ((trunk_one h3 hG ha .right T hT).mono fun r hr => ?_)).trans lintegral_zero
    exact indicator_of_notMem (notMem_compl_iff.2 ((mem_allIn hG r).2 hr.1)) _
  rw [h0] at h
  have hm : Measurable fun r : RawChain HField => (allIn G)ᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) :=
    (measurable_one.indicator (measurable_allIn hG).compl).comp (measurable_plainBeads 2)
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with r hr
  by_contra hn
  have h1 : (allIn G)ᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) = 0 := hr
  rw [indicator_of_mem (mem_compl fun h2 => hn ((mem_allIn hG r).1 h2))] at h1
  exact one_ne_zero h1

theorem measurable_dens (a : Side) : Measurable fun q : ℝ × ℝ => chainDensity 2 1 (a.select q q.swap) := by
  have h : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  cases a
  exacts [h, h.comp measurable_swap]

/-- **The free length of `D_1(·,T)`** (trunk on the bank `s.opp`) has the density `n_1` for almost every `T`. -/
theorem mass_eq (h3 : Q3_chain) (hG : Inv G) (ha : ∀ᵐ h ∂beadLaw 2 3, h ∈ G) (s : Side) {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), mass s.opp (tst hG s A) T =
      ∫⁻ a in Ioi 0, A.indicator 1 a * chainDensity 2 1 (s.select (a, T) (T, a)) := by
  have hden : Measurable fun q : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) q.1 * chainDensity 2 1 (s.select (q.1, q.2) (q.2, q.1)) := by
    refine ((measurable_one.indicator hA).comp measurable_fst).mul ?_
    have := measurable_dens s
    cases s <;> exact this
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_mass _ (measurable_tst hG s hA))
    (Measurable.lintegral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ))) hden) fun B hB _ => ?_
  have hF : Measurable fun x : Chain (Bead 2) => tst hG s A x * tst hG s.opp B x := (measurable_tst hG s hA).mul (measurable_tst hG s.opp hB)
  have h := (h3 2 near_two).2.2.2.1 s.opp _ hF
  have hl := (h3 2 near_two).2.2.2.2.1
  rw [weight_two] at h hl
  have mL : Measurable (chainLens 2) := (measurable_chainLen .left).ennreal_toReal.prodMk (measurable_chainLen .right).ennreal_toReal
  have hI : ∀ (C : Set ℝ), MeasurableSet C → Measurable fun p : ℝ × ℝ => C.indicator (1 : ℝ → ℝ≥0∞) (co s p) := fun C hC =>
    (measurable_one.indicator hC).comp (measurable_co s)
  have hJ : ∀ (C : Set ℝ), MeasurableSet C → Measurable fun p : ℝ × ℝ => C.indicator (1 : ℝ → ℝ≥0∞) (co s.opp p) := fun C hC =>
    (measurable_one.indicator hC).comp (measurable_co s.opp)
  -- the right side of the disintegration
  have e1 : ∫⁻ T in Ioi (0 : ℝ), ∫⁻ r, tst hG s A (plainBeads 2 r) * tst hG s.opp B (plainBeads 2 r) ∂chainBy 2 1 s.opp T =
      ∫⁻ T in B, mass s.opp (tst hG s A) T ∂volume.restrict (Ioi (0 : ℝ)) := by
    rw [← lintegral_indicator hB]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have hT0 : (0 : ℝ) < T := hT
    have k1 : ∫⁻ r, tst hG s A (plainBeads 2 r) * tst hG s.opp B (plainBeads 2 r) ∂chainBy 2 1 s.opp T =
        ∫⁻ r, tst hG s A (plainBeads 2 r) * B.indicator 1 T ∂chainBy 2 1 s.opp T := by
      refine lintegral_congr_ae ((trunk_one h3 hG ha s.opp T hT).mono fun r hr => ?_)
      show _ * B.indicator 1 (tot hG s.opp (plainBeads 2 r)).toReal = _
      rw [tot_eq hG _ hr.1, hr.2, ENNReal.toReal_ofReal hT0.le]
    refine k1.trans ?_
    have k2 : Measurable fun r : RawChain HField => tst hG s A (plainBeads 2 r) := (measurable_tst hG s hA).comp (measurable_plainBeads 2)
    rw [lintegral_mul_const _ k2]
    by_cases hb : T ∈ B
    · rw [indicator_of_mem hb, indicator_of_mem hb, Pi.one_apply, mul_one]; rfl
    · rw [indicator_of_notMem hb, indicator_of_notMem hb, mul_zero]
  -- the left side
  have e2 : ∫⁻ r, tst hG s A (plainBeads 2 r) * tst hG s.opp B (plainBeads 2 r) ∂chainUpTo 2 1 =
      ∫⁻ p in quadrant, chainDensity 2 1 p * (A.indicator 1 (co s p) * B.indicator 1 (co s.opp p)) := by
    have hm : Measurable fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) (co s p) * B.indicator 1 (co s.opp p) := (hI A hA).mul (hJ B hB)
    have k2 := lintegral_withDensity_eq_lintegral_mul (volume.restrict quadrant)
      (Measure.measurable_rnDeriv ((chainUpTo 2 1).map (chainLens 2)) volume) hm
    refine Eq.trans ?_ k2
    show _ = ∫⁻ p, _ ∂(volume.restrict quadrant).withDensity (chainDensity 2 1)
    rw [← hl, lintegral_map hm mL]
    refine lintegral_congr_ae ((upto_in h3 hG ha).mono fun r hr => ?_)
    show A.indicator 1 (tot hG s (plainBeads 2 r)).toReal * B.indicator 1 (tot hG s.opp (plainBeads 2 r)).toReal = _
    simp only [co_lens]
    rw [tot_eq hG _ hr, tot_eq hG _ hr]
  have hf : Measurable fun p : ℝ × ℝ => chainDensity 2 1 p * (A.indicator (1 : ℝ → ℝ≥0∞) (co s p) * B.indicator 1 (co s.opp p)) :=
    (Measure.measurable_rnDeriv _ _).mul ((hI A hA).mul (hJ B hB))
  have key : ∀ T : ℝ, B.indicator (fun T => ∫⁻ a in Ioi 0, A.indicator 1 a * chainDensity 2 1 (s.select (a, T) (T, a))) T =
      ∫⁻ a in Ioi 0, chainDensity 2 1 (s.select (a, T) (T, a)) * (A.indicator 1 a * B.indicator 1 T) := fun T => by
    by_cases hb : T ∈ B
    · rw [indicator_of_mem hb]
      refine lintegral_congr fun a => ?_
      rw [indicator_of_mem hb, Pi.one_apply, mul_one, mul_comm]
    · rw [indicator_of_notMem hb]
      simp only [indicator_of_notMem hb, mul_zero, lintegral_zero]
  have e3 : ∫⁻ p in quadrant, chainDensity 2 1 p * (A.indicator 1 (co s p) * B.indicator 1 (co s.opp p)) =
      ∫⁻ T in B, (∫⁻ a in Ioi 0, A.indicator 1 a * chainDensity 2 1 (s.select (a, T) (T, a))) ∂volume.restrict (Ioi (0 : ℝ)) := by
    rw [← lintegral_indicator hB]
    simp only [key]
    unfold quadrant
    cases s with
    | left => exact setLIntegral_prod_symm (μ := volume) (ν := volume) _ hf.aemeasurable
    | right => exact setLIntegral_prod (μ := volume) (ν := volume) _ hf.aemeasurable
  exact e1.symm.trans (h.symm.trans (e2.trans e3))

/-! ## The two densities -/

/-- `∫ n_1(a,T) n_1(T,b) dT`. -/
def conv (p : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ T in Ioi (0 : ℝ), n1 p.1 T * n1 T p.2

theorem measurable_conv₃ : Measurable fun q : (ℝ × ℝ) × ℝ => n1 q.1.1 q.2 * n1 q.2 q.1.2 := by
  have h : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  exact (h.comp (measurable_fst.fst.prodMk measurable_snd)).mul (h.comp (measurable_snd.prodMk measurable_fst.snd))

theorem measurable_conv : Measurable conv := Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) measurable_conv₃

/-- The identity on rectangles. -/
theorem rect_eq (h1 : C1) (h2 : Q3_disk) (h3 : Q3_density) (h4 : Q3_chain) (hG : Inv G) (ha : ∀ᵐ h ∂beadLaw 2 3, h ∈ G)
    [IsProbabilityMeasure (trunkLaw 2)] {c : ℝ≥0∞}
    (hc : ∀ F : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞, Measurable F → ∫⁻ p, F (Cut.sides 2 p) ∂(D2.prod (trunkLaw 2)) =
        c * weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) fun r r' => F (plainBeads 2 r, plainBeads 2 r'))
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * (A.indicator 1 p.1 * B.indicator 1 p.2) =
      ∫⁻ p in quadrant, (c * conv p) * (A.indicator 1 p.1 * B.indicator 1 p.2) := by
  have mA : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have mB : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have mAB : Measurable fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) p.1 * B.indicator 1 p.2 := (mA.comp measurable_fst).mul (mB.comp measurable_snd)
  have h := hc (fun q => tst hG .left A q.1 * tst hG .right B q.2)
    (((measurable_tst hG .left hA).comp measurable_fst).mul ((measurable_tst hG .right hB).comp measurable_snd))
  -- the disk
  have hev : ∀ᵐ p ∂D2.prod (trunkLaw 2), Cut.sides 2 p ∈ ok hG := sides_ok hG h1.1 (trunk_one h4 hG ha .right) (trunk_one h4 hG ha .left)
  have mS : Measurable (sideLens 2) := (measurable_len .left).ennreal_toReal.prodMk (measurable_len .right).ennreal_toReal
  have e1 : ∫⁻ p, tst hG .left A (Cut.sides 2 p).1 * tst hG .right B (Cut.sides 2 p).2 ∂(D2.prod (trunkLaw 2)) =
      ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * (A.indicator 1 p.1 * B.indicator 1 p.2) := by
    have k1 : ∫⁻ p, tst hG .left A (Cut.sides 2 p).1 * tst hG .right B (Cut.sides 2 p).2 ∂(D2.prod (trunkLaw 2)) =
        ∫⁻ p : HField × Curve, A.indicator 1 (sideLens 2 p.1).1 * B.indicator 1 (sideLens 2 p.1).2 ∂(D2.prod (trunkLaw 2)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hev, h1.2] with p k2 k3
      have hg : Good p.2 := ⟨k3.1, k3.2.1⟩
      obtain ⟨d, hd⟩ := k3.2.2.1
      obtain ⟨k4, -⟩ := Cut_totals_of p d k3 hd
      obtain ⟨k5, -, -⟩ := even_of hG hg k2 d hd
      show A.indicator 1 (tot hG .left (Cut.side 2 .left p)).toReal * B.indicator 1 (tot hG .right (Cut.side 2 .right p)).toReal = _
      rw [side_eq hg hd, side_eq hg hd, tot_eq hG _ (k5 .left), tot_eq hG _ (k5 .right), k4, k4]
      rfl
    have m1 : Measurable fun h : HField => A.indicator (1 : ℝ → ℝ≥0∞) (sideLens 2 h).1 * B.indicator 1 (sideLens 2 h).2 := mAB.comp mS
    have m3 : Measurable fun p : HField × Curve => A.indicator (1 : ℝ → ℝ≥0∞) (sideLens 2 p.1).1 * B.indicator 1 (sideLens 2 p.1).2 := m1.comp measurable_fst
    rw [k1, lintegral_prod _ m3.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have k6 := (h3 (fun _ => 2) (Or.inl rfl) 2 near_two).1
    have k7 : (volume.restrict quadrant).withDensity (beadDensity 2 2) =
        (volume.restrict quadrant).withDensity fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) := withDensity_congr_ae h2.1
    have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) :=
      ((measurable_fst.add measurable_snd).pow_const _).ennreal_ofReal
    have k8 := lintegral_map (μ := D2) mAB mS
    rw [show D2.map (sideLens 2) = _ from k6, k7, lintegral_withDensity_eq_lintegral_mul _ m2 mAB] at k8
    exact k8.symm
  -- the chains
  have e2 : weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => tst hG .left A (plainBeads 2 r) * tst hG .right B (plainBeads 2 r')) =
      ∫⁻ p in quadrant, conv p * (A.indicator 1 p.1 * B.indicator 1 p.2) := by
    have k1 : ∀ T, ∫⁻ r, ∫⁻ r', tst hG .left A (plainBeads 2 r) * tst hG .right B (plainBeads 2 r') ∂chainBy 2 1 .left T ∂chainBy 2 1 .right T =
        mass .right (tst hG .left A) T * mass .left (tst hG .right B) T := fun T =>
      lintegral_lintegral_mul ((measurable_tst hG .left hA).comp (measurable_plainBeads 2)).aemeasurable
        ((measurable_tst hG .right hB).comp (measurable_plainBeads 2)).aemeasurable
    unfold weldInt
    simp only [k1]
    have hd : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
    have k2 : ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), mass .right (tst hG .left A) T * mass .left (tst hG .right B) T =
        ∫⁻ p, (A.indicator 1 p.1 * n1 p.1 T) * (B.indicator 1 p.2 * n1 T p.2) ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [mass_eq h4 hG ha .left hA, mass_eq h4 hG ha .right hB] with T t1 t2
      rw [show mass .right (tst hG .left A) T = _ from t1, show mass .left (tst hG .right B) T = _ from t2]
      exact (lintegral_prod_mul (f := fun a => A.indicator 1 a * n1 a T) (g := fun b => B.indicator 1 b * n1 T b)
        (mA.mul (hd.comp (measurable_id.prodMk measurable_const))).aemeasurable
        (mB.mul (hd.comp (measurable_const.prodMk measurable_id))).aemeasurable).symm
    rw [lintegral_congr_ae k2, Measure.prod_restrict]
    have hm : Measurable fun q : ℝ × (ℝ × ℝ) => (A.indicator (1 : ℝ → ℝ≥0∞) q.2.1 * n1 q.2.1 q.1) * (B.indicator 1 q.2.2 * n1 q.1 q.2.2) :=
      ((mA.comp measurable_snd.fst).mul (hd.comp (measurable_snd.fst.prodMk measurable_fst))).mul
        ((mB.comp measurable_snd.snd).mul (hd.comp (measurable_fst.prodMk measurable_snd.snd)))
    rw [lintegral_lintegral_swap (f := fun (T : ℝ) (p : ℝ × ℝ) => (A.indicator 1 p.1 * n1 p.1 T) * (B.indicator 1 p.2 * n1 T p.2)) hm.aemeasurable]
    refine lintegral_congr fun p => ?_
    unfold conv
    have k3 : Measurable fun T : ℝ => n1 p.1 T * n1 T p.2 := measurable_conv₃.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ k3]
    refine lintegral_congr fun T => ?_
    ring
  have k4 : Measurable fun p : ℝ × ℝ => conv p * (A.indicator 1 p.1 * B.indicator 1 p.2) := measurable_conv.mul mAB
  rw [← e1, h, e2, ← lintegral_const_mul _ k4]
  refine lintegral_congr fun p => ?_
  rw [mul_assoc]

/-- **`C1_masses`**. -/
theorem C1_masses_of (h1 : CriticalFK.S41.C1) (h2 : CriticalFK.S41.Q3_disk) (h4 : CriticalFK.S41.Q3_chain) :
    CriticalFK.S41.C1_masses := by
  have h3 := P280.Q3_density_of
  obtain ⟨G, hG, ha⟩ := exists_inv 3
  obtain ⟨-, c, c0, c1, hc⟩ := h1.1
  have : IsProbabilityMeasure (trunkLaw 2) := by
    rw [trunk_two]
    exact Lib.StageLaw.isProbabilityMeasure_chordal (by norm_num) (Lib.N7_1.legal_adj (by norm_num) (by norm_num)).1
  refine ⟨c, c0, c1, ?_⟩
  have m1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) :=
    ((measurable_fst.add measurable_snd).pow_const _).ennreal_ofReal
  have m2 : Measurable fun p : ℝ × ℝ => c * conv p := measurable_conv.const_mul c
  have hq : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  refine (withDensity_eq_iff_of_sigmaFinite m1.aemeasurable m2.aemeasurable).1 ?_
  have hR : ∀ (f : ℝ × ℝ → ℝ≥0∞), Measurable f → ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      (volume.restrict quadrant).withDensity f (A ×ˢ B) = ∫⁻ p in quadrant, f p * (A.indicator 1 p.1 * B.indicator 1 p.2) := fun f hf A B hA hB => by
    rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB)]
    refine lintegral_congr fun p => ?_
    by_cases k1 : p.1 ∈ A <;> by_cases k2 : p.2 ∈ B <;> simp [indicator, k1, k2]
  let S : ℕ → Set ℝ := fun n => Ioo (1 / ((n : ℝ) + 1)) (n + 1) ∪ Iic 0
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Ioo.union measurableSet_Iic
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) (fun n => S n ×ˢ S n)
    generateFrom_prod.symm isPiSystem_prod ?_ (fun n => ⟨S n, hS n, S n, hS n, rfl⟩) (fun n => ?_) ?_
  · refine eq_univ_of_forall fun p => ?_
    have hx : ∀ x : ℝ, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → x ∈ S m := fun x => by
      rcases le_or_gt x 0 with h | h
      · exact ⟨0, fun m _ => Or.inr h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      obtain ⟨k, hk⟩ := exists_nat_gt x
      refine ⟨max n k, fun m hm => Or.inl ⟨?_, ?_⟩⟩
      · refine lt_of_le_of_lt ?_ hn
        have : (n : ℝ) ≤ m := by exact_mod_cast (le_max_left n k).trans hm
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · have : (k : ℝ) ≤ m := by exact_mod_cast (le_max_right n k).trans hm
        linarith
    obtain ⟨n, hn⟩ := hx p.1
    obtain ⟨k, hk⟩ := hx p.2
    exact mem_iUnion.2 ⟨max n k, hn _ (le_max_left _ _), hk _ (le_max_right _ _)⟩
  · have hsub : (S n ×ˢ S n) ∩ quadrant ⊆ Ioo (1 / ((n : ℝ) + 1)) (n + 1) ×ˢ Ioo (1 / ((n : ℝ) + 1)) (n + 1) := by
      rintro p ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1.resolve_right fun h => absurd (mem_Iic.1 h) (not_le.2 (mem_Ioi.1 h3)), h2.resolve_right fun h => absurd (mem_Iic.1 h) (not_le.2 (mem_Ioi.1 h4))⟩
    have hv : volume ((S n ×ˢ S n) ∩ quadrant) < ⊤ := by
      refine (measure_mono hsub).trans_lt ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    rw [withDensity_apply _ ((hS n).prod (hS n)), Measure.restrict_restrict ((hS n).prod (hS n))]
    refine (lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (-2 : ℝ))) measurable_const fun p hp => ?_)
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)).ne
    obtain ⟨h5, h6⟩ := hsub hp
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h0 ?_ (by norm_num))
    linarith [h5.1, h6.1]
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [hR _ m1 A B hA hB, hR _ m2 A B hA hB]
    exact rect_eq h1 h2 h3 h4 hG ha hc hA hB

#print axioms C1_masses_of

end CriticalFK.P291
