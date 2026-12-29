import CriticalFK.P157Swap

/-! P157: the bound of the images of the boundary for a disk known only as a quantum surface
(p. 66: "the scaling bound of E4.1 for every child"). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

lemma standard_bas : StandardBorelSpace Bas := by
  have a : StandardBorelSpace (ℝ × StripNoise) := inferInstance
  have b : StandardBorelSpace ℂ := inferInstance
  exact StandardBorelSpace.prod

/-- **The estimate for one random disk**, whose class has the law of a critical disk of a random perimeter. -/
theorem copy_bound (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hw : S06.U4_7_whole) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : Ω → S05.D) (l : Ω → ℝ),
      Measurable d → Measurable l → LocGFF dWin (P.map fun ω => S05.unitField 2 (d ω).1) → (∀ᵐ ω ∂P, 0 < l ω) →
      (∀ f : S05.D → ℝ≥0∞, Measurable f → S05.RootInvariant 2 f → (∀ x, f x ≤ 1) →
        ∫⁻ ω, f (d ω) ∂P = ∫⁻ ω, ∫⁻ x, f x ∂S05.K 2 (l ω) ∂P) →
      ∀ t > 0, ∃ S : Set Ω, MeasurableSet S ∧
        P S ≤ ENNReal.ofReal (t ^ (-M)) * ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (l ω ^ (xi0 * M)) ∂P ∧
        ∀ᵐ ω ∂P, ω ∉ S → ImageBound 2 (d ω).1.1 boundaryCircle (ENNReal.ofReal t) := by
  obtain ⟨C, H, mH, bH, hH⟩ := scaled_bound h1 h2 hw hM
  refine ⟨C, fun Ω _ P _ d l md ml Ld hl hf t ht => ?_⟩
  have := (P131.data_of h1 h2 (Or.inr rfl) one_pos).shape
  set ν := P.map l with hνdef
  have : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, Measure.map_apply ml MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hν : ∀ᵐ x ∂ν, 0 < x := (ae_map_iff ml.aemeasurable measurableSet_Ioi).2 hl
  have hB := base_prob h1 h2 hν
  have mr := P107.measurable_root 2
  have mrd : Measurable fun ω => P107.root 2 (d ω) := mr.comp md
  have mrk : Measurable fun q => P107.root 2 (dk q) := mr.comp measurable_dk
  set T : Bas → ℝ≥0∞ := fun q => H q.1.2 * ENNReal.ofReal (q.1.1 ^ xi0) with hT
  have mT : Measurable T := (mH.comp measurable_fst.snd).mul (measurable_fst.fst.pow_const _).ennreal_ofReal
  have hlaw : P.map (fun ω => P107.root 2 (d ω)) = (baseLaw ν).map (fun q => P107.root 2 (dk q)) := by
    refine Measure.ext fun S hS => ?_
    have hS' := mr hS
    rw [Measure.map_apply mrd hS, Measure.map_apply mrk hS]
    have e1 := hf ((P107.root 2 ⁻¹' S).indicator 1) (measurable_one.indicator hS')
      (fun x x' f a b c' e g i j => by
        have := P107.root_inv 2 x x' f a b c' e g i j
        have hi : x ∈ P107.root 2 ⁻¹' S ↔ x' ∈ P107.root 2 ⁻¹' S := by
          change P107.root 2 x ∈ S ↔ P107.root 2 x' ∈ S
          rw [this]
        by_cases hx : x ∈ P107.root 2 ⁻¹' S
        · rw [indicator_of_mem hx, indicator_of_mem (hi.1 hx)]; rfl
        · rw [indicator_of_notMem hx, indicator_of_notMem fun k => hx (hi.2 k)])
      (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    have mKS : Measurable fun l => S05.K 2 l (P107.root 2 ⁻¹' S) :=
      (Measure.measurable_coe hS').comp (P101.measurable_K (Or.inr rfl))
    have e2 := base_law (ν := ν) h1 h2 hS'
    rw [show (fun q => P107.root 2 (dk q)) ⁻¹' S = dk ⁻¹' (P107.root 2 ⁻¹' S) from rfl, e2, hνdef,
      lintegral_map mKS ml]
    have e3 : ∫⁻ ω, (P107.root 2 ⁻¹' S).indicator 1 (d ω) ∂P = P ((fun ω => P107.root 2 (d ω)) ⁻¹' S) := by
      rw [← lintegral_indicator_one (mrd hS)]; rfl
    rw [← e3, e1]
    exact lintegral_congr fun ω => lintegral_indicator_one hS'
  obtain ⟨κ, hκ, hR⟩ := copy_kernel P (baseLaw ν) (Y := fun q => (dk q, T q)) mrd mrk
    (measurable_dk.prodMk mT) hlaw
  set Θ := P ⊗ₘ κ with hRdef
  have mX : Measurable fun q : Ω × (S05.D × ℝ≥0∞) => (P107.root 2 (d q.1), q.2) :=
    (mrd.comp measurable_fst).prodMk measurable_snd
  have mY : Measurable fun q : Bas => (P107.root 2 (dk q), (dk q, T q)) :=
    mrk.prodMk (measurable_dk.prodMk mT)
  -- what holds for the copy
  have c1 : ∀ᵐ q ∂Θ, P107.root 2 (d q.1) = P107.root 2 q.2.1 := by
    have hE : MeasurableSet {z : S05.D × (S05.D × ℝ≥0∞) | z.1 = P107.root 2 z.2.1} :=
      measurableSet_eq_fun measurable_fst (mr.comp measurable_snd.fst)
    have := (ae_map_iff (μ := baseLaw ν) mY.aemeasurable hE).2 (Eventually.of_forall fun q : Bas => rfl)
    rw [← hR] at this
    exact ae_of_ae_map mX.aemeasurable this
  have c2 : ∀ᵐ q ∂Θ, P107.Ok q.2.1 := by
    have := (ae_map_iff (μ := baseLaw ν) mY.aemeasurable (P107.measurableSet_ok.preimage measurable_snd.fst)).2 (base_ok h1 h2 hν)
    rw [← hR] at this
    exact ae_of_ae_map mX.aemeasurable this
  have c3 : ∀ᵐ q ∂Θ, ImageBound 2 q.2.1.1.1 boundaryCircle q.2.2 := by
    have := standard_bas
    have := P131.ae_push (P := baseLaw ν) mY (p := fun z => ImageBound 2 z.2.1.1.1 boundaryCircle z.2.2)
      ((fst_ac _ _).ae (hH ν hν))
    rw [← hR] at this
    exact ae_of_ae_map mX.aemeasurable this
  have mu : Measurable fun x : S05.D => S05.unitField 2 x.1 := (measurable_chg 2 P132.conf_lg).comp measurable_fst.fst
  have mu1 : Measurable fun z : S05.D × ℝ≥0∞ => S05.unitField 2 z.1.1 := mu.comp measurable_fst
  have mud : Measurable fun ω => S05.unitField 2 (d ω).1 := mu.comp md
  have e2 : Θ.map Prod.snd = (baseLaw ν).map (fun q => (dk q, T q)) := by
    have := congrArg (Measure.map Prod.snd) hR
    rwa [Measure.map_map measurable_snd mX, Measure.map_map measurable_snd mY] at this
  have Ly : LocGFF dWin (Θ.map fun q => S05.unitField 2 q.2.1.1) := by
    have := congrArg (Measure.map fun z : S05.D × ℝ≥0∞ => S05.unitField 2 z.1.1) e2
    rw [Measure.map_map mu1 measurable_snd,
      Measure.map_map mu1 (measurable_dk.prodMk mT)] at this
    change Θ.map (fun q => S05.unitField 2 q.2.1.1) = (baseLaw ν).map (fun q => uf q.1.1 q.1.2) at this
    rw [this]; exact base_loc h1 h2 hν
  have Ld' : LocGFF dWin (Θ.map fun q => S05.unitField 2 (d q.1).1) := by
    have h : Θ.map Prod.fst = P := Measure.fst_compProd P κ
    have : Θ.map (fun q => S05.unitField 2 (d q.1).1) = P.map fun ω => S05.unitField 2 (d ω).1 := by
      conv_rhs => rw [← h]
      rw [Measure.map_map mud measurable_fst]; rfl
    rw [this]; exact Ld
  have c4 := move_ae (md.comp measurable_fst) measurable_snd.fst Ld' Ly c2 c1
  have c5 : ∀ᵐ q ∂Θ, q.2.2 ≤ ENNReal.ofReal t → ImageBound 2 (d q.1).1.1 boundaryCircle (ENNReal.ofReal t) := by
    filter_upwards [c3, c4] with q a b hq
    refine b _ fun F hF hFc n x hx ε hε => ?_
    obtain ⟨v, hv, p, hp⟩ := a F hF hFc n x hx ε hε
    exact ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.trans (add_le_add_left hq _)⟩⟩
  -- the exceptional event
  set B : Set (S05.D × ℝ≥0∞) := {y | ENNReal.ofReal t < y.2} with hB'
  have mB : MeasurableSet B := measurableSet_lt measurable_const measurable_snd
  have mκ : Measurable fun ω => κ ω B := κ.measurable_coe mB
  refine ⟨{ω | 1 ≤ κ ω B}, measurableSet_le measurable_const mκ, ?_, ?_⟩
  · have a1 : P {ω | 1 ≤ κ ω B} ≤ ∫⁻ ω, κ ω B ∂P := by
      have := mul_meas_ge_le_lintegral (μ := P) mκ 1
      rwa [one_mul] at this
    have a2 : ∫⁻ ω, κ ω B ∂P = baseLaw ν {q | ENNReal.ofReal t < T q} := by
      have h3 : Θ (Prod.snd ⁻¹' B) = ∫⁻ ω, κ ω B ∂P := by
        rw [hRdef, Measure.compProd_apply (measurable_snd mB)]; rfl
      rw [← h3, ← Measure.map_apply measurable_snd mB, e2, Measure.map_apply (measurable_dk.prodMk mT) mB]; rfl
    have ht0 : ENNReal.ofReal t ^ M ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
    have ht1 : ENNReal.ofReal t ^ M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hM.le ENNReal.ofReal_ne_top
    have a3 : ENNReal.ofReal t ^ M * baseLaw ν {q | ENNReal.ofReal t < T q} ≤ ∫⁻ q, T q ^ M ∂baseLaw ν := by
      refine le_trans ?_ (mul_meas_ge_le_lintegral (mT.pow_const M) (ENNReal.ofReal t ^ M))
      exact mul_le_mul_right (measure_mono fun q hq => ENNReal.rpow_le_rpow (le_of_lt hq) hM.le) _
    have a4 : ∫⁻ q, T q ^ M ∂baseLaw ν ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (l ω ^ (xi0 * M)) ∂P := by
      have mG : Measurable fun p : ℝ × StripNoise => (H p.2 * ENNReal.ofReal (p.1 ^ xi0)) ^ M :=
        ((mH.comp measurable_snd).mul (measurable_fst.pow_const _).ennreal_ofReal).pow_const M
      have b1 : ∫⁻ q, T q ^ M ∂baseLaw ν ≤ ∫⁻ p, (H p.2 * ENNReal.ofReal (p.1 ^ xi0)) ^ M ∂ν.prod (shapeLaw 2) := by
        rw [baseLaw, Measure.lintegral_compProd (mT.pow_const M)]
        refine lintegral_mono fun p => ?_
        simp only [hT, lintegral_const]
        exact mul_le_of_le_one_right zero_le (P91.lengthProbability_le _)
      refine b1.trans ?_
      rw [lintegral_prod _ mG.aemeasurable]
      have b2 : ∀ᵐ x ∂ν, ∫⁻ ω, (H ω * ENNReal.ofReal (x ^ xi0)) ^ M ∂shapeLaw 2 ≤
          ENNReal.ofReal C * ENNReal.ofReal (x ^ (xi0 * M)) := by
        filter_upwards [hν] with x hx
        have e : ENNReal.ofReal (x ^ xi0) ^ M = ENNReal.ofReal (x ^ (xi0 * M)) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _), ← Real.rpow_mul hx.le]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hM.le, e]
        rw [lintegral_mul_const _ (mH.pow_const M)]
        gcongr
      refine (lintegral_mono_ae b2).trans ?_
      have mz : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (xi0 * M)) := (measurable_id.pow_const _).ennreal_ofReal
      rw [lintegral_const_mul _ mz, hνdef, lintegral_map mz ml]
    have a5 : ENNReal.ofReal (t ^ (-M)) = (ENNReal.ofReal t ^ M)⁻¹ := by
      rw [Real.rpow_neg ht.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _), ENNReal.ofReal_rpow_of_pos ht]
    rw [a5, mul_assoc]
    refine (a1.trans a2.le).trans ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ht1), mul_comm]
    exact a3.trans a4
  · filter_upwards [Measure.ae_ae_of_ae_compProd c5] with ω hω hS
    have hS' : κ ω B < 1 := not_le.1 hS
    by_contra hn
    refine absurd hS' (not_lt.2 ?_)
    have : ∀ᵐ y ∂κ ω, y ∈ B := hω.mono fun y hy => by
      by_contra hy'
      exact hn (hy (not_lt.1 hy'))
    rw [(prob_compl_eq_zero_iff mB).1 this]

end CriticalFK.P157
