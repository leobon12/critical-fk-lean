import CriticalFK.P1860Cut

/-! P1860, part 3: **every caller of an exploration which a tree can visit is nice, with all its targets.** -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 S11
open S07 (cutReadout branchPath)
open P227 (GoodList)

/-- What is used of one caller and all its targets. -/
structure NiceFan (σ : Slice) (n : ℕ) : Prop where
  disk : ∃ s > 0, S04.CircleLength (rim σ n) s
  ends : GoodList (source σ n, target σ n)
  run : ∀ j, NiceRun (branchOf σ n j)
  left : ∀ j, S07.sidePath (branchPath (branchOf σ n j)) .left 0 = arc (rim σ n) (source σ n) (target σ n j)
  right : ∀ j, S07.sidePath (branchPath (branchOf σ n j)) .right 0 = arc (rim σ n) (target σ n j) (source σ n)

theorem NiceRun.scaled {b : ℝ≥0} (hb : 0 < b) {B B' : S07.CriticalBranch} (h : NiceRun B) (r : P230.RunScaled b B B')
    (ht : B'.parent.chart B'.parent.target = B.parent.chart B.parent.target) : NiceRun B' := by
  have hl : B'.exploration.lifetime = (b : ℝ≥0∞) * B.exploration.lifetime := r.path.1
  have h0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hN : B'.exploration.lifetime.toNNReal = b * B.exploration.lifetime.toNNReal := by rw [hl, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have hT : ∀ t : ℝ≥0, S07.completedTrunk B' t = S07.completedTrunk B (b⁻¹ * t) := fun t => by
    have e : b * (b⁻¹ * t) = t := mul_inv_cancel_left₀ hb.ne' t
    have h1 : (t : ℝ≥0∞) < B'.exploration.lifetime ↔ ((b⁻¹ * t : ℝ≥0) : ℝ≥0∞) < B.exploration.lifetime := by
      rw [hl]; nth_rw 1 [← e]
      rw [ENNReal.coe_mul b, ENNReal.mul_lt_mul_iff_right h0 ENNReal.coe_ne_top]
    unfold S07.completedTrunk
    by_cases h2 : (t : ℝ≥0∞) < B'.exploration.lifetime
    · rw [ite_eq_left h2, ite_eq_left (h1.1 h2), ← r.trunk, e]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 (h1.2 h), ht]
  have hmaps : MapsTo (fun t : ℝ≥0 => b⁻¹ * t) (Icc 0 B'.exploration.lifetime.toNNReal) (Icc 0 B.exploration.lifetime.toNNReal) := by
    rintro t ⟨-, h2⟩
    refine ⟨zero_le, ?_⟩
    rw [hN] at h2
    exact (inv_mul_le_iff₀ hb).2 h2
  refine ⟨?_, ?_, fun a t => ?_, fun t => ?_, ⟨?_, ?_⟩, fun i c hc => ?_⟩
  · rw [hl]; exact ENNReal.mul_pos h0 h.born.ne'
  · rw [hl]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top h.dies
  · have := r.path.side a (b⁻¹ * t)
    rw [mul_inv_cancel_left₀ hb.ne' t] at this
    rw [this]
    exact mul_nonneg b.2 (h.nonneg _ _)
  · have h1 := fun a => r.path.jump hb a (b⁻¹ * t)
    rw [mul_inv_cancel_left₀ hb.ne' t] at h1
    rw [h1, h1]
    exact (h.single (b⁻¹ * t)).imp (fun e => by rw [e, mul_zero]) fun e => by rw [e, mul_zero]
  · rw [show S07.completedTrunk B' = S07.completedTrunk B ∘ fun t => b⁻¹ * t from funext hT]
    exact h.trunk.1.comp (continuous_const.mul continuous_id).continuousOn hmaps
  · intro s hs t ht e
    rw [hT, hT] at e
    exact mul_left_cancel₀ (inv_pos.2 hb).ne' (h.trunk.2 (hmaps hs) (hmaps ht) e)
  · obtain ⟨c₀, h1, h2, -, -, h3⟩ := r.offspring' i c hc
    rw [h2, r.trunk, h3]
    exact h.root i c₀ h1

theorem rim_scale {D : S04.DiskState} (h : P223.GoodDisk D) (l : ℝ) :
    ((P229.norm l D).2.2 : Measure ℂ) = (P230.fac (-Real.log l) : ℝ≥0∞) • (D.2.2 : Measure ℂ) := by
  obtain ⟨s, hs, hc⟩ := h.circle
  have := P91.CircleLength.finite hc
  have e : ((S04.diskState 2 D.1).2.2 : Measure ℂ) = (D.2.2 : Measure ℂ) := by
    have h1 : (D.2.2 : Measure ℂ) = (S04.halfLength 2 (MoT.chg 2 hWin Complex.log D.1)).map P91.bd := h.len
    rw [h1] at this
    rw [P91.lengthState_eq, P91.finiteVersion_coe, h1]
  unfold P229.norm
  rw [P230.diskState_shift, ← e]
  exact FiniteMeasure.toMeasure_smul _ _

theorem arc_smul (c : ℝ≥0) (ν : Measure ℂ) (x y : ℂ) : arc ((c : ℝ≥0∞) • ν) x y = c * arc ν x y := by
  rw [arc_eq, arc_eq, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

/-- The disks of all callers are good. -/
theorem disks_ae (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → P223.GoodDisk (quantum r.2.1 n).disk := by
  have := hq.markov
  have h44 := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  refine ae_all_iff.2 fun n => ?_
  by_cases hn : ∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 n).kind ≠ 1
  swap
  · exact ae_of_all _ fun r hr => absurd ⟨_, hr.2⟩ hn
  obtain ⟨b₀, hn⟩ := hn
  have hch : BirthMarginal ((Λ ⊗ₘ q).map fun r => (alone r.2.1).1) n := by
    have := hq.charts n
    rwa [← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at this
  have h1 := ae_imp_of_ae_restrict (P223.ae_good P149.local_chaos h44 (birth_slot hch b₀ hn))
  filter_upwards [ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable h1] with r a hr using a hr.1

/-- Sources and targets are different points of the circle. -/
theorem ends_ae (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → GoodList (source r.2.1 n, target r.2.1 n) := by
  have := hq.markov
  have hPQ := fresh_coupling hq
  let Bad : Set CallerEndpoints := {e | ¬ GoodList e}
  have hB : MeasurableSet Bad := by
    have m : ∀ n : ℕ, Measurable fun e : CallerEndpoints => e.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
    have h1 : {e : CallerEndpoints | GoodList e} = {e | ‖e.1‖ = 1} ∩ ((⋂ i : ℕ, ⋂ j : ℕ, {e | e.2 i = e.2 j → i = j}) ∩
        ⋂ n : ℕ, ({e | ‖e.2 n‖ = 1} ∩ {e | e.2 n ≠ e.1})) := by
      ext e; simp only [GoodList, Function.Injective, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have h2 : MeasurableSet {e : CallerEndpoints | GoodList e} := by
      rw [h1]
      refine (measurableSet_eq_fun measurable_fst.norm measurable_const).inter ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
        (MeasurableSet.iInter fun n => (measurableSet_eq_fun (m n).norm measurable_const).inter (measurableSet_eq_fun (m n) measurable_fst).compl))
      by_cases h : i = j
      · simp [h]
      · have : {e : CallerEndpoints | e.2 i = e.2 j → i = j} = {e | e.2 i = e.2 j}ᶜ := by ext e; simp [h]
        rw [this]; exact (measurableSet_eq_fun (m i) (m j)).compl
    exact h2.compl
  have key : ∀ n, ∀ᵐ r ∂(Λ ⊗ₘ q), (∃ s > 0, S04.CircleLength (rim r.2.1 n) s) → GoodList (source r.2.1 n, target r.2.1 n) := fun n => by
    let ν : ComparisonBase → Measure ℂ := fun b => (b.quantum 0 n).disk.2.2
    have mν : Measurable ν := measurable_subtype_coe.comp (P231.measurable_disk.comp (P227.measurable_quantum 0 n)).snd.snd
    let bad : ComparisonBase → ℝ≥0∞ := fun b => callerEndpointLaw b 0 n Bad
    have hbad : Measurable bad := (Measure.measurable_coe hB).comp (P227.measurable_endpointLaw 0 mν)
    have h1 := P231.ae_slot hPQ 0 n (N := {p | bad p.1 = 0 ∧ p.2 ∈ Bad})
      (((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (measurable_snd hB)) fun b => by
        by_cases hb : bad b = 0
        · exact measure_mono_null (fun e he => he.2) hb
        · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
    filter_upwards [ae_of_ae_map sample_measurable.aemeasurable h1] with r a1 ⟨s, hs, hc⟩
    by_contra hg
    exact a1 ⟨ae_iff.1 ((P227.endpoint_good hs hc).mono fun e he => he.1), hg⟩
  filter_upwards [ae_all_iff.2 key, disks_ae hq] with r h1 h2 n hn using h1 n (h2 n hn).circle

/-- **All callers are nice.** -/
theorem nice_ae (H : CutInputs) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → NiceFan r.2.1 n := by
  have hR := ae_run H unitSplit_law
  rw [← split_mix] at hR
  filter_upwards [branches_run H.h53 H.h57 (P474.critMap_exists_of H.h53') hR hq, disks_ae hq, ends_ae hq] with r h1 h2 h3 n hn
  have hD := h2 n hn
  obtain ⟨s, hs, hc⟩ := hD.circle
  change S04.CircleLength (rim r.2.1 n) s at hc
  have hp : peri r.2.1 n = s := by unfold peri; rw [hc.2.1, ENNReal.toReal_ofReal hs.le]
  have key : ∀ j, NiceRun (branchOf r.2.1 n j) ∧ (branchPath (branchOf r.2.1 n j)).2.val 0 = sides (markedAt r.2.1 n j) := fun j => by
    obtain ⟨g, ⟨a1, a2⟩, a3, a4, a5⟩ := h1 n j hn
    have hr := a3.run a4
    rw [a5]
    refine ⟨a1.scaled (P230.fac_pos _) hr rfl, ?_⟩
    have h4 := hr.path.2 0
    rw [mul_zero] at h4
    rw [h4, a2]
    have h5 : (((unitAt r.2.1 n j).1.1.2.2 : FiniteMeasure ℂ) : Measure ℂ) = (P230.fac (-Real.log (peri r.2.1 n)) : ℝ≥0∞) • rim r.2.1 n :=
      rim_scale hD _
    have h6 : (P230.fac (Real.log (peri r.2.1 n)) : ℝ) * P230.fac (-Real.log (peri r.2.1 n)) = 1 := by
      rw [P230.fac_coe, P230.fac_coe, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    unfold sides
    rw [h5]
    refine Prod.ext ?_ ?_
    · show (P230.fac (Real.log (peri r.2.1 n)) : ℝ) * arc _ _ _ = _
      rw [arc_smul, ← mul_assoc, h6, one_mul]; rfl
    · show (P230.fac (Real.log (peri r.2.1 n)) : ℝ) * arc _ _ _ = _
      rw [arc_smul, ← mul_assoc, h6, one_mul]; rfl
  exact ⟨⟨s, hs, hc⟩, h3 n hn, fun j => (key j).1, fun j => congrArg Prod.fst (key j).2, fun j => congrArg Prod.snd (key j).2⟩

end CriticalFK.P1860
