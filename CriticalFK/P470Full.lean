import CriticalFK.P470Root
import CriticalFK.P470Path
import CriticalFK.P231Tests

/-! P470, part 25: the marked jump disks, with a weight of the path, and with a test of the last disk which depends on the path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 (LengthPath sideValue jump pre jumpPayload positiveSplits RootInvariant K Split)
open S07 (CriticalBranch CornerPath branchPath FullMarkedLaw CornerRegular IsJump toBool sideJump branchJumpPayload branchJumpKernel)

/-- A jump of a path of lengths, before a time at which both lengths are positive. -/
def Jmp (v : LengthPath) (T : ℝ≥0) (p : ℝ≥0 × Bool) : Prop := 0 < p.1 ∧ p.1 ≤ T ∧ sideValue (jump v p.1) p.2 ≠ 0

/-- The mean of a test over the disk of a jump. -/
def jumpMean (v : LengthPath) (p : ℝ≥0 × Bool) (G : S05.D → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ d, G d ∂K 2 |sideValue (jump v p.1) p.2|

def sd (i : Bool) : S07.Side := if i then .right else .left
theorem toBool_sd (i : Bool) : toBool (sd i) = i := by cases i <;> rfl

theorem sideJump_eq (v : CornerPath) (i : Bool) {t : ℝ≥0} (ht : 0 < t) : sideJump v (sd i) t = sideValue (jump v.2 t) i := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨l, hl⟩ := v.2.2.tendsto_nhdsLT t
  have e : pre v.2 t = l := by unfold pre; exact leftLim_eq_of_tendsto hl
  have h1 : Tendsto (S07.sidePath v (sd i)) (𝓝[<] t) (𝓝 (sideValue l i)) := by
    have e2 : S07.sidePath v (sd i) = fun s => sideValue (v.2.val s) i := by cases i <;> rfl
    rw [e2]; exact ((continuous_side i).tendsto l).comp hl
  unfold sideJump S07.sideLeft jump
  rw [leftLim_eq_of_tendsto h1, e]
  cases i <;> rfl

section Weight
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch}

theorem measurable_mean {n : ℕ} {p : LengthPath → Fin n → ℝ≥0 × Bool} (hp : Measurable p) (i : Fin n) {G : S05.D → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun v => jumpMean v (p v i) G := by
  have h1 : Measurable fun s : ℝ => ∫⁻ d, G d ∂K 2 s := (Measure.measurable_lintegral hG).comp (P101.measurable_K (Or.inr rfl))
  have h2 : Measurable fun v : LengthPath => sideValue (jump v (p v i).1) (p v i).2 :=
    P104.measurable_sideJump measurable_id ((measurable_pi_apply i).comp hp)
  exact h1.comp h2.abs

theorem aem_payload (hX : AEMeasurable X μ) {p : LengthPath → ℝ≥0 × Bool} (hp : Measurable p) {G : S05.D → ℝ≥0∞} (hG : Measurable G) :
    AEMeasurable (fun ω => jumpPayload (X ω).exploration (p (X ω).exploration.lengths) G) μ :=
  ((P104.measurable_payload (hp.comp P114.measurable_lengths) hG).comp P231.measurable_explore).comp_aemeasurable hX

theorem aem_len (hX : AEMeasurable X μ) : AEMeasurable (fun ω => (X ω).exploration.lengths) μ :=
  (P114.measurable_lengths.comp P231.measurable_explore).comp_aemeasurable hX

/-- **The jump disks under a weight of the path.** -/
theorem full_weight (hX : AEMeasurable X μ) (hF : FullMarkedLaw μ X) (hreg : ∀ᵐ ω ∂μ, CornerRegular (branchPath (X ω)))
    {n : ℕ} {p : LengthPath → Fin n → ℝ≥0 × Bool} (hp : Measurable p) {w : LengthPath → ℝ≥0∞} (hw : Measurable w)
    (hj : ∀ v, w v ≠ 0 → Function.Injective (p v) ∧ ∃ T, v.val T ∈ positiveSplits ∧ ∀ i, Jmp v T (p v i))
    {G : Fin n → S05.D → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) (hi : ∀ i, RootInvariant 2 (G i)) (h1 : ∀ i d, G i d ≤ 1) :
    ∫⁻ ω, w (X ω).exploration.lengths * ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G i) ∂μ =
      ∫⁻ ω, w (X ω).exploration.lengths * ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G i) ∂μ := by
  classical
  have hbp : AEMeasurable (fun ω => branchPath (X ω)) μ := S07.measurable_branchPath.comp_aemeasurable hX
  -- the good set of paths
  set B : Set CornerPath := {v | w v.2 ≠ 0 ∧ ∀ i, ((p v.2 i).1 : ℝ≥0∞) < v.1} with hB
  have hpi : ∀ i, Measurable fun v : CornerPath => p v.2 i := fun i => (measurable_pi_apply i).comp (hp.comp measurable_snd)
  have hBm : MeasurableSet B := by
    refine ((hw.comp measurable_snd) (measurableSet_singleton 0).compl).inter ?_
    exact measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1 (measurableSet_lt (hpi i).fst.coe_nnreal_ennreal measurable_fst))
  have hae : ∀ᵐ ω ∂μ, w (X ω).exploration.lengths ≠ 0 → branchPath (X ω) ∈ B := by
    filter_upwards [hreg] with ω h h0
    obtain ⟨-, T, hT, hJ⟩ := hj _ h0
    refine ⟨h0, fun i => ?_⟩
    by_contra hc
    have h2 := h.2.2.2.2.2.1 T ((not_lt.1 hc).trans (ENNReal.coe_le_coe.2 (hJ i).2.1))
    change (X ω).exploration.lengths.val T = 0 at h2
    rw [h2] at hT; exact lt_irrefl _ hT.1
  -- picks which are always injective
  let q : CornerPath → Fin n → ℝ≥0 × S07.Side := fun v => if v ∈ B then fun i => ((p v.2 i).1, sd (p v.2 i).2) else fun i => (((i : ℕ) : ℝ≥0), .left)
  have hsd : Measurable sd := measurable_from_top
  have hq : Measurable q := by
    refine Measurable.ite hBm (Measurable.of_eval fun i => (hpi i).fst.prodMk (hsd.comp (hpi i).snd)) measurable_const
  have hqi : ∀ v, Function.Injective (q v) := fun v => by
    by_cases h : v ∈ B
    · simp only [q, h, ite_true]
      intro i j e
      have e' : ((p v.2 i).1, sd (p v.2 i).2) = ((p v.2 j).1, sd (p v.2 j).2) := e
      have e1 : (p v.2 i).1 = (p v.2 j).1 := (Prod.mk.inj e').1
      refine (hj _ h.1).1 (Prod.ext e1 ?_)
      have := congrArg S07.toBool (Prod.mk.inj e').2
      simpa only [toBool_sd] using this
    · simp only [q, h, ite_false]
      intro i j e
      exact Fin.ext (Nat.cast_injective (congrArg Prod.fst e))
  have hqB : ∀ v ∈ B, ∀ i, IsJump v (q v i) := fun v hv i => by
    obtain ⟨-, T, -, hJ⟩ := hj _ hv.1
    simp only [q, hv, ite_true]
    refine ⟨(hJ i).1, hv.2 i, ?_⟩
    rw [sideJump_eq v _ (hJ i).1]; exact (hJ i).2.2
  -- the two weights
  let F₁ : Ω → ℝ≥0∞ := fun ω => ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G i)
  let F₂ : Ω → ℝ≥0∞ := fun ω => ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G i)
  have m₁ : AEMeasurable F₁ μ := Finset.aemeasurable_fun_prod _ fun i _ => aem_payload hX ((measurable_pi_apply i).comp hp) (hG i)
  have m₂ : AEMeasurable F₂ μ := Finset.aemeasurable_fun_prod _ fun i _ => (measurable_mean hp i (hG i)).comp_aemeasurable (aem_len hX)
  have e₁ : ∀ ω, branchPath (X ω) ∈ B → ∏ i, branchJumpPayload (X ω) (q (branchPath (X ω)) i) (G i) = F₁ ω := fun ω h => by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [q, h, ite_true]
    unfold branchJumpPayload; rw [toBool_sd]; rfl
  have e₂ : ∀ ω, branchPath (X ω) ∈ B → ∏ i, branchJumpKernel (X ω) (q (branchPath (X ω)) i) (G i) = F₂ ω := fun ω h => by
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨-, T, -, hJ⟩ := hj _ h.1
    simp only [q, h, ite_true]
    unfold branchJumpKernel; rw [sideJump_eq _ _ (hJ i).1]; rfl
  have key : (((μ.withDensity F₁).map fun ω => branchPath (X ω)).restrict B) = (((μ.withDensity F₂).map fun ω => branchPath (X ω)).restrict B) := by
    refine Measure.ext fun A hA => ?_
    have hAB := hA.inter hBm
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Measure.map_apply_of_aemeasurable (hbp.mono_ac (withDensity_absolutelyContinuous _ _)) hAB,
      Measure.map_apply_of_aemeasurable (hbp.mono_ac (withDensity_absolutelyContinuous _ _)) hAB]
    have hN : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' (A ∩ B)) μ := hbp.nullMeasurable hAB
    rw [withDensity_apply₀ _ hN, withDensity_apply₀ _ hN]
    have h := hF n q hq hqi G hG hi h1 (A ∩ B) hAB fun v hv => hqB v hv.2
    have c₁ := lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 (ae_of_all μ fun ω hω => e₁ ω hω.2))
    have c₂ := lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 (ae_of_all μ fun ω hω => e₂ ω hω.2))
    rw [← c₁, ← c₂]; exact h
  have hwm : Measurable fun v : CornerPath => w v.2 := hw.comp measurable_snd
  have fin : ∀ {F : Ω → ℝ≥0∞}, AEMeasurable F μ → ∫⁻ ω, w (X ω).exploration.lengths * F ω ∂μ =
      ∫⁻ v in B, w v.2 ∂(μ.withDensity F).map fun ω => branchPath (X ω) := fun {F} hFm => by
    rw [← lintegral_indicator hBm, P104.lint_weight hFm hbp (hwm.indicator hBm)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω h
    by_cases h0 : w (X ω).exploration.lengths = 0
    · rw [h0, zero_mul]
      have : B.indicator (fun v : CornerPath => w v.2) (branchPath (X ω)) = 0 := by
        by_cases h2 : branchPath (X ω) ∈ B
        · rw [indicator_of_mem h2]; exact h0
        · exact indicator_of_notMem h2 _
      rw [this, mul_zero]
    · rw [indicator_of_mem (h h0), mul_comm]; rfl
  exact (fin m₁).trans ((congrArg (fun ν => ∫⁻ v, w v.2 ∂ν) key).trans (fin m₂).symm)

/-- **Tests which depend on a countable function of the path.** -/
theorem full_count (hX : AEMeasurable X μ) (hF : FullMarkedLaw μ X) (hreg : ∀ᵐ ω ∂μ, CornerRegular (branchPath (X ω)))
    {n : ℕ} {p : LengthPath → Fin n → ℝ≥0 × Bool} (hp : Measurable p) {w : LengthPath → ℝ≥0∞} (hw : Measurable w)
    (hj : ∀ v, w v ≠ 0 → Function.Injective (p v) ∧ ∃ T, v.val T ∈ positiveSplits ∧ ∀ i, Jmp v T (p v i))
    {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {κ : LengthPath → ι} (hκ : Measurable κ)
    {G : ι → Fin n → S05.D → ℝ≥0∞} (hG : ∀ k i, Measurable (G k i)) (hi : ∀ k i, RootInvariant 2 (G k i)) (h1 : ∀ k i d, G k i d ≤ 1) :
    ∫⁻ ω, w (X ω).exploration.lengths * ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G (κ (X ω).exploration.lengths) i) ∂μ =
      ∫⁻ ω, w (X ω).exploration.lengths * ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G (κ (X ω).exploration.lengths) i) ∂μ := by
  classical
  let wk : ι → LengthPath → ℝ≥0∞ := fun k v => if κ v = k then w v else 0
  have hwk : ∀ k, Measurable (wk k) := fun k => Measurable.ite (hκ (measurableSet_singleton k)) hw measurable_const
  have hjk : ∀ k v, wk k v ≠ 0 → w v ≠ 0 := fun k v h h0 => h (by simp only [wk, h0, ite_self])
  have dec : ∀ (A : ι → Ω → ℝ≥0∞) ω, w (X ω).exploration.lengths * A (κ (X ω).exploration.lengths) ω =
      ∑' k, wk k (X ω).exploration.lengths * A k ω := fun A ω => by
    rw [tsum_eq_single (κ (X ω).exploration.lengths) fun k hk => by simp only [wk, Ne.symm hk, ite_false, zero_mul]]
    simp only [wk, ite_true]
  have h2 := dec fun k ω => ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G k i)
  have h3 := dec fun k ω => ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G k i)
  have m : ∀ k, AEMeasurable (fun ω => wk k (X ω).exploration.lengths) μ := fun k => (hwk k).comp_aemeasurable (aem_len hX)
  have t2 : ∫⁻ ω, ∑' k, wk k (X ω).exploration.lengths * ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G k i) ∂μ =
      ∑' k, ∫⁻ ω, wk k (X ω).exploration.lengths * ∏ i, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i) (G k i) ∂μ :=
    lintegral_tsum fun k => (m k).mul (Finset.aemeasurable_fun_prod _ fun i _ => aem_payload hX ((measurable_pi_apply i).comp hp) (hG k i))
  have t3 : ∫⁻ ω, ∑' k, wk k (X ω).exploration.lengths * ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G k i) ∂μ =
      ∑' k, ∫⁻ ω, wk k (X ω).exploration.lengths * ∏ i, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i) (G k i) ∂μ :=
    lintegral_tsum fun k => (m k).mul (Finset.aemeasurable_fun_prod _ fun i _ => (measurable_mean hp i (hG k i)).comp_aemeasurable (aem_len hX))
  rw [lintegral_congr h2, lintegral_congr h3, t2, t3]
  exact tsum_congr fun k => full_weight hX hF hreg hp (hwk k) (fun v h => hj v (hjk k v h)) (hG k) (hi k) (h1 k)

/-- A countable choice between measurable functions. -/
theorem aem_count {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {κ : Ω → ι} (hκ : AEMeasurable κ μ)
    {g : ι → Ω → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) : AEMeasurable (fun ω => g (κ ω) ω) μ := by
  classical
  have e : (fun ω => g (κ ω) ω) = fun ω => ∑' k, (if κ ω = k then 1 else 0) * g k ω := by
    funext ω
    rw [tsum_eq_single (κ ω) fun k hk => by rw [ite_eq_right (Ne.symm hk), zero_mul]]
    simp
  rw [e]
  have hk : ∀ k : ι, Measurable fun j : ι => if j = k then (1 : ℝ≥0∞) else 0 := fun k =>
    Measurable.ite (measurableSet_singleton k) measurable_const measurable_const
  exact AEMeasurable.tsum fun k => ((hk k).comp_aemeasurable hκ).mul (hg k)

theorem payload_tendsto {e : S05.E} {q : ℝ≥0 × Bool} {GN : ℕ → S05.D → ℝ≥0∞} {G : S05.D → ℝ≥0∞}
    (h : ∀ m c, e.offspring m = some c → Tendsto (fun N => GN N c.disk) atTop (𝓝 (G c.disk))) :
    Tendsto (fun N => jumpPayload e q (GN N)) atTop (𝓝 (jumpPayload e q G)) := by
  unfold jumpPayload
  cases hc : S05.cutAt e q.1 q.2 with
  | none => exact tendsto_const_nhds
  | some c =>
    obtain ⟨m, hm⟩ : ∃ m, e.offspring m = some c := by
      unfold S05.cutAt at hc
      split_ifs at hc with k
      exact ⟨_, hc⟩
    exact h m c hm

theorem payload_const_mul (e : S05.E) (q : ℝ≥0 × Bool) (c : ℝ≥0∞) (G : S05.D → ℝ≥0∞) : jumpPayload e q (fun S => c * G S) = c * jumpPayload e q G := by
  unfold jumpPayload; cases S05.cutAt e q.1 q.2 <;> simp

theorem mean_const_mul (v : LengthPath) (q : ℝ≥0 × Bool) {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : S05.D → ℝ≥0∞) : jumpMean v q (fun S => c * G S) = c * jumpMean v q G :=
  lintegral_const_mul' _ _ hc

open LQGMetric (CoordJ)
open scoped BoundedContinuousFunction

/-- **The last disk with a label which depends on the path.** -/
theorem full_last [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (hF : FullMarkedLaw μ X) (hreg : ∀ᵐ ω ∂μ, CornerRegular (branchPath (X ω)))
    (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (hgood : ∀ᵐ ω ∂μ, ∀ m c, (X ω).exploration.offspring m = some c → Continuous fun ρ => rootTest Φ ρ c.disk)
    {n : ℕ} {p : LengthPath → Fin (n + 1) → ℝ≥0 × Bool} (hp : Measurable p) {w : LengthPath → ℝ≥0∞} (hw : Measurable w) (hw1 : ∀ v, w v ≤ 1)
    (hj : ∀ v, w v ≠ 0 → Function.Injective (p v) ∧ ∃ T, v.val T ∈ positiveSplits ∧ ∀ i, Jmp v T (p v i))
    {G : Fin n → S05.D → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) (hi : ∀ i, RootInvariant 2 (G i)) (h1 : ∀ i d, G i d ≤ 1)
    {ρ : LengthPath → ℝ} (hρ : Measurable ρ) :
    ∫⁻ ω, w (X ω).exploration.lengths * ((∏ i : Fin n, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i.castSucc) (G i)) *
        jumpPayload (X ω).exploration (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρ (X ω).exploration.lengths))) ∂μ =
      ∫⁻ ω, w (X ω).exploration.lengths * ((∏ i : Fin n, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i.castSucc) (G i)) *
        jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρ (X ω).exploration.lengths))) ∂μ := by
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ≥0, (nndist Φ 0 ≤ C) ∧ 0 < C := ⟨max (nndist Φ 0) 1, le_max_left _ _, lt_max_of_lt_right one_pos⟩
  have hCi : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC0.ne'
  have hle : ∀ r S, rootTest Φ r S ≤ C := fun r S => (rootTest_le Φ r S).trans (ENNReal.coe_le_coe.2 hC)
  -- the labels on a grid
  let ρN : ℕ → LengthPath → ℝ := fun N v => (⌊(2 : ℝ) ^ N * ρ v⌋ : ℝ) / 2 ^ N
  have hρN : ∀ v, Tendsto (fun N => ρN N v) atTop (𝓝 (ρ v)) := fun v => by
    have h2 : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h2)
    have hp2 : (0 : ℝ) < 2 ^ N := by positivity
    have e : ρN N v - ρ v = -(Int.fract ((2 : ℝ) ^ N * ρ v)) / 2 ^ N := by
      simp only [ρN]; rw [← Int.self_sub_floor]; field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Int.fract_nonneg _), abs_of_pos hp2, one_div, inv_pow, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le
  have step : ∀ N, ∫⁻ ω, w (X ω).exploration.lengths * ((∏ i : Fin n, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i.castSucc) (G i)) *
        jumpPayload (X ω).exploration (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρN N (X ω).exploration.lengths))) ∂μ =
      ∫⁻ ω, w (X ω).exploration.lengths * ((∏ i : Fin n, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i.castSucc) (G i)) *
        jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρN N (X ω).exploration.lengths))) ∂μ := by
    intro N
    let κ : LengthPath → ℤ := fun v => ⌊(2 : ℝ) ^ N * ρ v⌋
    have hκ : Measurable κ := Int.measurable_floor.comp (measurable_const.mul hρ)
    let H : ℤ → Fin (n + 1) → S05.D → ℝ≥0∞ := fun k => Fin.snoc (α := fun _ => S05.D → ℝ≥0∞) G fun S => (C : ℝ≥0∞)⁻¹ * rootTest Φ ((k : ℝ) / 2 ^ N) S
    have hl : ∀ k, H k (Fin.last n) = fun S => (C : ℝ≥0∞)⁻¹ * rootTest Φ ((k : ℝ) / 2 ^ N) S := fun k => Fin.snoc_last _ _
    have hc : ∀ k (i : Fin n), H k i.castSucc = G i := fun k i => Fin.snoc_castSucc _ _ _
    have := full_count hX hF hreg hp hw hj hκ (G := H) (fun k => Fin.lastCases (by rw [hl]; exact (measurable_rootTest Φ _).const_mul _) fun i => by rw [hc]; exact hG i)
      (fun k => Fin.lastCases (by
        rw [hl]; intro d d' f a1 a2 a3 a4 a5 a6 a7
        exact congrArg _ (rootTest_inv Φ d d' f a1 a2 a3 a4 a5 a6 a7)) fun i => by rw [hc]; exact hi i)
      (fun k => Fin.lastCases (fun d => by
        rw [hl]
        calc (C : ℝ≥0∞)⁻¹ * rootTest Φ _ d ≤ (C : ℝ≥0∞)⁻¹ * C := by gcongr; exact hle _ _
          _ = 1 := ENNReal.inv_mul_cancel hCi ENNReal.coe_ne_top) fun i => by rw [hc]; exact h1 i)
    simp only [Fin.prod_univ_castSucc, hl, hc, payload_const_mul, mean_const_mul _ _ (ENNReal.inv_ne_top.2 hCi)] at this
    have mv : ∀ a b c d : ℝ≥0∞, a * (b * (c * d)) = c * (a * (b * d)) := fun a b c d => by ring
    simp only [mv, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hCi)] at this
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 hCi)).1 this
  have hXl := aem_len hX
  have hpm : ∀ i, Measurable fun v => p v i := fun i => (measurable_pi_apply i).comp hp
  have hfl : ∀ N : ℕ, Measurable fun v : LengthPath => ⌊(2 : ℝ) ^ N * ρ v⌋ := fun N => Int.measurable_floor.comp (measurable_const.mul hρ)
  have mP : AEMeasurable (fun ω => ∏ i : Fin n, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i.castSucc) (G i)) μ :=
    Finset.aemeasurable_fun_prod _ fun i _ => aem_payload hX (hpm _) (hG i)
  have mM : AEMeasurable (fun ω => ∏ i : Fin n, jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths i.castSucc) (G i)) μ :=
    Finset.aemeasurable_fun_prod _ fun i _ => (measurable_mean hp i.castSucc (hG i)).comp_aemeasurable hXl
  have hwm := hw.comp_aemeasurable hXl
  have bP : ∀ ω, ∏ i : Fin n, jumpPayload (X ω).exploration (p (X ω).exploration.lengths i.castSucc) (G i) ≤ 1 := fun ω =>
    Finset.prod_le_one fun i _ => P104.payload_le _ _ (h1 i)
  have bK : ∀ (v : LengthPath) q (G : S05.D → ℝ≥0∞) (c : ℝ≥0), (∀ S, G S ≤ c) → sideValue (jump v q.1) q.2 ≠ 0 → jumpMean v q G ≤ c := fun v q G c hc h0 => by
    have hK := P101.K_le (γ := 2) (Or.inr rfl) |sideValue (jump v q.1) q.2|
    calc jumpMean v q G ≤ ∫⁻ _, c ∂K 2 |sideValue (jump v q.1) q.2| := lintegral_mono hc
      _ = c * K 2 |sideValue (jump v q.1) q.2| univ := by rw [lintegral_const]
      _ ≤ c * 1 := by gcongr
      _ = c := mul_one _
  have lim : ∀ (A : Ω → ℝ≥0∞) (B : ℕ → Ω → ℝ≥0∞) (B₀ : Ω → ℝ≥0∞), AEMeasurable A μ → (∀ N, AEMeasurable (B N) μ) →
      (∀ ω, w (X ω).exploration.lengths ≠ 0 → A ω ≤ 1) → (∀ N ω, w (X ω).exploration.lengths ≠ 0 → B N ω ≤ C) →
      (∀ᵐ ω ∂μ, w (X ω).exploration.lengths ≠ 0 → Tendsto (fun N => B N ω) atTop (𝓝 (B₀ ω))) →
      Tendsto (fun N => ∫⁻ ω, w (X ω).exploration.lengths * (A ω * B N ω) ∂μ) atTop (𝓝 (∫⁻ ω, w (X ω).exploration.lengths * (A ω * B₀ ω) ∂μ)) := by
    intro A B B₀ hA hB hA1 hB1 hl
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞)) (fun N => hwm.mul (hA.mul (hB N))) (fun N => .of_forall fun ω => ?_)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) ?_
    · by_cases h0 : w (X ω).exploration.lengths = 0
      · show w _ * _ ≤ _; rw [h0, zero_mul]; exact zero_le
      · calc w (X ω).exploration.lengths * (A ω * B N ω) ≤ 1 * (1 * C) := mul_le_mul' (hw1 _) (mul_le_mul' (hA1 ω h0) (hB1 N ω h0))
          _ = C := by rw [one_mul, one_mul]
    · filter_upwards [hl] with ω hω
      by_cases h0 : w (X ω).exploration.lengths = 0
      · simp only [h0, zero_mul]; exact tendsto_const_nhds
      · have hA2 : A ω ≠ ⊤ := ((hA1 ω h0).trans_lt ENNReal.one_lt_top).ne
        exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hω h0) (Or.inr hA2)) (Or.inr ((hw1 _).trans_lt ENNReal.one_lt_top).ne)
  have L1 := lim _ (fun N ω => jumpPayload (X ω).exploration (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρN N (X ω).exploration.lengths)))
    (fun ω => jumpPayload (X ω).exploration (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρ (X ω).exploration.lengths))) mP
    (fun N => aem_count ((hfl N).comp_aemeasurable hXl) (g := fun (k : ℤ) ω => jumpPayload (X ω).exploration (p (X ω).exploration.lengths (Fin.last n))
      (rootTest Φ ((k : ℝ) / 2 ^ N))) fun k => aem_payload hX (hpm _) (measurable_rootTest Φ _))
    (fun ω _ => bP ω) (fun N ω _ => by
      unfold jumpPayload; cases S05.cutAt _ _ _ with
      | none => exact zero_le
      | some c => exact hle _ _)
    (hgood.mono fun ω h _ => payload_tendsto fun m c hc => ((h m c hc).tendsto _).comp (hρN _))
  have L2 := lim _ (fun N ω => jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρN N (X ω).exploration.lengths)))
    (fun ω => jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n)) (rootTest Φ (ρ (X ω).exploration.lengths))) mM
    (fun N => aem_count ((hfl N).comp_aemeasurable hXl) (g := fun (k : ℤ) ω => jumpMean (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n))
      (rootTest Φ ((k : ℝ) / 2 ^ N))) fun k => (measurable_mean hp (Fin.last n) (measurable_rootTest Φ _)).comp_aemeasurable hXl)
    (fun ω h0 => by
      obtain ⟨-, T, -, hJ⟩ := hj _ h0
      exact Finset.prod_le_one fun i _ => bK _ _ _ 1 (h1 i) (hJ _).2.2)
    (fun N ω h0 => by obtain ⟨-, T, -, hJ⟩ := hj _ h0; exact bK _ _ _ C (hle _) (hJ _).2.2)
    (.of_forall fun ω h0 => by
      obtain ⟨-, T, -, hJ⟩ := hj _ h0
      have hs := abs_pos.2 (hJ (Fin.last n)).2.2
      have hK := P101.K_le (γ := 2) (Or.inr rfl) |sideValue (jump (X ω).exploration.lengths (p (X ω).exploration.lengths (Fin.last n)).1) (p (X ω).exploration.lengths (Fin.last n)).2|
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞)) (fun N => (measurable_rootTest Φ _).aemeasurable)
        (fun N => .of_forall fun S => hle _ _) (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hK.trans_lt ENNReal.one_lt_top).ne) ?_
      filter_upwards [K_good hs] with S H
      obtain ⟨r1, r2, r3⟩ := rootG_of H.1 H.2.1 H.2.2
      exact ((rootTest_cont Φ r1 r2 r3).tendsto _).comp (hρN _))
  simp only [step] at L1
  exact tendsto_nhds_unique L1 L2

end Weight
end CriticalFK.P470
