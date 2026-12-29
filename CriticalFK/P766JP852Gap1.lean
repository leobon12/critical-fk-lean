import CriticalFK.P766JPlan

/-! Copy of `P852Gap1` for the path `jumpReadout` (P766).
P852: the law of the remaining disk at one passage (`P470.Gap1`): it is the disk of a jump of the view with the target moved. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P852
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

/-- Integrals over the samples of one split, on the common space of a rooted disk and a field. -/
theorem lint_inp {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {f : MarkedD × Fld dWin → ℝ≥0∞} (hf : AEMeasurable f (sL z)) :
    ∫⁻ w, f w ∂sL z = ∫⁻ ω, f (inp (ratio z) ω) ∂Pw (total z) := by
  rw [← inp_law hz] at hf ⊢
  exact lintegral_map' hf (measurable_inp _).aemeasurable

/-- The disks of the cuts have labels which move continuously. -/
theorem smp_good {z : ℝ × ℝ} {w : MarkedD × Fld dWin} (S : Smp z w) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    ∀ m c, (ex w).offspring m = some c → Continuous fun ρ => rootTest Φ ρ c.disk := by
  intro m c hc
  change (rawCut 2 w.1 (gE w) m).map (pinchChild 2 w.1 (gE w)) = _ at hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
  have R := S.raw
  have h1 : x.disk.1 = S04.diskState 2 x.disk.1.1 := by obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  obtain ⟨r1, r2, r3⟩ := rootG_of (S := (x.disk.1, incomingPrime w.1 (gE w) x)) h1 (R.cuts m x hx) (prime_acc R.marks R.fin.fair hx).1
  exact rootTest_cont Φ r1 r2 r3

section Paths
variable (a : Bool) (r : ℝ) (z : Split)

/-- The passage in the path of the other view, and the path of the first view up to it. -/
def eO (v : LengthPath) : ℝ≥0 := (hit (!a) (frO a r z) v).toNNReal
def mO (v : LengthPath) : LengthPath := mir a (r * sideValue z a) (eO a r z v) v

theorem measurable_eO : Measurable (eO a r z) := (measurable_hit _ _).ennreal_toNNReal
theorem measurable_mO : Measurable (mO a r z) := measurable_mir a _ measurable_id (measurable_eO a r z)

variable {n : ℕ} (τ : Tst n)

/-- The picks in the other view: those of the first view, and the jump at the passage. -/
def pO (v : LengthPath) : Fin (n + 1) → ℝ≥0 × Bool := Fin.snoc (α := fun _ => ℝ≥0 × Bool) (τ.p (mO a r z v)) (eO a r z v, !a)

theorem pO_cast (v : LengthPath) (i : Fin n) : pO a r z τ v i.castSucc = τ.p (mO a r z v) i := Fin.snoc_castSucc (α := fun _ => ℝ≥0 × Bool) _ _ i
theorem pO_last (v : LengthPath) : pO a r z τ v (Fin.last n) = (eO a r z v, !a) := Fin.snoc_last (α := fun _ => ℝ≥0 × Bool) _ _

theorem measurable_pO : Measurable (pO a r z τ) := by
  refine Measurable.of_eval fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [pO_last]; exact (measurable_eO a r z).prodMk measurable_const
  | cast i => simp only [pO_cast]; exact (measurable_pi_apply i).comp (τ.mp.comp (measurable_mO a r z))

/-- The paths on which the picks are different jumps. -/
def BO : Set LengthPath := {v | v.val (eO a r z v) ∈ positiveSplits ∧ Function.Injective (pO a r z τ v) ∧ ∀ i, Jmp v (eO a r z v) (pO a r z τ v i)}

theorem measurable_BO : MeasurableSet (BO a r z τ) := by
  have he := measurable_eO a r z
  have hp : ∀ i, Measurable fun v => pO a r z τ v i := fun i => (measurable_pi_apply i).comp (measurable_pO a r z τ)
  have hv := P104.measurable_eval measurable_id he
  have h1 : MeasurableSet {v : LengthPath | v.val (eO a r z v) ∈ positiveSplits} :=
    (measurableSet_lt measurable_const hv.fst).inter (measurableSet_lt measurable_const hv.snd)
  have h2 : MeasurableSet {v : LengthPath | Function.Injective (pO a r z τ v)} := by
    have e : {v : LengthPath | Function.Injective (pO a r z τ v)} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {v | pO a r z τ v i = pO a r z τ v j}ᶜ := by
      ext v
      simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
      exact ⟨fun h i j hij e => hij (h e), fun h i j e => by by_contra hij; exact h i j hij e⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hp i) (hp j)).compl
  have h3 : MeasurableSet {v : LengthPath | ∀ i, Jmp v (eO a r z v) (pO a r z τ v i)} := by
    have e : {v : LengthPath | ∀ i, Jmp v (eO a r z v) (pO a r z τ v i)} = ⋂ i, {v | 0 < (pO a r z τ v i).1} ∩ ({v | (pO a r z τ v i).1 ≤ eO a r z v} ∩
        {v | sideValue (S05.jump v (pO a r z τ v i).1) (pO a r z τ v i).2 = 0}ᶜ) := by
      ext v; simp only [mem_iInter]; rfl
    rw [e]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (hp i).fst).inter ((measurableSet_le (hp i).fst he).inter
      (measurableSet_eq_fun (P104.measurable_sideJump measurable_id (hp i)) measurable_const).compl)
  exact h1.inter (h2.inter h3)

/-- The weight and the label in the other view. -/
def wO (v : LengthPath) : ℝ≥0∞ := (BO a r z τ).indicator (fun v => τ.θ (mO a r z v)) v
def rO (v : LengthPath) : ℝ := ((mO a r z v).val (eO a r z v)).1 / total ((mO a r z v).val (eO a r z v))

theorem measurable_wO : Measurable (wO a r z τ) := (τ.mθ.comp (measurable_mO a r z)).indicator (measurable_BO a r z τ)
theorem measurable_rO : Measurable (rO a r z) := by
  have h := P104.measurable_eval (measurable_mO a r z) (measurable_eO a r z)
  exact h.fst.div (h.fst.add h.snd)

variable {a r z τ}

/-- At the separation the notions of the other view are those of the first. -/
theorem sep_eO {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) : eO a r z V' = e := by
  unfold eO; rw [hit_eq.2 Q.hit', ENNReal.toNNReal_coe]

theorem sep_agree {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) : Agree e (mO a r z V') V := by
  unfold mO; rw [sep_eO Q]; exact Q.agree

theorem sep_tst {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) (hC : τ.Closed (hit a r)) :
    τ.θ (mO a r z V') = τ.θ V ∧ τ.p (mO a r z V') = τ.p V := hC V _ e (hit_eq.2 Q.hit) (sep_agree Q).symm

theorem sep_rO {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) : rO a r z V' = (V.val e).1 / total (V.val e) := by
  unfold rO; rw [sep_eO Q, sep_agree Q e le_rfl]

theorem sep_before {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) (hB : τ.Before (hit a r)) (h0 : τ.θ V ≠ 0) (i : Fin n) : (τ.p V i).1 < e := by
  have := hB V h0 i
  rw [hit_eq.2 Q.hit] at this
  exact ENNReal.coe_lt_coe.1 this

theorem sep_ok {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) (hO : τ.Ok (hit a r)) (h0 : τ.θ V ≠ 0) :
    Function.Injective (τ.p V) ∧ ∀ i, Jmp V e (τ.p V i) := by
  obtain ⟨s, h1, -, h3, h4⟩ := hO V h0
  obtain rfl : e = s := ENNReal.coe_injective ((hit_eq.2 Q.hit).symm.trans h1)
  exact ⟨h3, h4⟩

theorem sep_wO {V V' : LengthPath} {e : ℝ≥0} (Q : SepAt a r z V V' e) (hC : τ.Closed (hit a r)) (hO : τ.Ok (hit a r)) (hB : τ.Before (hit a r)) :
    wO a r z τ V' = τ.θ V := by
  obtain ⟨t1, t2⟩ := sep_tst Q hC
  by_cases h0 : τ.θ V = 0
  · rw [h0]
    by_cases h : V' ∈ BO a r z τ
    · exact (indicator_of_mem h _).trans (t1.trans h0)
    · exact indicator_of_notMem h _
  · refine (indicator_of_mem ?_ _).trans t1
    obtain ⟨o1, o2⟩ := sep_ok Q hO h0
    have o3 := sep_before Q hB h0
    refine ⟨by rw [sep_eO Q]; exact Q.val', fun i j h => ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          rw [pO_last, pO_cast, t2, sep_eO Q] at h
          have := o3 j; rw [← h] at this; exact absurd this (lt_irrefl _)
      | cast i => induction j using Fin.lastCases with
        | last =>
          rw [pO_last, pO_cast, t2, sep_eO Q] at h
          have := o3 i; rw [h] at this; exact absurd this (lt_irrefl _)
        | cast j =>
          rw [pO_cast, pO_cast, t2] at h
          rw [o1 h]
    · rw [sep_eO Q]
      induction i using Fin.lastCases with
      | last =>
        rw [pO_last, sep_eO Q]
        refine ⟨Q.pos, le_rfl, fun h => ?_⟩
        have h1 := Q.jump
        change sideValue (S05.jump V' e) (!a) = 0 at h
        rw [h, abs_zero] at h1
        exact absurd h1 (add_pos Q.val.1 Q.val.2).ne
      | cast i =>
        rw [pO_cast, t2]
        obtain ⟨k1, k2, k3⟩ := o2 i
        exact ⟨k1, k2, by rw [Q.jump_lt _ k1 (o3 i)]; exact k3⟩

end Paths

/-- **The law at one passage.** -/
theorem Gap1_of : J.Gap1 := by
  intro H z a r h0 h1 T T' n τ hC hO hB Φ
  have hs : total (cutT a r z) = total z := cutT_total a r z
  have := K_prob' (add_pos T.pos.1 T.pos.2 : 0 < total z)
  have hu : Measurable fun v : LengthPath => jInt 2 (ctest 2 Φ) (v.val (hit a r v).toNNReal) :=
    (measurable_jInt Φ).comp (P104.measurable_eval measurable_id (measurable_hit a r).ennreal_toNNReal)
  -- the other view on the common space
  have hl := inp_law T'.pos
  rw [hs] at hl
  have hi : AEMeasurable (inp (ratio (cutT a r z))) (Pw (total z)) := (measurable_inp _).aemeasurable
  have hX : AEMeasurable bR ((Pw (total z)).map (inp (ratio (cutT a r z)))) := by rw [hl]; exact T'.meas
  have hF : FullMarkedLaw (Pw (total z)) fun ω => bR (inp (ratio (cutT a r z)) ω) := full_map hi hX (by rw [hl]; exact T'.full)
  have hS : ∀ᵐ ω ∂Pw (total z), Smp (cutT a r z) (inp (ratio (cutT a r z)) ω) := by
    have := ae_inp T'.pos (H.ae_smp T')
    rwa [hs] at this
  have key := full_last (hX.comp_aemeasurable hi) hF (hS.mono fun ω S => S.pok.reg) Φ (hS.mono fun ω S => smp_good S Φ)
    (measurable_pO a r z τ) (measurable_wO a r z τ) (fun v => indicator_le' (fun _ _ => τ.lθ _) (fun _ _ => zero_le) v)
    (fun v hv => by
      have hv' : v ∈ BO a r z τ := by by_contra hc; exact hv (indicator_of_notMem hc _)
      exact ⟨hv'.2.1, _, hv'.1, hv'.2.2⟩) τ.mG τ.iG τ.lG (measurable_rO a r z)
  rw [τ.swap H T hO hu]
  have e1 := lint_inp T.pos ((τ.aemW T.meas).mul (H.aem_post T (measurable_hit a r).ennreal_toNNReal Φ))
  have e2 := lint_inp T.pos (((τ.mθ.mul (Finset.measurable_fun_prod Finset.univ fun i _ => measurable_mean τ.mp i (τ.mG i))).mul hu).comp_aemeasurable (H.aem_ln T))
  refine e1.trans (Eq.trans (Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))) e2.symm)
  · filter_upwards [ae_double H h0 T T'] with ω ⟨m, m₂, ch, ch₂, t, t₂, Q⟩
    obtain ⟨hi, S⟩ := Q.sep h0 h1 T.pos rfl
    set e := base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t with he
    have p1 := Q.pair.post_pay Φ he
    rw [hi] at p1
    obtain ⟨t1, t2⟩ := sep_tst S hC
    change τ.θ (Ln (inp (ratio z) ω)) * (∏ i, jumpPayload (ex (inp (ratio z) ω)) (τ.p (Ln (inp (ratio z) ω)) i) (τ.G i)) *
        postValue (ex (inp (ratio z) ω)) (hit a r (Ln (inp (ratio z) ω))).toNNReal (ctest 2 Φ) =
      wO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) * ((∏ i : Fin n, jumpPayload (ex (inp (ratio (cutT a r z)) ω))
        (pO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) i.castSucc) (τ.G i)) * jumpPayload (ex (inp (ratio (cutT a r z)) ω))
          (pO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) (Fin.last n)) (rootTest Φ (rO a r z (Ln (inp (ratio (cutT a r z)) ω)))))
    rw [sep_wO S hC hO hB, pO_last, sep_eO S, sep_rO S, hit_eq.2 S.hit, ENNReal.toNNReal_coe, mul_assoc]
    by_cases hz : τ.θ (Ln (inp (ratio z) ω)) = 0
    · rw [hz, zero_mul, zero_mul]
    · refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) p1)
      rw [pO_cast, t2]
      exact Q.pair.pay_lt (sep_before S hB hz i) _ (τ.iG i)
  · filter_upwards [ae_double H h0 T T'] with ω ⟨m, m₂, ch, ch₂, t, t₂, Q⟩
    obtain ⟨hi, S⟩ := Q.sep h0 h1 T.pos rfl
    set e := base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t with he
    obtain ⟨t1, t2⟩ := sep_tst S hC
    change wO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) * ((∏ i : Fin n, jumpMean (Ln (inp (ratio (cutT a r z)) ω))
        (pO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) i.castSucc) (τ.G i)) * jumpMean (Ln (inp (ratio (cutT a r z)) ω))
          (pO a r z τ (Ln (inp (ratio (cutT a r z)) ω)) (Fin.last n)) (rootTest Φ (rO a r z (Ln (inp (ratio (cutT a r z)) ω))))) =
      τ.θ (Ln (inp (ratio z) ω)) * (∏ i, jumpMean (Ln (inp (ratio z) ω)) (τ.p (Ln (inp (ratio z) ω)) i) (τ.G i)) *
        jInt 2 (ctest 2 Φ) ((Ln (inp (ratio z) ω)).val (hit a r (Ln (inp (ratio z) ω))).toNNReal)
    rw [sep_wO S hC hO hB, pO_last, sep_eO S, sep_rO S, hit_eq.2 S.hit, ENNReal.toNNReal_coe, mul_assoc]
    by_cases hz : τ.θ (Ln (inp (ratio z) ω)) = 0
    · rw [hz, zero_mul, zero_mul]
    · refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) ?_)
      · rw [pO_cast, t2]
        unfold jumpMean
        rw [S.jump_lt _ ((sep_ok S hO hz).2 i).1 (sep_before S hB hz i)]
      · unfold jumpMean
        rw [S.jump]
        exact K_test Φ S.val

end CriticalFK.P766.J.P852
