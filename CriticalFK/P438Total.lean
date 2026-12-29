import CriticalFK.S41StatementsWeld
import MoT.S13KG
import MoT.S05M4C
import MoT.S33P1Def
import MoT.S15A4H
import MoT.S04J0A
import MoT.S15O3A
import MoT.SRO3B

/-! P438, part H: the total length of one bank of an ordered chain, as a Borel function of the chain of surfaces: the essential
supremum over the dilated charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P438
open CriticalFK.S41

section
variable (L : HField → ℝ≥0∞)

/-- The logarithms of the dilations for which `L` is larger than `q`. -/
def above (q : ℚ) (h : HField) : Set ℝ := {t | ENNReal.ofReal q < L (chg 2 hWin (mulChart (Real.exp t : ℝ)) h)}

/-- Essential supremum of `L` over the dilated charts. -/
def ess (h : HField) : ℝ≥0∞ := ⨆ q : ℚ, if volume (above L q h) = 0 then 0 else ENNReal.ofReal q

variable {L}

theorem measurable_ess (hL : Measurable L) : Measurable (ess L) := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  have h1 : MeasurableSet {h : HField | ENNReal.ofReal q < L h} := measurableSet_lt measurable_const hL
  exact measurable_measure_prodMk_left (S13K.measurable_dil 2 h1) (measurableSet_singleton 0)

theorem ess_dil {s : ℝ} (hs : 0 < s) (h : HField) : ess L (chg 2 hWin (mulChart s) h) = ess L h := by
  unfold ess
  refine iSup_congr fun q => ?_
  have e : above L q (chg 2 hWin (mulChart s) h) = (fun t => t + Real.log s) ⁻¹' above L q h := by
    ext t
    simp only [above, mem_ofPred_eq, mem_preimage]
    rw [S05M4.chg_mul_mul 2 (conf_mul_half hs) (conf_mul_half (Real.exp_pos t)), Real.exp_add, Real.exp_log hs, ← Complex.ofReal_mul, mul_comm s]
  rw [e, measure_preimage_add_right]

theorem ess_eq {h : HField} (H : ∀ a : ℝ, 0 < a → L (chg 2 hWin (mulChart (a : ℂ)) h) = L h) : ess L h = L h := by
  have e : ∀ q : ℚ, (if volume (above L q h) = 0 then 0 else ENNReal.ofReal q) = if ENNReal.ofReal q < L h then ENNReal.ofReal q else 0 := fun q => by
    have : above L q h = if ENNReal.ofReal q < L h then univ else ∅ := by
      ext t
      show ENNReal.ofReal q < L _ ↔ _
      rw [H _ (Real.exp_pos t)]
      split_ifs with h1 <;> simp [h1]
    rw [this]; split_ifs with h1 h2 h2 <;> simp_all
  unfold ess; simp only [e]
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun b hb => ?_)
  · split_ifs with h1
    exacts [h1.le, zero_le]
  · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    refine h1.trans_le (le_iSup_of_le q ?_)
    rw [ite_eq_left (show ENNReal.ofReal q < L h from h2)]; rfl

end

/-! ## On chains of surfaces -/

theorem exists_lift (s : Side) (hL : Measurable (len 2 s)) : ∃ F : Bead 2 → ℝ≥0∞, Measurable F ∧ ∀ h, F (Bead.of 2 h) = ess (len 2 s) h :=
  S33P1.exists_lift (measurable_ess hL) fun h a ha => by rw [S33P1.aff_zero]; exact ess_dil ha h

/-- The total of `F` over the entries of a chain. -/
def total {X : Type} (F : X → ℝ≥0∞) : Chain X → ℝ≥0∞ :=
  Quotient.lift (fun r => ∑' n, Sk15.entry F r n) fun _ _ h => S15A4.sum_same F h

theorem measurable_total {X : Type} [MeasurableSpace X] {F : X → ℝ≥0∞} (hF : Measurable F) : Measurable (total F) := by
  refine measurable_from_quotient.2 ?_
  have h : Measurable fun r : RawChain X => ∑' n, (r n).elim 0 fun p => F p.2 :=
    Measurable.tsum fun n => (S04J0.measurable_elim 0 (hF.comp measurable_snd)).comp (measurable_pi_apply n)
  have e : (fun r : RawChain X => ∑' n, (r n).elim 0 fun p => F p.2) = total F ∘ Quotient.mk'' := by
    funext r
    refine tsum_congr fun n => ?_
    show _ = ((r n).map _).getD 0
    cases r n <;> rfl
  rw [e] at h; exact h

theorem total_plain {F : Bead 2 → ℝ≥0∞} (r : RawChain HField) :
    total F (plainBeads 2 r) = ∑' n, (r n).elim 0 fun q => F (Bead.of 2 q.2) := by
  refine tsum_congr fun n => ?_
  show (((r n).map _).map _).getD 0 = _
  cases r n <;> rfl

/-! ## The identity of a cut passes a property of one side -/

/-- If the total of the bank `s` is finite in the family `K`, it is finite on the left of the cut. -/
theorem left_of_cut {M : Measure HField} {μ : Measure Curve} {K K' : ℝ → Measure (RawChain HField)} (h : CutIdentity M μ K K')
    {F : Bead 2 → ℝ≥0∞} (hF : Measurable F) (hK : ∀ T, 0 < T → ∀ᵐ r ∂K T, total F (plainBeads 2 r) < ⊤) :
    ∀ᵐ p ∂M.prod μ, total F (Cut.side 2 .left p) < ⊤ := by
  obtain ⟨hm, c, -, -, hc⟩ := h
  have mA : MeasurableSet {x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤} :=
    ((measurable_total hF).comp measurable_fst) (measurableSet_singleton ⊤)
  have m1 : Measurable (({x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤}).indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞)) := measurable_one.indicator mA
  have h1 := hc _ m1
  have h2 : weldInt K K' (fun r r' => ({x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤}).indicator 1 (plainBeads 2 r, plainBeads 2 r')) = 0 := by
    unfold weldInt
    refine (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hK T hT] with r hr
    refine (lintegral_congr fun r' => ?_).trans lintegral_zero
    exact indicator_of_notMem (s := {x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤}) (a := (plainBeads 2 r, plainBeads 2 r')) (fun h' => hr.ne h')
      (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞)
  rw [h2, mul_zero] at h1
  filter_upwards [(lintegral_eq_zero_iff' (m1.comp_aemeasurable hm)).1 h1] with p hp
  by_contra hn
  have : Cut.sides 2 p ∈ {x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤} := not_lt_top_iff.1 hn
  have h3 : ({x : Chain (Bead 2) × Chain (Bead 2) | total F x.1 = ⊤}).indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (Cut.sides 2 p) = 0 := hp
  rw [indicator_of_mem this] at h3
  exact one_ne_zero h3

theorem right_of_cut {M : Measure HField} {μ : Measure Curve} {K K' : ℝ → Measure (RawChain HField)} (h : CutIdentity M μ K K')
    {F : Bead 2 → ℝ≥0∞} (hF : Measurable F) (hK : ∀ T, 0 < T → ∀ᵐ r ∂K' T, total F (plainBeads 2 r) < ⊤) :
    ∀ᵐ p ∂M.prod μ, total F (Cut.side 2 .right p) < ⊤ := by
  obtain ⟨hm, c, -, -, hc⟩ := h
  have mA : MeasurableSet {x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤} :=
    ((measurable_total hF).comp measurable_snd) (measurableSet_singleton ⊤)
  have m1 : Measurable (({x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤}).indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞)) := measurable_one.indicator mA
  have h1 := hc _ m1
  have h2 : weldInt K K' (fun r r' => ({x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤}).indicator 1 (plainBeads 2 r, plainBeads 2 r')) = 0 := by
    unfold weldInt
    refine (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_).trans lintegral_zero
    refine (lintegral_congr fun r => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hK T hT] with r' hr
    exact indicator_of_notMem (s := {x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤}) (a := (plainBeads 2 r, plainBeads 2 r')) (fun h' => hr.ne h')
      (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞)
  rw [h2, mul_zero] at h1
  filter_upwards [(lintegral_eq_zero_iff' (m1.comp_aemeasurable hm)).1 h1] with p hp
  by_contra hn
  have : Cut.sides 2 p ∈ {x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤} := not_lt_top_iff.1 hn
  have h3 : ({x : Chain (Bead 2) × Chain (Bead 2) | total F x.2 = ⊤}).indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (Cut.sides 2 p) = 0 := hp
  rw [indicator_of_mem this] at h3
  exact one_ne_zero h3

end CriticalFK.P438
