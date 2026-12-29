import CriticalFK.P286Unit
import CriticalFK.P286Avg
import CriticalFK.S41StatementsFirst

/-! P286, 16: the approximate reading of one chain at a level `T` is the mean of `chainBy` over `(T - d, T)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw chainLen setChainLen len lenM rate chainBy chainUpTo Q3_chain)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ}

theorem one_eq : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring

theorem chain_one : chainLaw γ (chainWeight γ) = poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (beadWeight γ))) := by
  unfold chainLaw; congr 2; rw [one_eq]

theorem s41_up {X : Type} (u : ℝ) (r : RawChain X) : S41.upTo u r = Sk04.upTo u r := by
  rw [upTo_eq]; funext n; unfold S41.upTo pick'; split_ifs <;> rfl

theorem below' (h : NearBelow γ) : S41.Near γ := ⟨h.1, h.2.le⟩

/-- `b = 2/γ²`. -/
def bb (γ : ℝ) : ℝ := rate γ (beadWeight γ)
theorem bb_mem (h : NearBelow γ) : 0 < bb γ ∧ bb γ < 1 := P284.rate_mem (below' h)

/-! ## The weight of a reading -/

def ad (γ : ℝ) (s : Side) (d : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if 0 < y ∧ y < ENNReal.ofReal d then (ENNReal.ofReal d)⁻¹ * (beadLaw γ (beadWeight γ) {g | y < fb γ s g})⁻¹ else 0

theorem meas_ad (γ : ℝ) (s : Side) (d : ℝ) : Measurable (ad γ s d) := by
  have h1 : Antitone fun y : ℝ≥0∞ => beadLaw γ (beadWeight γ) {g | y < fb γ s g} := fun y z hyz => measure_mono fun g hg => hyz.trans_lt hg
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const))
    (h1.measurable.inv.const_mul _) measurable_const

/-- The window. -/
def win (T d : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ := if t < ENNReal.ofReal T ∧ ENNReal.ofReal T - t < ENNReal.ofReal d then (ENNReal.ofReal d)⁻¹ else 0

theorem meas_win (T d : ℝ) : Measurable (win T d) :=
  Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter (measurableSet_lt (measurable_const.sub measurable_id) measurable_const))
    measurable_const measurable_const

theorem ovr_eq (h : NearBelow γ) (s : Side) (T d : ℝ) (t : ℝ≥0∞) :
    ovr (beadLaw γ (beadWeight γ)) (fb γ s) (ad γ s d) (ENNReal.ofReal T) t = win T d t := by
  unfold ovr win ad
  by_cases h1 : t < ENNReal.ofReal T
  · have h2 : 0 < ENNReal.ofReal T - t := tsub_pos_of_lt h1
    by_cases h3 : ENNReal.ofReal T - t < ENNReal.ofReal d
    · obtain ⟨a, b⟩ := tail_fb h s h2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self)
      rw [ite_eq_left h1, ite_eq_left ⟨h2, h3⟩, ite_eq_left ⟨h1, h3⟩, mul_assoc, ENNReal.inv_mul_cancel a.ne' b, mul_one]
    · rw [ite_eq_left h1, ite_eq_right fun h => h3 h.2, ite_eq_right fun h => h3 h.2, zero_mul]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]

theorem win_real {T d x : ℝ} (hx : 0 < x) : win T d (ENNReal.ofReal x) = if x ∈ Ioo (T - d) T then (ENNReal.ofReal d)⁻¹ else 0 := by
  unfold win
  refine if_congr ?_ rfl rfl
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le, ← ENNReal.ofReal_sub _ hx.le]
  constructor
  · rintro ⟨a, b⟩
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 b
    exact ⟨by linarith, a⟩
  · rintro ⟨a, b⟩
    exact ⟨b, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).2 (by linarith)⟩

/-! ## The mean at the length `t` -/

/-- The mean of a function of the part below `q`, for the chain of length `t`. -/
def MM (γ : ℝ) (s : Side) (h₀ : Chain (Bead γ) → ℝ≥0∞) (q t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ∫⁻ r, h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) (plainBeads γ r)) ∂chainBy γ (chainWeight γ) s t else 0

theorem bead_sigma (h : NearBelow γ) : SigmaFinite (beadLaw γ (beadWeight γ)) := P281.sigma_bead (drift_bead h).2

theorem ae_chain_fb (h : NearBelow γ) : ∀ᵐ r ∂chainLaw γ (chainWeight γ), ∀ s n p, r n = some p → fb γ s p.2 = len γ s p.2 := by
  have := bead_sigma h
  rw [chain_one]
  filter_upwards [S04J0.ae_mark (beadLaw γ (beadWeight γ)) (ae_fb h (drift_bead h).2)] with r hr s n p hp
  exact (hr n p.1 p.2 hp).2 s

theorem fb_scaled {r : RawChain HField} (hr : ∀ s n p, r n = some p → fb γ s p.2 = len γ s p.2) (s' : Side) (t : ℝ) :
    ∀ s n p, setChainLen γ s' t (S41.upTo 1 r) n = some p → fb γ s p.2 = len γ s p.2 := fun s n p hp => by
  obtain ⟨q, hq, rfl⟩ := P284.allShift_some.1 hp
  have h1 := P284.upTo_some.1 hq
  show fb γ s (IGBlueprint.shift q.2 _) = len γ s (IGBlueprint.shift q.2 _)
  rw [fb_shift, P281.len_shift, hr s n q h1.1]

theorem meas_scaled (γ : ℝ) (s : Side) : Measurable fun q : ℝ × RawChain HField => setChainLen γ s q.1 (S41.upTo 1 q.2) := by
  have m1 : Measurable fun q : ℝ × RawChain HField => S41.upTo 1 q.2 := (P284.measurable_upTo' 1).comp measurable_snd
  exact P284.measurable_allShift.comp (((Real.measurable_log.comp (measurable_fst.div ((P284.measurable_chainLen γ s).comp m1).ennreal_toReal)).const_mul
    (2 / γ)).prodMk m1)

/-- Almost every chain of `chainBy` has its lengths read from its beads. -/
theorem ae_by (h : NearBelow γ) (s : Side) (t : ℝ) : ∀ᵐ r ∂chainBy γ (chainWeight γ) s t, ∀ s n p, r n = some p → fb γ s p.2 = len γ s p.2 := by
  have := P284.std_field
  unfold chainBy
  refine Measure.ae_smul_measure ?_ _
  refine P284.ae_push' ((meas_scaled γ s).comp (measurable_const.prodMk measurable_id)) ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_chain_fb h).mono fun r hr => fb_scaled hr s t)

/-- The moment `E τ^{-b}`. -/
def E₀ (γ : ℝ) (s : Side) : ℝ≥0∞ := ∫⁻ r, P281.upLen γ s r ^ (-bb γ) ∂chainLaw γ (chainWeight γ)

theorem lint_by (s : Side) (t : ℝ) {F : RawChain HField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ r, F r ∂chainBy γ (chainWeight γ) s t =
    ENNReal.ofReal (bb γ * t ^ (bb γ - 1)) * ∫⁻ r, P281.upLen γ s r ^ (-bb γ) * F (setChainLen γ s t (S41.upTo 1 r)) ∂chainLaw γ (chainWeight γ) := by
  have := P281.lintegral_chainBy γ (chainWeight γ) s t hF
  rw [one_eq] at this; exact this

theorem E_mem (Q : Q3_chain) (h : NearBelow γ) (s : Side) : 0 < E₀ γ s ∧ E₀ γ s ≠ ⊤ := by
  obtain ⟨-, -, h3, -⟩ := Q γ (below' h)
  obtain ⟨h4, h5, -⟩ := h3 s 1 one_pos
  have e := lint_by (γ := γ) s 1 (F := fun _ => 1) measurable_const
  simp only [Real.one_rpow, mul_one, lintegral_one] at e
  have hb : 0 < ENNReal.ofReal (bb γ) := ENNReal.ofReal_pos.2 (bb_mem h).1
  have hu : chainBy γ (chainWeight γ) s 1 univ ≠ 0 := fun h0 => h5 (Measure.measure_univ_eq_zero.1 h0)
  rw [e] at hu
  have hf : chainBy γ (chainWeight γ) s 1 univ ≠ ⊤ := measure_ne_top _ _
  rw [e] at hf
  refine ⟨pos_iff_ne_zero.2 fun h0 => hu ?_, fun h0 => hf ?_⟩
  · show _ * E₀ γ s = 0
    rw [h0, mul_zero]
  · show _ * E₀ γ s = ⊤
    rw [h0, ENNReal.mul_top hb.ne']

/-- The mass at length 1. -/
def kap (γ : ℝ) (s : Side) : ℝ := bb γ * (E₀ γ s).toReal

theorem kap_pos (Q : Q3_chain) (h : NearBelow γ) (s : Side) : 0 < kap γ s :=
  mul_pos (bb_mem h).1 (ENNReal.toReal_pos (E_mem Q h s).1.ne' (E_mem Q h s).2)

theorem mass_eq (Q : Q3_chain) (h : NearBelow γ) (s : Side) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (bb γ * t ^ (bb γ - 1)) * E₀ γ s = ENNReal.ofReal (kap γ s * t ^ (bb γ - 1)) := by
  have h1 := (bb_mem h).1
  have e : E₀ γ s = ENNReal.ofReal (E₀ γ s).toReal := (ENNReal.ofReal_toReal (E_mem Q h s).2).symm
  have hp : 0 ≤ bb γ * t ^ (bb γ - 1) := by positivity
  calc _ = ENNReal.ofReal (bb γ * t ^ (bb γ - 1)) * ENNReal.ofReal (E₀ γ s).toReal := by rw [← e]
    _ = _ := by rw [← ENNReal.ofReal_mul hp]; congr 1; unfold kap; ring

theorem MM_one (Q : Q3_chain) (h : NearBelow γ) (s : Side) (q : ℝ) {t : ℝ} (ht : 0 < t) :
    MM γ s (fun _ => 1) q t = ENNReal.ofReal (kap γ s * t ^ (bb γ - 1)) := by
  unfold MM
  rw [ite_eq_left ht, lint_by s t measurable_const, ← mass_eq Q h s ht]
  simp only [mul_one]; rfl

theorem MM_bd (Q : Q3_chain) (h : NearBelow γ) (s : Side) {h₀ : Chain (Bead γ) → ℝ≥0∞} (m0 : Measurable h₀) (h1 : ∀ C, h₀ C ≤ 1) (q : ℝ) :
    Bd (bb γ) (kap γ s) (MM γ s h₀ q) where
  neg t ht := ite_eq_right (not_lt.2 ht)
  le t ht := by
    rw [← MM_one Q h s q ht]
    unfold MM
    rw [ite_eq_left ht, ite_eq_left ht]
    exact lintegral_mono fun r => h1 _
  meas := by
    have m1 : Measurable fun r : RawChain HField => h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) (plainBeads γ r)) :=
      m0.comp ((meas_keep (meas_fl _ γ s) _).comp (measurable_plainBeads γ))
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    simp only [lint_by s _ m1]
    refine (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul _)).mul (Measurable.lintegral_prod_right'
      (f := fun q' : ℝ × RawChain HField => P281.upLen γ s q'.2 ^ (-bb γ) *
        h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) (plainBeads γ (setChainLen γ s q'.1 (S41.upTo 1 q'.2))))) ?_)
    exact (((P281.measurable_upLen γ s).comp measurable_snd).pow_const _).mul (m1.comp (meas_scaled γ s))

/-! ## The identity -/

theorem level (Q : Q3_chain) (h : NearBelow γ) (s : Side) {h₀ : Chain (Bead γ) → ℝ≥0∞} (m0 : Measurable h₀) {q T d : ℝ} (hq : q ≤ T) (hd : 0 < d) :
    ∫⁻ r, h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) (plainBeads γ r)) * rawStrad (fb γ s) (ad γ s d) (ENNReal.ofReal T) r
      ∂chainLaw γ (chainWeight γ) = avg d (MM γ s h₀ q) T := by
  have := bead_sigma h
  have := P284.std_field
  obtain ⟨-, -, h3, h4, -⟩ := Q γ (below' h)
  have mk := (meas_keep (meas_fl (cu γ) γ s) (ENNReal.ofReal q))
  let F : Chain (Bead γ) → ℝ≥0∞ := fun C => h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) C) * win T d (S13V.sumOf (fl (cu γ) γ s) C)
  have mF : Measurable F := (m0.comp mk).mul ((meas_win T d).comp (S13V.meas_sumOf (meas_fl _ γ s)))
  have o := one_chain (beadLaw γ (beadWeight γ)) (meas_fb γ s) (meas_ad γ s d) (h := fun r => h₀ (plainBeads γ r)) (m0.comp (measurable_plainBeads γ))
    (fun r r' hr => congrArg h₀ (Quotient.sound (S13R1.same_map _ hr))) (ENNReal.ofReal_le_ofReal hq)
  simp only [ovr_eq h] at o
  rw [← chain_one] at o
  simp only [keep_plain]
  refine o.trans ?_
  have e1 : ∀ (u : ℝ) (r : RawChain HField), h₀ (plainBeads γ (rawKeep (fb γ s) (ENNReal.ofReal q) (Sk04.upTo u r))) *
      win T d (rawTot (fb γ s) (Sk04.upTo u r)) = F (plainBeads γ (S41.upTo u r)) := fun u r => by
    show _ = h₀ _ * win T d _
    rw [keep_plain, tot_plain, s41_up]
  simp only [e1]
  have m2 : Measurable fun p : ℝ × RawChain HField => S41.upTo p.1 p.2 := P284.measurable_upTo
  have mFp : Measurable fun r => F (plainBeads γ r) := mF.comp (measurable_plainBeads γ)
  have e2 : ∫⁻ u in Ioi 0, ∫⁻ r, F (plainBeads γ (S41.upTo u r)) ∂chainLaw γ (chainWeight γ) = ∫⁻ r, F (plainBeads γ r) ∂chainUpTo γ (chainWeight γ) := by
    unfold chainUpTo
    rw [lintegral_map mFp m2]
    exact (lintegral_prod (fun p : ℝ × RawChain HField => F (plainBeads γ (S41.upTo p.1 p.2))) (mFp.comp m2).aemeasurable).symm
  rw [e2, h4 s F mF]
  unfold avg
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hd).ne'), ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  · refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 ht)]
      have e3 : ∫⁻ r, F (plainBeads γ r) ∂chainBy γ (chainWeight γ) s t = win T d (ENNReal.ofReal t) * MM γ s h₀ q t := by
        have m3 : Measurable fun r : RawChain HField => h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) (plainBeads γ r)) :=
          (m0.comp mk).comp (measurable_plainBeads γ)
        unfold MM
        rw [ite_eq_left ht, ← lintegral_const_mul _ m3]
        refine lintegral_congr_ae ?_
        filter_upwards [(h3 s t ht).2.2, ae_by h s t] with r h5 h6
        show h₀ _ * win T d _ = _
        rw [tot_plain, tot_len (h6 s), h5.2, mul_comm]
      rw [e3, win_real ht]
      by_cases h7 : t ∈ Ioo (T - d) T
      · rw [ite_eq_left h7, indicator_of_mem h7]
      · rw [ite_eq_right h7, indicator_of_notMem h7, zero_mul]
    · rw [indicator_of_notMem (by simpa using ht)]
      by_cases h7 : t ∈ Ioo (T - d) T
      · rw [indicator_of_mem h7, MM, ite_eq_right ht, mul_zero]
      · rw [indicator_of_notMem h7]

end CriticalFK.P286
