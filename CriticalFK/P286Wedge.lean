import CriticalFK.P286Dens
import CriticalFK.P286Level
import CriticalFK.P286Uniq

/-! P286, 20: the readings of the pair of sectors under the law of the disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow chainWeight disksLaw chainLaw rate beadWeight Q3_chain)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve}

theorem wedge_eq (h : NearBelow γ) : wedge γ (chainWeight γ) = (chainLaw γ (chainWeight γ)).map (plainBeads γ) := by
  obtain ⟨hγ, h0, h1, -⟩ := near h
  unfold wedge
  rw [show rawWedge γ (chainWeight γ) = thinRaw γ (chainWeight γ) from ite_eq_right (not_le.2 h1),
    P284.thin_eq hγ (by rw [one_eq]; exact (drift_bead h).2)]

theorem wedge_fine (h : NearBelow γ) (s : Side) : ∀ᵐ C ∂wedge γ (chainWeight γ), FineC (fl (cu γ) γ s) C := by
  obtain ⟨hγ, h0, h1, -⟩ := near h
  unfold wedge
  rw [show rawWedge γ (chainWeight γ) = thinRaw γ (chainWeight γ) from ite_eq_right (not_le.2 h1)]
  refine (ae_map_iff (measurable_plainBeads γ).aemeasurable (meas_fineC (meas_fl _ γ s))).2 ?_
  exact (ae_fine hγ h0 h1 (cu_pos h).1 (cu_pos h).2 s).mono fun r hr => fineC_mk.2 hr

theorem wedge_level (Q : Q3_chain) (h : NearBelow γ) (s : Side) {h₀ : Chain (Bead γ) → ℝ≥0∞} (m0 : Measurable h₀) {q T d : ℝ}
    (hq : q ≤ T) (hd : 0 < d) :
    ∫⁻ C, h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) C) * rd (fl (cu γ) γ s) (ad γ s d) T C ∂wedge γ (chainWeight γ) =
      avg d (MM γ s h₀ q) T := by
  have mf := meas_fl (cu γ) γ s
  have m1 : Measurable fun C : Chain (Bead γ) => h₀ (Chain.keep (fl (cu γ) γ s) (ENNReal.ofReal q) C) * rd (fl (cu γ) γ s) (ad γ s d) T C :=
    (m0.comp (meas_keep mf _)).mul ((meas_rd mf (meas_ad γ s d)).comp (measurable_const.prodMk measurable_id))
  have hf := wedge_fine h s
  rw [wedge_eq h] at hf ⊢
  rw [lintegral_map m1 (measurable_plainBeads γ), ← level Q h s m0 hq hd]
  refine lintegral_congr_ae ((ae_of_ae_map (measurable_plainBeads γ).aemeasurable hf).mono fun r hr => ?_)
  beta_reduce
  congr 1
  exact (rd_mk (fineC_mk.1 hr) _ _).trans (strad_plain r s _ _)

/-- The approximate reading at the level `T`. -/
def An (γ : ℝ) (n : ℕ) : ℝ → DD γ → ℝ≥0∞ := AA (cu γ) γ (ad γ .right (dn n)) (ad γ .left (dn n))

theorem meas_An (γ : ℝ) (n : ℕ) : Measurable (Function.uncurry (An γ n)) := meas_AA _ γ (meas_ad γ _ _) (meas_ad γ _ _)

theorem law_level (Q : Q3_chain) (h : NearBelow γ) (hGm : MeasurableSet G) (hG : ∀ c ∈ G, S12G.ChordGeom (γ ^ 2) (wsT γ) c)
    (hL : (disksLaw γ).map (SS γ G) = (wedge γ (chainWeight γ)).prod (wedge γ (chainWeight γ)))
    {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) {s T : ℝ} (hs : s ≤ T) (n : ℕ) :
    ∫⁻ r, h₁ (kk (cu γ) γ s (SS γ G r)).1 * h₂ (kk (cu γ) γ s (SS γ G r)).2 * An γ n T (SS γ G r) ∂disksLaw γ =
      avg (dn n) (MM γ .right h₁ s) T * avg (dn n) (MM γ .left h₂ s) T := by
  let a₁ : Chain (Bead γ) → ℝ≥0∞ := fun C => h₁ (Chain.keep (fl (cu γ) γ .right) (ENNReal.ofReal s) C) * rd (fl (cu γ) γ .right) (ad γ .right (dn n)) T C
  let a₂ : Chain (Bead γ) → ℝ≥0∞ := fun C => h₂ (Chain.keep (fl (cu γ) γ .left) (ENNReal.ofReal s) C) * rd (fl (cu γ) γ .left) (ad γ .left (dn n)) T C
  have k1 : Measurable a₁ := (m1.comp (meas_keep (meas_fl _ γ _) _)).mul ((meas_rd (meas_fl _ γ _) (meas_ad γ _ _)).comp (measurable_const.prodMk measurable_id))
  have k2 : Measurable a₂ := (m2.comp (meas_keep (meas_fl _ γ _) _)).mul ((meas_rd (meas_fl _ γ _) (meas_ad γ _ _)).comp (measurable_const.prodMk measurable_id))
  have e : ∀ r, h₁ (kk (cu γ) γ s (SS γ G r)).1 * h₂ (kk (cu γ) γ s (SS γ G r)).2 * An γ n T (SS γ G r) =
      (fun x : DD γ => a₁ x.1 * a₂ x.2) (SS γ G r) := fun r => by
    show _ * _ * (_ * _) = _ * _ * (_ * _); exact mul_mul_mul_comm _ _ _ _
  simp only [e]
  rw [← lintegral_map (f := fun x : DD γ => a₁ x.1 * a₂ x.2) ((k1.comp measurable_fst).mul (k2.comp measurable_snd)) (meas_SS hGm hG), hL,
    lintegral_prod_mul k1.aemeasurable k2.aemeasurable]
  exact congrArg₂ (· * ·) (wedge_level Q h .right m1 hs (dn_pos n)) (wedge_level Q h .left m2 hs (dn_pos n))

/-- The levels first, the chain last. -/
theorem zet_swap {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω} [SFinite P] {X : Ω → D} (mX : Measurable X)
    {A : ℝ → D → ℝ≥0∞} (mA : Measurable (Function.uncurry A)) {H : D → ℝ≥0∞} (mH : Measurable H) (s : ℝ) :
    ∫⁻ ω, H (X ω) * zet A s (X ω) ∂P = ∫⁻ T in Ioi s, ex T * ∫⁻ ω, H (X ω) * A T (X ω) ∂P := by
  have mj : Measurable fun q : Ω × ℝ => ex q.2 * (H (X q.1) * A q.2 (X q.1)) :=
    (meas_ex.comp measurable_snd).mul (((mH.comp mX).comp measurable_fst).mul (mA.comp (measurable_snd.prodMk (mX.comp measurable_fst))))
  have e1 : ∀ ω, H (X ω) * zet A s (X ω) = ∫⁻ T in Ioi s, ex T * (H (X ω) * A T (X ω)) := fun ω => by
    have m : Measurable fun T => ex T * A T (X ω) := meas_ex.mul (mA.comp (measurable_id.prodMk measurable_const))
    unfold zet
    rw [← lintegral_const_mul _ m]
    exact lintegral_congr fun T => mul_left_comm _ _ _
  refine (lintegral_congr e1).trans ?_
  rw [lintegral_lintegral_swap mj.aemeasurable]
  refine lintegral_congr fun T => ?_
  have m : Measurable fun ω => H (X ω) * A T (X ω) := (mH.comp mX).mul (mA.comp (measurable_const.prodMk mX))
  exact lintegral_const_mul _ m

/-- The test function of the two parts. -/
def tw (γ s : ℝ) (h₁ h₂ : Chain (Bead γ) → ℝ≥0∞) (x : DD γ) : ℝ≥0∞ := h₁ (kk (cu γ) γ s x).1 * h₂ (kk (cu γ) γ s x).2

theorem meas_tw (s : ℝ) {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) : Measurable (tw γ s h₁ h₂) :=
  (m1.comp (measurable_fst.comp (meas_kk _ γ s))).mul (m2.comp (measurable_snd.comp (meas_kk _ γ s)))

theorem law_zet (Q : Q3_chain) (h : NearBelow γ) (hGm : MeasurableSet G) (hG : ∀ c ∈ G, S12G.ChordGeom (γ ^ 2) (wsT γ) c)
    (hL : (disksLaw γ).map (SS γ G) = (wedge γ (chainWeight γ)).prod (wedge γ (chainWeight γ))) [IsProbabilityMeasure (disksLaw γ)]
    {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) (s : ℝ) (n : ℕ) :
    ∫⁻ r, tw γ s h₁ h₂ (SS γ G r) * zet (An γ n) s (SS γ G r) ∂disksLaw γ =
      ∫⁻ T in Ioi s, ex T * (avg (dn n) (MM γ .right h₁ s) T * avg (dn n) (MM γ .left h₂ s) T) := by
  rw [zet_swap (meas_SS hGm hG) (meas_An γ n) (meas_tw s m1 m2) s]
  exact setLIntegral_congr_fun measurableSet_Ioi fun T hT => congrArg _ (law_level Q h hGm hG hL m1 m2 (le_of_lt hT) n)

end CriticalFK.P286
