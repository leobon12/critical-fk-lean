import CriticalFK.P284Dil
import CriticalFK.P131Data
import CriticalFK.P91Boundary

/-! P284: the beads which are `Seen`: lengths positive and finite and the total length the same in all dilated charts. A property which is
kept by constants passes from the shape to the bead measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ : ℝ}

/-- A bead which its tests see. -/
def Ok (γ : ℝ) (h : HField) : Prop := P285.Good γ h ∧ Same γ h

theorem Ok.shift {h : HField} (H : Ok γ h) (c : ℝ) : Ok γ (shift h c) := ⟨H.1.shift c, same_shift H.2 c⟩

theorem ok_mass {h : HField} (H : Ok γ h) : ((state γ h).2.2 : Measure ℂ) univ = len γ .left h + len γ .right h := by
  have hr := P285.med_pos H.1
  have e1 : lenM γ (canon γ h) univ = len γ .left h + len γ .right h := (H.2 _ hr).trans (P285.lenM_univ γ h)
  have e2 : (state γ h).2.2 = S04.finiteVersion ((lenM γ (canon γ h)).map P91.bd) := by
    have h1 := P91.lengthState_eq γ (chg γ quantumStrip Complex.exp (canon γ h))
    have h2 : chg γ hWin Complex.log (chg γ quantumStrip Complex.exp (canon γ h)) = canon γ h := S06P9.ofStrip_toStrip γ _
    rw [h2] at h1
    exact h1
  have e3 : ((lenM γ (canon γ h)).map P91.bd) univ = len γ .left h + len γ .right h := by
    rw [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ, e1]
  have hf : IsFiniteMeasure ((lenM γ (canon γ h)).map P91.bd) :=
    ⟨by rw [e3]; exact ENNReal.add_lt_top.2 ⟨(H.1 _).2, (H.1 _).2⟩⟩
  have e4 : S04.finiteVersion ((lenM γ (canon γ h)).map P91.bd) = ⟨(lenM γ (canon γ h)).map P91.bd, hf⟩ := by
    unfold S04.finiteVersion; exact dite_eq_left hf
  rw [e2]
  exact (congrArg (fun m : FiniteMeasure ℂ => (m : Measure ℂ) univ) e4).trans e3

/-- The clauses of `Seen` for one bead. -/
theorem ok_seen {h : HField} (H : Ok γ h) : (∀ s, 0 < len γ s h) ∧ Bead.of γ (canon γ h) = Bead.of γ h ∧
    chg γ hWin Complex.log (state γ h).1 = canon γ h ∧ ((state γ h).2.2 : Measure ℂ) univ = len γ .left h + len γ .right h := by
  refine ⟨fun s => (H.1 s).1, ?_, S06P9.ofStrip_toStrip γ _, ok_mass H⟩
  refine (Quot.sound ⟨medianRadius γ h, P285.med_pos H.1, ?_⟩).symm
  exact Prod.ext rfl (funext fun i => i.elim0)

theorem shift_zero' (h : HField) : shift h 0 = h := P131.shift_zero' h

/-- **From the shape to the bead measure.** -/
theorem ae_beadLaw (W : ℝ) {p : HField → Prop} (hp : ∀ h c, p h → p (shift h c))
    (h0 : ∀ᵐ ω ∂noise, 0 < len γ .left (beadShape γ W ω) ∧ len γ .left (beadShape γ W ω) < ⊤) (hγ : γ ≠ 0)
    (h : ∀ᵐ ω ∂noise, p (beadShape γ W ω)) : ∀ᵐ k ∂beadLaw γ W, p k := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hs : AEMeasurable (beadShape γ W) noise := S04C3.aem_zero latH γ (by norm_num) (wedgeDrift γ W)
  let N : HField → HField := fun k => shift k (-(2 / γ * Real.log (len γ .left k).toReal))
  have mN : Measurable N := S04C3.meas_shift measurable_id
    (((Real.measurable_log.comp (P285.measurable_len γ .left).ennreal_toReal).const_mul (2 / γ)).neg)
  have N_shift : ∀ k c, 0 < len γ .left k → len γ .left k < ⊤ → N (shift k c) = N k := fun k c h1 h2 => by
    show shift (shift k c) _ = shift k _
    rw [S04C3.shift_shift, P285.len_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h1.ne' h2.ne).ne', Real.log_exp]
    congr 1
    field_simp
    ring
  have back : ∀ k, p (N k) → p k := fun k hk => by
    have := hp _ (2 / γ * Real.log (len γ .left k).toReal) hk
    rwa [show N k = shift k (-(2 / γ * Real.log (len γ .left k).toReal)) from rfl, S04C3.shift_shift, neg_add_cancel, shift_zero'] at this
  have mD : Measurable fun ω => N (hs.mk _ ω) := mN.comp hs.measurable_mk
  have h1 : ∀ᵐ ω ∂noise, p (N (hs.mk _ ω)) := by
    filter_upwards [h, hs.ae_eq_mk] with ω a b
    rw [← b]; exact hp _ _ a
  have h2 := P131.ae_push mD h1
  obtain ⟨A, hA, mA, hA0⟩ := MoT.ae_iff_exists_measurableSet_conull h2
  have h3 : ∀ᵐ ω ∂noise, N (hs.mk _ ω) ∈ A := ae_of_ae_map mD.aemeasurable (mem_ae_iff.2 hA0)
  have h4 : ∀ᵐ k ∂beadLaw γ W, N k ∈ A := by
    unfold beadLaw
    rw [ae_map_iff (aemeasurable_beadOf γ W) (mN mA)]
    refine (Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ∀ m : ℝ, N (beadOf γ (wedgeDrift γ W) 2 (ω, m)) ∈ A) ?_).mono
      fun q hq => hq q.2
    filter_upwards [h3, hs.ae_eq_mk, ae_bead_shift γ W, h0] with ω a b c d m
    rw [c m, N_shift _ _ d.1 d.2, b]; exact a
  exact h4.mono fun k hk => back k (hA _ hk)

end CriticalFK.P284
