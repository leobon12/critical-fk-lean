import CriticalFK.P432Sum
import CriticalFK.P434Match
import CriticalFK.P291Masses
import CriticalFK.P430Palm

/-! P432, part 13 (laws of chains): the formula of Palm and the integral over the length for functions of the chain of surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 upTo rate afterBead beforeBead)
open CriticalFK.P291 (mass measurable_mass tot measurable_tot tot_eq near_two weight_two)
open CriticalFK.P434 (q3_chain)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

/-- `G` contains almost all beads of the chains. -/
structure Ok3 (G : Set HField) : Prop extends Ok G where
  three : ∀ᵐ h ∂D3, h ∈ G

theorem gd_one (hG : Ok3 G) : ∀ᵐ r ∂D1, Gd G r := by
  have h1 := (q3_chain 2 near_two).1
  rw [weight_two] at h1
  filter_upwards [h1, P291.upto_in q3_chain hG.inv hG.three] with r k1 k2 using ⟨k2, k1.1.2.1, fun i j hi hj e => k1.1.2.2 i j hi hj e⟩

theorem gd_by (hG : Ok3 G) (s : Side) {T : ℝ} (hT : 0 < T) : ∀ᵐ r ∂chainBy 2 1 s T, Gd G r ∧ chainLen 2 s r = ENNReal.ofReal T := by
  have h1 := ((q3_chain 2 near_two).2.2.1 s T hT).2.2
  rw [weight_two] at h1
  filter_upwards [h1, P291.trunk_one q3_chain hG.inv hG.three s T hT] with r k1 k2 using
    ⟨⟨k2.1, k1.1.2.1, fun i j hi hj e => k1.1.2.2 i j hi hj e⟩, k1.2⟩

/-- The length of a chain of surfaces. -/
def tl (hG : Ok3 G) (s : Side) (x : Cn) : ℝ := (tot hG.inv s x).toReal

theorem measurable_tl (hG : Ok3 G) (s : Side) : Measurable (tl hG s) := (measurable_tot hG.inv s).ennreal_toReal

theorem tl_eq (hG : Ok3 G) (s : Side) {r : RawChain HField} (h : Gd G r) : tl hG s (plainBeads 2 r) = (chainLen 2 s r).toReal := by
  unfold tl; rw [tot_eq hG.inv s h.mem]

/-- `D_1` is the integral over the length. -/
theorem disint (s : Side) {F : Cn → ℝ≥0∞} (hF : Measurable F) : ∫⁻ r, F (plainBeads 2 r) ∂D1 = ∫⁻ T in Ioi 0, mass s F T := by
  have h := (q3_chain 2 near_two).2.2.2.1 s F hF
  rw [weight_two] at h
  exact h

theorem measurable_mass₂ {Y : Type} [MeasurableSpace Y] (s : Side) {H : Y × Cn → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun q : ℝ × Y => mass s (fun x => H (q.2, x)) q.1 := by
  have e : (fun q : ℝ × Y => mass s (fun x => H (q.2, x)) q.1) = fun q => ENNReal.ofReal (rate 2 (2 ^ 2 - 1) * q.1 ^ (rate 2 (2 ^ 2 - 1) - 1)) *
      ∫⁻ r, chainLen 2 s (upTo 1 r) ^ (-rate 2 (2 ^ 2 - 1)) * H (q.2, plainBeads 2 (S41.setChainLen 2 s q.1 (upTo 1 r))) ∂S41.chainLaw 2 1 := by
    funext q
    exact P291.mass_formula s (hH.comp (measurable_const.prodMk measurable_id)) q.1
  rw [e]
  refine Measurable.mul ?_ ?_
  · exact (((measurable_id.pow_const _).const_mul _).ennreal_ofReal).comp measurable_fst
  · refine Measurable.lintegral_prod_right' (f := fun z : (ℝ × Y) × RawChain HField => chainLen 2 s (upTo 1 z.2) ^ (-rate 2 (2 ^ 2 - 1)) *
      H (z.1.2, plainBeads 2 (S41.setChainLen 2 s z.1.1 (upTo 1 z.2)))) ?_
    have k1 : Measurable fun z : (ℝ × Y) × RawChain HField => (z.1.1, z.2) := measurable_fst.fst.prodMk measurable_snd
    have k2 := Measurable.comp (g := fun q : ℝ × RawChain HField => plainBeads 2 (S41.setChainLen 2 s q.1 (upTo 1 q.2)))
      ((measurable_plainBeads 2).comp (P291.measurable_scaled₂ s)) k1
    have k3 : Measurable fun z : (ℝ × Y) × RawChain HField => H (z.1.2, plainBeads 2 (S41.setChainLen 2 s z.1.1 (upTo 1 z.2))) :=
      hH.comp (measurable_fst.snd.prodMk k2)
    have k0 : Measurable fun z : (ℝ × Y) × RawChain HField => z.2 := measurable_snd
    have k4 : Measurable fun z : (ℝ × Y) × RawChain HField => chainLen 2 s (upTo 1 z.2) ^ (-rate 2 (2 ^ 2 - 1)) :=
      Measurable.comp (g := fun r : RawChain HField => chainLen 2 s (upTo 1 r) ^ (-rate 2 (2 ^ 2 - 1))) (P291.measurable_weight s) k0
    exact k4.mul k3

/-- The same for a function which also depends on the length. -/
theorem disint_len (hG : Ok3 G) (s : Side) {H : ℝ × Cn → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ T in Ioi 0, mass s (fun x => H (T, x)) T = ∫⁻ r, H (tl hG s (plainBeads 2 r), plainBeads 2 r) ∂D1 := by
  rw [disint s (F := fun x => H (tl hG s x, x)) (hH.comp ((measurable_tl hG s).prodMk measurable_id))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  refine lintegral_congr_ae ((gd_by hG s hT).mono fun r hr => ?_)
  have h : tl hG s (plainBeads 2 r) = T := by rw [tl_eq hG s hr.1, hr.2, ENNReal.toReal_ofReal (le_of_lt hT)]
  show H (T, plainBeads 2 r) = H (tl hG s (plainBeads 2 r), plainBeads 2 r)
  rw [h]

variable {Y : Type} [MeasurableSpace Y]

/-- **Palm.** -/
theorem palm (hG : Ok3 G) {E : Y × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) (hD : DInv E) (y : Y) :
    ∫⁻ r, pal E (y, plainBeads 2 r) ∂D1 = ∫⁻ r, ∫⁻ h, ∫⁻ r', E (y, plainBeads 2 r, h, plainBeads 2 r') ∂D1 ∂D3 ∂D1 := by
  rw [← P430.Q7_palm_of (fun q => E (y, q)) (hE.comp (measurable_const.prodMk measurable_id))]
  refine lintegral_congr_ae ((gd_one hG).mono fun r hr => ?_)
  exact pal_eq hD y (hr.cod hG.toOk)

theorem Gd.before {r : RawChain HField} (H : Gd G r) (n : ℕ) : Gd G (beforeBead r n) := by
  refine ⟨fun m p hp => H.mem m p ?_, fun s => (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ?_) (H.fin s)), fun i j hi hj e => ?_⟩
  · have h1 := (before_some (r := r) (n := n) (m := m)).1 (by rw [hp]; rfl)
    rwa [before_eq h1.2] at hp
  · unfold beforeBead; split_ifs
    exacts [le_rfl, zero_le]
  · have h1 := before_some.1 hi; have h2 := before_some.1 hj
    refine H.diff i j h1.1 h2.1 ?_
    unfold lab at e ⊢
    rwa [before_eq h1.2, before_eq h2.2] at e

theorem Gd.after {r : RawChain HField} (H : Gd G r) (n : ℕ) : Gd G (afterBead r n) := by
  refine ⟨fun m p hp => H.mem m p ?_, fun s => (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ?_) (H.fin s)), fun i j hi hj e => ?_⟩
  · have h1 := (after_some (r := r) (n := n) (m := m)).1 (by rw [hp]; rfl)
    rwa [after_eq h1.2] at hp
  · unfold afterBead; split_ifs
    exacts [le_rfl, zero_le]
  · have h1 := after_some.1 hi; have h2 := after_some.1 hj
    refine H.diff i j h1.1 h2.1 ?_
    unfold lab at e ⊢
    rwa [after_eq h1.2, after_eq h2.2] at e

/-- Real length of a bead. -/
def rl (s : Side) (h : HField) : ℝ := (len 2 s h).toReal
theorem measurable_rl (s : Side) : Measurable (rl s) := (P291.measurable_len s).ennreal_toReal

theorem Gd.before_tl (hG : Ok3 G) {r : RawChain HField} (H : Gd G r) (s : Side) (n : ℕ) :
    tl hG s (plainBeads 2 (beforeBead r n)) = (pre r s n).toReal := by rw [tl_eq hG s (H.before n), before_len]

theorem Gd.split (hG : Ok3 G) {r : RawChain HField} (H : Gd G r) (s : Side) {n : ℕ} (hn : (r n).isSome) :
    tl hG s (plainBeads 2 r) = tl hG s (plainBeads 2 (beforeBead r n)) + rl s (fieldAt r n) + tl hG s (plainBeads 2 (afterBead r n)) := by
  have h := split_len H.diff s hn
  have h1 : pre r s n < ⊤ := by rw [← before_len]; exact (H.before n).fin s
  have h2 := hG.fin _ (H.at hn) s
  rw [tl_eq hG s H, tl_eq hG s (H.after n), H.before_tl hG, h, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1.ne, h2.ne⟩) ((H.after n).fin s).ne,
    ENNReal.toReal_add h1.ne h2.ne]
  rfl

/-- **Palm with the length of the chain.** -/
theorem palm_len (hG : Ok3 G) (s : Side) {E : (ℝ × Y) × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) (hD : DInv E) (y : Y) :
    ∫⁻ r, pal E ((tl hG s (plainBeads 2 r), y), plainBeads 2 r) ∂D1 = ∫⁻ r, ∫⁻ h, ∫⁻ r',
      E ((tl hG s (plainBeads 2 r) + rl s h + tl hG s (plainBeads 2 r'), y), plainBeads 2 r, h, plainBeads 2 r') ∂D1 ∂D3 ∂D1 := by
  have hm : Measurable fun q : Cn × HField × Cn => E ((tl hG s q.1 + rl s q.2.1 + tl hG s q.2.2, y), q) :=
    hE.comp (((((measurable_tl hG s).comp measurable_fst).add ((measurable_rl s).comp measurable_snd.fst)).add
      ((measurable_tl hG s).comp measurable_snd.snd)).prodMk measurable_const |>.prodMk measurable_id)
  rw [← P430.Q7_palm_of _ hm]
  refine lintegral_congr_ae ((gd_one hG).mono fun r hr => ?_)
  refine (pal_eq hD _ (hr.cod hG.toOk)).trans (tsum_congr fun n => ?_)
  show ((r n).elim 0 fun p => E ((tl hG s (plainBeads 2 r), y), plainBeads 2 (beforeBead r n), p.2, plainBeads 2 (afterBead r n))) = _
  rcases h : r n with _ | p
  · rfl
  · have e := hr.split hG s (n := n) (by rw [h]; rfl)
    rw [show fieldAt r n = p.2 by simp [fieldAt, h]] at e
    simp only [Option.elim]
    rw [e]

/-! ## The law of the length -/

/-- `|D_1(·,T)| = κ T^{-1/2}`. -/
def ka (s : Side) : ℝ≥0∞ := chainBy 2 1 s 1 univ

theorem rate_one : rate 2 (2 ^ 2 - 1) = 1 / 2 := by rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]; exact S41.rate_two_three

theorem mass_one (s : Side) {T : ℝ} (hT : 0 < T) : chainBy 2 1 s T univ = ka s * ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) := by
  have h := fun T => P291.mass_formula s (k := fun _ => 1) measurable_const T
  have h1 : ∀ T, chainBy 2 1 s T univ = P291.mass s (fun _ => 1) T := fun T => by unfold P291.mass; simp
  unfold ka
  rw [h1, h1, h, h, rate_one, Real.one_rpow, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, ENNReal.ofReal_mul (by norm_num), mul_one]
  ring

theorem ka_fin (s : Side) : ka s < ⊤ := by
  have h := ((q3_chain 2 near_two).2.2.1 s 1 one_pos).1
  rw [weight_two] at h
  exact measure_lt_top _ _

theorem ka_pos (s : Side) : 0 < ka s := by
  have h := ((q3_chain 2 near_two).2.2.1 s 1 one_pos).2.1
  rw [weight_two] at h
  exact pos_iff_ne_zero.2 fun e => h (Measure.measure_univ_eq_zero.1 e)

/-- The length of `D_1` has the density `κ T^{-1/2}`. -/
theorem len_law (hG : Ok3 G) (s : Side) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, g (tl hG s (plainBeads 2 r)) ∂D1 = ka s * ∫⁻ T in Ioi 0, ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * g T := by
  rw [← disint_len hG s (H := fun q => g q.1) (hg.comp measurable_fst)]
  have hm : Measurable fun T : ℝ => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * g T := ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  rw [← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  show ∫⁻ _, g T ∂chainBy 2 1 s T = _
  rw [lintegral_const, mass_one s hT]
  ring

end CriticalFK.P432
