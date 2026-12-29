import CriticalFK.P131Transfer
import CriticalFK.P131Chart
import CriticalFK.S06StatementsProxyLocal
import CriticalFK.P101Chart
import MoT.S03S2D

/-! P131: the pullback of the auxiliary metric (U4.6) for a random chart of the strip, in the form used for one disk field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06

variable {γ : ℝ}

theorem length_congr (D : ℂ → ℂ → ℝ≥0∞) {p q : ℝ → ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, p t = q t) :
    length D p 0 1 = length D q 0 1 := by
  unfold length
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 => iSup_congr fun h1 => ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  rw [h _ ⟨h0 ▸ ht (Nat.zero_le i), h1 ▸ ht hi'.le⟩, h _ ⟨h0 ▸ ht (Nat.zero_le _), h1 ▸ ht hi'⟩]

theorem weightedLength_congr (D : ℂ → ℂ → ℝ≥0∞) {w w' : ℂ → ℝ≥0∞} {V : Set ℂ} (p : InteriorPath V) (h : ∀ z ∈ V, w z = w' z) :
    weightedLength D w p.1 = weightedLength D w' p.1 :=
  le_antisymm (wl_mono (fun z hz => (h z hz).le) p) (wl_mono (fun z hz => (h z hz).ge) p)

theorem conf_cayley : Conf S04.cayley hWin dWin where
  diff z hz := by
    have h : z + Complex.I ≠ 0 := add_I_ne (le_of_lt (show 0 < z.im from hz))
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) z :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) h
    exact h1.differentiableWithinAt
  inj z hz w hw e := by
    have h1 := P101.uncayley_cayley (le_of_lt (show 0 < z.im from hz))
    rw [e, P101.uncayley_cayley (le_of_lt (show 0 < w.im from hw))] at h1
    exact h1.symm
  maps z hz := by
    rw [points_dWin, Metric.mem_ball, dist_zero_right]; exact cayley_lt hz

theorem conf_compactify : Conf compactify quantumStrip dWin := conf_cayley.comp S06P9.conf_exp

theorem log_compactify {z : ℂ} (hz : z ∈ points quantumStrip) : Complex.log (uncayley (compactify z)) = z := by
  rw [compactify, P101.uncayley_cayley (exp_im_pos hz).le]
  have h := mem_strip.1 hz
  exact Complex.log_exp (by linarith [Real.pi_pos]) h.2.le

/-- **The pullback for a random chart.** -/
theorem pull (h6 : U4_6_pullback_repaired) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h g : Ω → StripField} (mh : Measurable h) (mg : Measurable g) (Lh : LocGFF quantumStrip (P.map h))
    (Lg : LocGFF quantumStrip (P.map g)) {Ψ : Ω → ℂ → ℂ} (hΨ : ∀ᵐ ω ∂P, ConfOnto (Ψ ω) quantumStrip quantumStrip)
    (mΨ : ∀ z, Measurable fun ω => Ψ ω z) (hg : ∀ᵐ ω ∂P, g ω = chg γ quantumStrip (Ψ ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ A : ℂ → ℂ, (∀ z ∈ points quantumStrip, A (compactify z) = compactify (Ψ ω z)) →
      Conf (A ∘ compactify) quantumStrip dWin ∧
      ∀ p : InteriorPath (points quantumStrip), length (unitProxy γ (h ω)) ((A ∘ compactify) ∘ p.1) 0 1 =
        weightedLength (localProxy quantumStrip (g ω)) (fun z => ENNReal.ofReal (‖deriv (A ∘ compactify) z‖ ^ chargeWeight γ)) p.1 := by
  let L : ℂ → ℂ := fun z => Complex.log (uncayley z)
  have cL : Conf L dWin quantumStrip := P101.conf_strip
  have mL : Measurable (chg γ dWin L : StripField → S04.DiskField) := measurable_chg γ cL
  have qs : Measure.QuasiMeasurePreserving Prod.snd ((Measure.dirac ()).prod P) P := Measure.quasiMeasurePreserving_snd
  have ep : ((Measure.dirac ()).prod P).map Prod.snd = P := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have key := h6 (Measure.dirac ()) P dWin quantumStrip γ (fun ω => chg γ dWin L (h ω)) (fun _ _ => compactify)
    (fun _ q => Ψ q.2) (fun _ q => g q.2) (mL.comp mh)
    (by
      have : P.map (fun ω => chg γ dWin L (h ω)) = (P.map h).map (chg γ dWin L) := (Measure.map_map mL mh).symm
      rw [this]; exact S03S2.locGFF_chg γ cL Lh)
    (fun _ _ => conf_compactify) (fun _ => qs.ae hΨ)
    (fun _ => ⟨mg.comp measurable_snd, by
      have : ((Measure.dirac ()).prod P).map (fun q => g q.2) = (((Measure.dirac ()).prod P).map Prod.snd).map g :=
        (Measure.map_map mg measurable_snd).symm
      rw [this, ep]; exact Lg⟩)
    (fun _ => qs.ae (by
      filter_upwards [hΨ, hg] with ω h1 h2
      show g ω = chg γ quantumStrip (compactify ∘ Ψ ω) (chg γ dWin L (h ω))
      rw [chg_comp γ cL (conf_compactify.comp h1.conf), h2]
      exact S03S2.chg_congr' γ (fun z hz => (log_compactify (h1.conf.maps hz)).symm) _))
    (fun _ z => measurable_const) (fun _ z => (mΨ z).comp measurable_snd)
  rw [Measure.dirac_prod] at key
  filter_upwards [ae_of_ae_map measurable_prodMk_left.aemeasurable key, hΨ] with ω k1 k2 A hA
  have e : EqOn (compactify ∘ Ψ ω) (A ∘ compactify) (points quantumStrip) := fun z hz => (hA z hz).symm
  have c1 := conf_compactify.comp k2.conf
  refine ⟨⟨c1.diff.congr fun z hz => (e hz).symm, c1.inj.congr e, c1.maps.congr e⟩, fun p => ?_⟩
  have k3 := k1 0 p
  rw [show length (unitProxy γ (h ω)) ((A ∘ compactify) ∘ p.1) 0 1 = length (unitProxy γ (h ω)) ((compactify ∘ Ψ ω) ∘ p.1) 0 1 from
    length_congr _ fun t ht => (e (p.2 t ht)).symm]
  refine k3.trans (weightedLength_congr _ p fun z hz => ?_)
  rw [e.deriv quantumStrip.isOpen hz]

/-- The chart of two marks is onto. -/
theorem confOnto_mark (a b : ℝ) : ConfOnto (S33P1.markChart a b) hWin hWin := by
  have c := S33P1.conf_mark a b
  refine ⟨c.diff, c.maps, c.inj, fun w hw => ?_⟩
  have hw' : 0 < w.im := hw
  have h0 : (b : ℂ) - w ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this; exact hw'.ne' this
  refine ⟨((b : ℂ) - w)⁻¹ - (((b - a)⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · show 0 < (((b : ℂ) - w)⁻¹ - (((b - a)⁻¹ : ℝ) : ℂ)).im
    have : (((b : ℂ) - w)⁻¹ - (((b - a)⁻¹ : ℝ) : ℂ)).im = w.im / Complex.normSq ((b : ℂ) - w) := by
      simp [Complex.inv_im]
    rw [this]; exact div_pos hw' (Complex.normSq_pos.2 h0)
  · show (b : ℂ) - (((b : ℂ) - w)⁻¹ - (((b - a)⁻¹ : ℝ) : ℂ) + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹ = w
    rw [sub_add_cancel, inv_inv, sub_sub_cancel]

/-- The same chart on the strip. -/
def stripPsi (a b l : ℝ) (z : ℂ) : ℂ := Complex.log (psi a b l (Complex.exp z))

theorem half_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl _ hz

theorem confOnto_psi (a b : ℝ) {l : ℝ} (hl : 0 < l) : ConfOnto (psi a b l) hWin hWin := by
  have im : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z => by simp
  have h2 := confOnto_mark a b
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h1 : BijOn (fun z : ℂ => (l : ℂ) * z) (points hWin) (points hWin) := by
    refine ⟨fun z hz => ?_, fun z _ w _ e => mul_left_cancel₀ hl0 e, fun w hw => ⟨((l⁻¹ : ℝ) : ℂ) * w, ?_, ?_⟩⟩
    · show 0 < ((l : ℂ) * z).im
      rw [im]; exact mul_pos hl hz
    · show 0 < (((l⁻¹ : ℝ) : ℂ) * w).im
      rw [im]; exact mul_pos (inv_pos.2 hl) hw
    · show (l : ℂ) * (((l⁻¹ : ℝ) : ℂ) * w) = w
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hl.ne', Complex.ofReal_one, one_mul]
  exact ⟨h2.1.comp (differentiable_id.const_mul (l : ℂ)).differentiableOn h1.mapsTo, h2.2.comp h1⟩

theorem confOnto_stripPsi (a b : ℝ) {l : ℝ} (hl : 0 < l) : ConfOnto (stripPsi a b l) quantumStrip quantumStrip := by
  have h := confOnto_psi a b hl
  have c := S06P9.conf_log.comp (h.conf.comp S06P9.conf_exp)
  refine ⟨c.diff, c.maps, c.inj, fun w hw => ?_⟩
  obtain ⟨z, hz, e⟩ := h.2.surjOn (S06P9.conf_exp.maps hw)
  have hz0 : z ≠ 0 := half_ne hz
  refine ⟨Complex.log z, S06P9.conf_log.maps hz, ?_⟩
  show Complex.log (psi a b l (Complex.exp (Complex.log z))) = w
  rw [Complex.exp_log hz0, e]
  have h := mem_strip.1 hw
  exact Complex.log_exp (by linarith [Real.pi_pos]) h.2.le

/-- The automorphism of the disk is the closed extension of this chart. -/
theorem aut_strip (a b : ℝ) {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ points quantumStrip) :
    autMap (aut a b hl) (compactify z) = compactify (stripPsi a b l z) := by
  have hp := exp_im_pos hz
  have hq : 0 < (psi a b l (Complex.exp z)).im := (confOnto_psi a b hl).2.mapsTo hp
  have hu : (l : ℂ) * Complex.exp z + (((b - a)⁻¹ : ℝ) : ℂ) ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at this
    exact (mul_pos hl hp).ne' this
  rw [compactify, aut_cayley a b hl hp.le (by exact_mod_cast hu), compactify, stripPsi, Complex.exp_log (half_ne hq)]

end CriticalFK.P131
