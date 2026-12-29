import CriticalFK.P291Good
import CriticalFK.S41Defs
import MoT.S13KG
import MoT.S08L
import MoT.S08JH
import MoT.S34J1B
import CriticalFK.P99Critical
import CriticalFK.P88Canon
import CriticalFK.P88Cov
import MoT.S04C3B

/-! P291, part 2: surfaces with a critical boundary length. `Nice h` is a property of the surface (dilations) and does not see
constants. `good W` is a Borel set of nice fields, exactly invariant, which has full measure for the beads of weight `W`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41

/-- The critical length in initial units. -/
abbrev cr (h : HField) : Measure ℝ := S04.boundaryCritical hWin {0}ᶜ h

structure Nice (h : HField) : Prop where
  cg : CG {0}ᶜ h
  atom : ∀ x, cr h {x} = 0
  full : ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < cr h O

theorem flat : FlatEdge hWin {0}ᶜ := (S08L.dil_edge one_pos).2.1

theorem cr_off (h : HField) : cr h {0} = 0 := by simpa using (P88.critical_fin (U := hWin) {0}ᶜ h).1

theorem nice_ae {P : Measure HField} [IsProbabilityMeasure P] (hP : LocGFFEdge hWin {0}ᶜ P) : ∀ᵐ h ∂P, Nice h := by
  filter_upwards [cg_ae flat hP, (P149.local_chaos.1 hWin {0}ᶜ flat).2 P inferInstance hP] with h h1 h2
  exact ⟨h1, h2.1, h2.2⟩

theorem cr_dil {h : HField} (H : CG {0}ᶜ h) {a : ℝ} (ha : 0 < a) : CG {0}ᶜ (chg 2 hWin (mulChart a) h) ∧
    ∀ B ⊆ ({0}ᶜ : Set ℝ), MeasurableSet B → cr (chg 2 hWin (mulChart a) h) B = cr h ((fun x => a * x) '' B) :=
  cg_chart flat H (S08L.dil_edge ha)

theorem Nice.dil {h : HField} (H : Nice h) {a : ℝ} (ha : 0 < a) : Nice (chg 2 hWin (mulChart a) h) := by
  obtain ⟨h1, h2⟩ := cr_dil H.cg ha
  have hs : ∀ B ⊆ ({0}ᶜ : Set ℝ), (fun x => a * x) '' B ⊆ {0}ᶜ := by
    rintro B hB _ ⟨x, hx, rfl⟩
    exact mul_ne_zero ha.ne' (hB hx)
  refine ⟨h1, fun x => ?_, fun O hO hn hO0 => ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact cr_off _
    · rw [h2 _ (by simpa using Ne.symm hx) (measurableSet_singleton x), image_singleton]; exact H.atom _
  · rw [h2 _ hO0 hO.measurableSet]
    exact H.full _ ((Homeomorph.mulLeft₀ a ha.ne').isOpenMap O hO) (hn.image _) (hs O hO0)

theorem cr_shift (h : HField) (c : ℝ) : cr (shift h c) = ENNReal.ofReal (Real.exp c) • cr h := P99.critical_shift h c

theorem Nice.shift {h : HField} (H : Nice h) (c : ℝ) : Nice (shift h c) := by
  refine ⟨(cg_add flat H.cg (w := fun _ => c) continuousOn_const).1, fun x => ?_, fun O hO hn hO0 => ?_⟩
  · rw [cr_shift, Measure.smul_apply, H.atom, smul_zero]
  · rw [cr_shift, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (H.full O hO hn hO0).ne'

theorem dil_one (h : HField) : chg 2 hWin (mulChart ((1 : ℝ) : ℂ)) h = h := by
  have : mulChart ((1 : ℝ) : ℂ) = id := funext fun z => by simp [mulChart]
  rw [this, chg_id]

theorem dil_inv {a : ℝ} (ha : 0 < a) (h : HField) : chg 2 hWin (mulChart (a⁻¹ : ℝ)) (chg 2 hWin (mulChart (a : ℂ)) h) = h := by
  rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half (inv_pos.2 ha)), ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', dil_one]

theorem nice_dil {h : HField} {a : ℝ} (ha : 0 < a) : Nice (chg 2 hWin (mulChart a) h) ↔ Nice h := by
  refine ⟨fun H => ?_, fun H => H.dil ha⟩
  have := H.dil (inv_pos.2 ha)
  rwa [dil_inv ha] at this

theorem nice_shift {h : HField} {c : ℝ} : Nice (IGBlueprint.shift h c) ↔ Nice h := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

/-! ## The invariant set -/

theorem measurable_sh : Measurable fun p : HField × ℝ => IGBlueprint.shift p.1 p.2 := S04C3.meas_shift measurable_fst measurable_snd

/-- All dilations and all constants. -/
def mv (q : HField × ℝ × ℝ) : HField := IGBlueprint.shift (chg 2 hWin (mulChart (Real.exp q.2.1 : ℝ)) q.1) q.2.2

theorem measurable_mv : Measurable mv :=
  measurable_sh.comp (((S13K.measurable_dil 2).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

/-- **An invariant Borel set** of fields with the property `p`, for every property of surfaces which does not see constants. -/
theorem exists_good {p : HField → Prop} (h1 : ∀ a : ℝ, 0 < a → ∀ h, p (chg 2 hWin (mulChart a) h) ↔ p h)
    (h2 : ∀ c h, p (IGBlueprint.shift h c) ↔ p h) {μ : Measure HField} [SFinite μ] (H : ∀ᵐ h ∂μ, p h) :
    ∃ G : Set HField, MeasurableSet G ∧ (∀ h ∈ G, p h) ∧ (∀ᵐ h ∂μ, h ∈ G) ∧
      (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) ∧ ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G := by
  obtain ⟨A, a1, a2, a3, a4⟩ := S34J1.exists_inv (ν := (volume : Measure (ℝ × ℝ))) measurable_mv H fun h g => by
    unfold mv; rw [h2, h1 _ (Real.exp_pos _)]
  have b1 : ∀ a : ℝ, 0 < a → ∀ h ∈ A, chg 2 hWin (mulChart a) h ∈ A := fun a ha => by
    refine a4 _ (fun g => (g.1 + Real.log a, g.2)) ?_ fun h g => ?_
    · exact S34J1.quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving (Measure.QuasiMeasurePreserving.id volume)
    · unfold mv
      rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half (Real.exp_pos _)), Real.exp_add, Real.exp_log ha, ← Complex.ofReal_mul,
        mul_comm a]
  have b2 : ∀ c, ∀ h ∈ A, IGBlueprint.shift h c ∈ A := fun c => by
    refine a4 _ (fun g => (g.1, g.2 + c)) ?_ fun h g => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id volume) (measurePreserving_add_right volume c).quasiMeasurePreserving
    · unfold mv
      rw [S08J.chg_shift (conf_mul_half (Real.exp_pos _)), S04C3.shift_shift, add_comm c]
  refine ⟨A, a1, a2, a3, fun a ha h => ⟨fun k => ?_, b1 a ha h⟩, fun c h => ⟨fun k => ?_, b2 c h⟩⟩
  · have := b1 a⁻¹ (inv_pos.2 ha) _ k
    rwa [dil_inv ha] at this
  · have := b2 (-c) _ k
    rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

/-! ## Full measure -/

theorem aem_shape (W : ℝ) : AEMeasurable (beadShape 2 W) noise := (S04C1.aem_zero 2 (wedgeDrift 2 W))

theorem ae_shift (W : ℝ) : ∀ᵐ ω ∂noise, ∀ m : ℝ, beadOf 2 (wedgeDrift 2 W) 2 (ω, m) = IGBlueprint.shift (beadShape 2 W ω) m :=
  (SRO3.ae_good_sample latH).mono fun ω h m => by
    have h1 := S04C3.bead_shift (γ := 2) (v := 2) (by norm_num) (c := wedgeDrift 2 W) h 0 m
    rw [zero_add] at h1
    exact h1.symm

/-- The law of the shape is in the class of Section 3 up to both rays. -/
theorem shape_edge (W : ℝ) : LocGFFEdge hWin {0}ᶜ (noise.map (beadShape 2 W)) := by
  have q' : Measure.QuasiMeasurePreserving (Prod.snd : TwoSided × HField → HField) noise (gaussField hWin latH) :=
    Measure.quasiMeasurePreserving_snd
  refine (S03S2.half_rad 2 (P := noise) q'.measurable.aemeasurable q'.absolutelyContinuous
    (X := fun p x => 0 + hat 2 (wedgeDrift 2 W) p.1 x) (fun x => ?_) ?_).2
  · exact measurable_const.add ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const))
  · filter_upwards [SRO3.ae_good_sample latH] with p hp
    exact continuous_const.add (SRO3.hat_good zero_le_two _ hp).1

theorem nice_shape (W : ℝ) : ∀ᵐ ω ∂noise, Nice (beadShape 2 W ω) := by
  have : IsProbabilityMeasure (noise.map (beadShape 2 W)) := (Measure.isProbabilityMeasure_map_iff (aem_shape W)).2 inferInstance
  exact ae_of_ae_map (aem_shape W) (nice_ae (shape_edge W))

/-- A property of shapes which does not see constants holds for almost every bead. -/
theorem ae_bead {W : ℝ} {G : Set HField} (hG : MeasurableSet G) (h2 : ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G)
    (H : ∀ᵐ ω ∂noise, beadShape 2 W ω ∈ G) : ∀ᵐ h ∂beadLaw 2 W, h ∈ G := by
  refine (ae_map_iff (aemeasurable_beadOf 2 W) hG).2 ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw (wedgeDrift 2 W))).ae (H.and (ae_shift W))] with q hq
  have := hq.2 q.2
  rw [show q = (q.1, q.2) from rfl, this]
  exact (h2 _ _).2 hq.1

theorem exists_bead {p : HField → Prop} (h1 : ∀ a : ℝ, 0 < a → ∀ h, p (chg 2 hWin (mulChart a) h) ↔ p h)
    (h2 : ∀ c h, p (IGBlueprint.shift h c) ↔ p h) (W : ℝ) (H : ∀ᵐ ω ∂noise, p (beadShape 2 W ω)) :
    ∃ G : Set HField, MeasurableSet G ∧ (∀ h ∈ G, p h) ∧ (∀ᵐ h ∂beadLaw 2 W, h ∈ G) ∧
      (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) ∧ ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G := by
  have m := aem_shape W
  have e := m.ae_eq_mk
  have H' : ∀ᵐ h ∂noise.map (beadShape 2 W), p h := by
    rw [Measure.map_congr e]
    refine S34J1.ae_map' m.measurable_mk ?_
    filter_upwards [H, e] with ω h h' using h' ▸ h
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_good h1 h2 H'
  exact ⟨G, g1, g2, ae_bead g1 g5 (ae_of_ae_map m g3), g4, g5⟩

theorem nice_bead (W : ℝ) : ∀ᵐ h ∂beadLaw 2 W, Nice h := by
  obtain ⟨G, -, g2, g3, -, -⟩ := exists_bead (p := Nice) (fun a ha h => nice_dil ha) (fun c h => nice_shift) W (nice_shape W)
  exact g3.mono g2

end CriticalFK.P291
