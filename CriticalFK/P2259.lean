import CriticalFK.P2259Input
import CriticalFK.P2258
import CriticalFK.P2261

/-! P2259: **`P2180.Gap6`**, the active slot at a jump. In one chart a jump Q consumes a slot of the passage P at the place 0 of P exactly if P ends in its caller at the birth of the child of Q, and Q is a bridge or a slice which holds the root of its ring
(`place_zero`, from `meets_iff`); this condition of the input is the same for partners (`tips_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2259
open I01 S08 P1548 P2153 P2148 P2176
open P2177 (Site site_ae)
open P2254 (Gen gen_ae)
open P2261 (New news)

/-- Almost every sample and choice of marks has the generic facts for every chart. -/
theorem gens {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : P965.Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → Gen p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  exact Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → Gen p z.1 h z.2) (ae_all_iff.2 fun h => gen_ae hT hF hp hm h)

/-- One block: the place 0 is read from its input. -/
theorem block_zero {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {K : Set ℂ} {W : Window} {b : Block Ω} (S : Site y b.ω b.u) (hE : ∀ h, eventuallyAdmissible y.primary b.ω h b.u → Gen y.primary b.ω h b.u)
    (hN : ∀ h, eventuallyAdmissible y.primary b.ω h b.u → New y.primary b.ω h b.u) (e : surfaceInput y b.ω = b.r.1.1) (ok : b.Ok y K W) {p i s j : ℕ} {P Q : Part} (hP : b.Spot p i P) (hQ : b.Spot s j Q)
    (iP : P2180.IsSweep P) (jQ : P2180.Jumps Q) {k l : ℕ} (hk : k < 2) (hl : l < 2) :
    P2180.Meets y.primary.scale (b.face y (i, true, k)) (b.face y (j, false, l)) 0 ↔ Tips b.r.1.1 P Q := by
  obtain ⟨bound, hb⟩ := ok.1.1.2.1
  have ha : eventuallyAdmissible y.primary b.ω b.h b.u := ok_admitted ok
  have rP := spot_reads ok hP
  have rQ := spot_reads ok hQ
  have pQ := ok.2.2.2.1.proper _ (spot_mem hQ)
  rw [← e] at rP rQ pQ ⊢
  exact place_zero S (hb.mono fun j hj => hj.2) (hE _ ha) (hN _ ha) rP rQ pQ iP jQ hk hl

/-- **The task.** All hypotheses are named statements. -/
theorem Gap6_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2180.Gap6 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  let Φ : Ω → MosaicMarks → Prop := fun ω u => Site y ω u ∧ (∀ h, eventuallyAdmissible y.primary ω h u → Gen y.primary ω h u) ∧ ∀ h, eventuallyAdmissible y.primary ω h u → New y.primary ω h u
  have hΦ : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Φ ω u := by
    filter_upwards [site_ae h1 h3 hy, gens h1 h3 (.inl hp.1) hp.2, news h1 h3 (.inl hp.1) hp.2] with ω a b c
    filter_upwards [a, b, c] with u a b c using ⟨a, b, c⟩
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Φ ω u}, {r | ∃ V, Fine (tt r) V}, hΦ, fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro ω hω r ⟨V, F⟩ ω' hω' r' ⟨V', F'⟩ e e' hTw
  refine ⟨{u | ¬ Φ ω u}, {u | ¬ Φ ω' u}, ae_iff.1 hω, ae_iff.1 hω', fun u hu u' hu' => ?_⟩
  intro c c' J J' π π' ok hin ok' hS p i i' P P' s j j' Q Q' hP hP' hQ hQ' iP jQ k hk l hl
  obtain ⟨S, G, N⟩ : Φ ω u := not_not.1 hu
  obtain ⟨S', G', N'⟩ : Φ ω' u' := not_not.1 hu'
  have sP := spot_same hS hP hP'
  have sQ := spot_same hS hQ hQ'
  have iP' : P2180.IsSweep P' := by
    cases P <;> first | exact iP.elim | skip
    cases P' <;> first | exact sP.elim | trivial
  have jQ' : P2180.Jumps Q' := by
    cases Q <;> first | exact jQ.elim | skip
    all_goals cases Q' <;> first | exact sQ.elim | trivial
  rw [block_zero (b := ⟨ω, r, u, c, J, π⟩) S G N e ok hP hQ iP jQ hk hl, block_zero (b := ⟨ω', r', u', c', J', π'⟩) S' G' N' e' ok' hP' hQ' iP' jQ' hk hl]
  exact tips_same (link_of hWU F F' hTw) (ok.2.2.2.1.proper _ (spot_mem hP)) (ok.2.2.2.1.proper _ (spot_mem hQ)) sP sQ (hin _ (spot_mem hP)) (hin _ (spot_mem hQ)) iP jQ

end CriticalFK.P2259
#print axioms CriticalFK.P2259.Gap6_of
#check (CriticalFK.P2259.Gap6_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2180.Gap6)
