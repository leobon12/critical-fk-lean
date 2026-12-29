import CriticalFK.P110Raw
import CriticalFK.P104Arc

/-! P110: the target label and the boundary measure after the automorphism of an auxiliary mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

variable {ν : Measure ℂ} {s t γ : ℝ}

theorem neg_one_circle : (-1 : ℂ) ∈ boundaryCircle := show ‖(-1 : ℂ)‖ = 1 by simp

/-- An automorphism carries the prescribed label to the prescribed label. -/
theorem label_aut (hs : 0 < s) (H : CircleLength ν s) (g : DiskAut) (H' : CircleLength (ν.map (autInv g)) s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    boundaryLabel ν (autMap g (-1)) t = autMap g (boundaryLabel (ν.map (autInv g)) (-1) t) := by
  set ν' := ν.map (autInv g) with hν'
  set y := boundaryLabel ν' (-1) t with hy
  have hyc : y ∈ boundaryCircle := P91.label_mem ν' neg_one_circle t
  have h1 : P91.cdf ν' s (-1) (turn (-1) y) = t := P91.turn_label hs H' neg_one_circle ⟨ht.1.le, ht.2⟩
  have hne : (-1 : ℂ) ≠ y := fun e => by
    have h0 : turn (-1) y = 0 := by rw [← e]; unfold turn; simp
    rw [h0, P91.cdf_zero] at h1; exact ht.1.ne h1
  have hback : ν'.map (autMap g) = ν := by
    rw [hν', Measure.map_map (P88.measurable_autMap g) (P88.measurable_autInv g)]
    have h2 : (autMap g ∘ autInv g) =ᵐ[ν] id := by
      have h3 : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by rw [ae_iff]; exact H.1
      filter_upwards [h3] with z hz
      exact P88.autMap_autInv g (le_of_eq hz)
    rw [Measure.map_congr h2, Measure.map_id]
  have h2 := P104.arc_mass g H'.1 (x := -1) (y := y) neg_one_circle hyc hne
  rw [hback] at h2
  have h3 : P91.cdf ν s (autMap g (-1)) (turn (autMap g (-1)) (autMap g y)) = t := by
    unfold P91.cdf at h1 ⊢; rw [h2]; exact h1
  have h4 := P91.label_cdf_turn hs H (x := autMap g (-1)) (P88.autMap_circle g neg_one_circle) (z := autMap g y)
    (P88.autMap_circle g hyc)
  rwa [h3] at h4

/-- The least preimage under a map which is an automorphism on the closed disk. -/
theorem preimage_aut {f : ℂ → ℂ} (g : DiskAut) (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → f z = autMap g z) {y : ℂ} (hy : y ∈ boundaryCircle) :
    primePreimage f (autMap g y) = y := by
  have h1 : (1 : ℂ) ∈ boundaryCircle := show ‖(1 : ℂ)‖ = 1 by simp
  have e : {a : ℝ | a ∈ Icc 0 1 ∧ f (S04.circleFrom 1 a) = autMap g y} = {a : ℝ | a ∈ Icc 0 1 ∧ S04.circleFrom 1 a = y} := by
    ext a
    refine and_congr_right fun _ => ?_
    have h2 : ‖S04.circleFrom 1 a‖ ≤ 1 := le_of_eq (P91.circleFrom_mem h1 a)
    rw [hf _ h2]
    exact ⟨P104.aut_inj g h2 (le_of_eq hy), fun h => by rw [h]⟩
  unfold primePreimage
  rw [e]
  have hl : IsLeast {a : ℝ | a ∈ Icc 0 1 ∧ S04.circleFrom 1 a = y} (turn 1 y) := by
    have h3 := P91.turn_mem 1 y
    refine ⟨⟨⟨h3.1, h3.2.le⟩, P91.circleFrom_turn h1 hy⟩, ?_⟩
    rintro a ⟨ha, ha'⟩
    rcases ha.2.lt_or_eq with h4 | h4
    · rw [← ha', P91.turn_circleFrom h1 ⟨ha.1, h4⟩]
    · rw [h4]; exact h3.2.le
  rw [hl.csInf_eq, P91.circleFrom_turn h1 hy]

/-- The field of the disk in the unit disk. -/
def unitOf (γ : ℝ) (H : StripField) : S04.DiskField := chg γ dWin (fun z => Complex.log (uncayley z)) H

theorem unit_eq (γ : ℝ) (H : StripField) : unitField γ (diskState γ H) = unitOf γ H := rfl

theorem measurable_unitOf (γ : ℝ) : Measurable (unitOf γ) := measurable_chg γ conf_strip

theorem unit_half (γ : ℝ) (H : StripField) : unitOf γ H = chg γ dWin uncayley (ofStrip γ H) := by
  unfold unitOf ofStrip
  rw [chg_comp γ S06P9.conf_log P88.conf_uncayley]; rfl

theorem chart_law (γ s : ℝ) : diskChartLaw γ s = (stripLaw γ s).map (unitOf γ) := by
  unfold diskChartLaw
  rw [half_eq, Measure.map_map (measurable_chg γ P88.conf_uncayley) (P91.measurable_ofStrip γ)]
  congr 1; funext H; exact (unit_half γ H).symm

/-- The boundary measure of the chart is the boundary measure of the state. -/
theorem chart_boundary (hγ : γ ≤ 2) (hs : 0 < s) {H : StripField} (hH : CircleLength (diskState γ H).2.2 s) :
    diskChartBoundary γ (unitOf γ H) = (diskState γ H).2.2 := by
  have e : chg γ hWin S04.cayley (unitOf γ H) = ofStrip γ H := by
    rw [unit_half, chg_comp γ P88.conf_uncayley P88.conf_cayley]
    exact (S03S2.chg_congr' γ (fun z hz => P88.uncayley_cayley (S03F1.mem_half.1 hz).le) _).trans (chg_id γ _)
  unfold diskChartBoundary
  rw [e, (state_len hs hH).1]
  refine Measure.map_congr ?_
  have h0 : ∀ᵐ a ∂halfLength γ (ofStrip γ H), a ≠ 0 := by
    rw [ae_iff]; simpa using half_zero hγ (ofStrip γ H)
  exact h0.mono fun a ha => (P91.bd_ne ha).symm

/-- A field whose boundary measure is the intrinsic one. -/
structure Good (γ s : ℝ) (H : StripField) : Prop where
  len : CircleLength (diskState γ H).2.2 s
  mem : unitOf γ H ∈ intrinsicGood γ
  eq : intrinsicDiskBoundary γ (unitOf γ H) = (diskState γ H).2.2

theorem ae_good (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) :
    ∀ᵐ H ∂stripLaw γ s, Good γ s H := by
  have h1 := (hI.2.2 γ hγ).2.2.1 s hs
  rw [chart_law] at h1
  filter_upwards [ae_of_ae_map (measurable_unitOf γ).aemeasurable h1, strip_good hL hγ hs] with H h2 h3
  exact ⟨h3, h2.1, h2.2.trans (chart_boundary (range_le hγ).2 hs h3)⟩

/-- **The boundary measure of the centred field** is the image of the boundary measure of the parent. -/
theorem boundary_aut (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) {H K : StripField} (hH : Good γ s H)
    (hK : Good γ s K) (g : DiskAut) (e : unitOf γ K = autField γ g (unitOf γ H)) :
    ((diskState γ K).2.2 : Measure ℂ) = ((diskState γ H).2.2 : Measure ℂ).map (autInv g) := by
  have h := ((hI.2.2 γ hγ).2.2.2 _ hH.mem g).2
  rw [← e, hK.eq, hH.eq] at h
  exact h

/-- The state with source `-1`, the prescribed target and the auxiliary mark at `1`. -/
def tgt (γ t : ℝ) (K : StripField) : AuxiliaryD :=
  (((diskState γ K, -1), boundaryLabel (diskState γ K).2.2 (-1) t), 1)

/-- **The closed state for one sample.** -/
theorem closed_state (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1)
    {d : DiskState} {x b : ℂ} (hm : Marks x b) {K : StripField}
    (hK : tra γ (fieldGauge (auxiliaryRawField γ (((d, x), boundaryLabel d.2.2 x t), b)))
      (auxiliaryRawField γ (((d, x), boundaryLabel d.2.2 x t), b)) = K)
    (hd : d.2.2 = (diskState γ d.1).2.2) (h1 : Good γ s d.1) (h2 : Good γ s K) :
    auxiliaryClosedState γ (((d, x), boundaryLabel d.2.2 x t), b) = tgt γ t K := by
  set y := boundaryLabel d.2.2 x t with hy
  set u := fieldGauge (auxiliaryRawField γ (((d, x), y), b)) with hu
  have e1 : auxiliaryClosedState γ (((d, x), y), b) = (((diskState γ K, -1),
      primePreimage (auxiliaryClosedMap γ (((d, x), y), b)) y), 1) := by
    rw [← hK]; rfl
  have e2 : unitOf γ K = autField γ (mAut hm u) (unitOf γ d.1) := by
    rw [← hK]; exact field_eq hm d y u
  have e3 := boundary_aut hI hγ h1 h2 _ e2
  have hl : CircleLength (((diskState γ d.1).2.2 : Measure ℂ).map (autInv (mAut hm u))) s := by rw [← e3]; exact h2.len
  have e4 := label_aut hs h1.len (mAut hm u) hl ht
  rw [mAut_neg, ← hd, ← hy] at e4
  have e5 := (congrArg (primePreimage (auxiliaryClosedMap γ (((d, x), y), b))) e4).trans
    (preimage_aut (mAut hm u) (fun z hz => closed_eq hm d y hz) (P91.label_mem _ neg_one_circle t))
  rw [e1, e5, hd, ← e3]
  rfl

end CriticalFK.P110
