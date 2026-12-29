import CriticalFK.P290One

/-! P290, 18: events for the pieces of one cut disk, as sets. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (lim2 near_lim)
open MoT.S13V (sumOf)

variable {γ : ℝ}

/-- The inputs. -/
structure Inp : Prop where
  hL : Q3_lengths
  hQ : Q3_limit
  hC : Q3_chain
  hCL : Q3_chain_limit
  h1 : Q1
  hm : Q1_match
  h4 : Q4_one
  ht : Q4_tail

theorem trunk_prob (hγ : Near γ) : IsProbabilityMeasure (trunkLaw γ) := by
  have h0 := gpos hγ
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h1 : 3 < γ ^ 2 := by nlinarith [hγ.1, Real.sqrt_nonneg 3]
  have hw : -2 < chainWeight γ - 2 := by unfold chainWeight; linarith
  exact Lib.StageLaw.isProbabilityMeasure_chordal (by positivity) (Lib.N7_1.legal_adj hw hw).1

/-- Functions of the ordered pieces are measurable up to null sets. -/
theorem aem_side (hγ : Near γ) {Y : Type} [MeasurableSpace Y] {f : Chain (Bead γ) → Y} (hf : Measurable f) (s : Side) (μ : Measure HField) [SFinite μ] :
    AEMeasurable (fun p : Cut => f (p.side γ s)) (μ.prod (trunkLaw γ)) := by
  have := trunk_prob hγ
  obtain ⟨A, mA, hA, aeA⟩ := exists_curves hγ
  let y0 : Y := f (Cut.side γ s (0, default))
  have h1 := S13C2.measurable_sector γ mA (fun c hc i => by rw [const_one c]; exact goodWalls_of (hA c hc) i) (sideOf s)
  have mB : MeasurableSet {x : Dec hWin 1 | x.2 ∈ A} := measurable_snd mA
  let F : Dec hWin 1 → Y := fun x => if x.2 ∈ A then f (sector γ (sideOf s) (RawChain.single x)) else y0
  have h2 : ∀ x : {x : Dec hWin 1 // x.2 ∈ A}, S13C0.Labelled (RawChain.single x.1) ∧ ∀ j l h c, RawChain.single x.1 j = some (l, h, c) → c ∈ A := fun x =>
    ⟨S13C0.labelled_single _, fun j l h c e => by
      obtain ⟨-, e2⟩ := S13C0.single_eq e
      have : x.1.2 = c := congrArg Prod.snd e2
      exact this ▸ x.2⟩
  have h3 : Measurable fun x : {x : Dec hWin 1 // x.2 ∈ A} => f (sector γ (sideOf s) (RawChain.single x.1)) :=
    hf.comp (h1.comp ((RawChain.measurable_single.comp measurable_subtype_coe).subtype_mk (h := h2)))
  have mF : Measurable F := by
    refine measurable_of_restrict_of_restrict_compl mB ?_ ?_
    · have e : {x : Dec hWin 1 | x.2 ∈ A}.domRestrict F = fun x => f (sector γ (sideOf s) (RawChain.single x.1)) := funext fun x => ite_eq_left x.2
      rw [e]; exact h3
    · have e : {x : Dec hWin 1 | x.2 ∈ A}ᶜ.domRestrict F = fun _ => y0 := funext fun x => ite_eq_right x.2
      rw [e]; exact measurable_const
  have mD : Measurable fun p : Cut => ((p.1, fun _ => p.2) : Dec hWin 1) := measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
  refine ⟨fun p => F (p.1, fun _ => p.2), mF.comp mD, ?_⟩
  refine (Measure.quasiMeasurePreserving_snd.ae aeA).mono fun p hp => ?_
  exact (ite_eq_left hp).symm

theorem ne1_one_pos : 0 < ne1 1 := by
  unfold ne1
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, POIA.nexp_ofReal zero_le_one]
  rw [tsub_pos_iff_lt]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by simp [Real.exp_lt_one_iff])

/-- **Events**: a kind of beads which is rare is rare among the pieces. The number `sumOf G ≥ 1` is the event. -/
theorem rare_event (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ⊤) : ∃ e : ℝ≥0∞, 0 < e ∧ ∀ᶠ γ in lim2, NearBelow γ →
    ∀ (s : Side) (G : Bead γ → ℝ≥0∞), Measurable G → ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ ≤ e →
      (beadLaw γ 2).prod (trunkLaw γ) ({p | 1 ≤ sumOf G (Cut.side γ s p)} ∩ SqD γ α β) ≤ δ := by
  have hk := ne1_one_pos
  have hk' : ne1 1 ≠ ⊤ := ((ne1_le 1).trans_lt ENNReal.one_lt_top).ne
  set δ' := ne1 1 * δ / 2 with hd
  have hd' : 0 < δ' := ENNReal.half_pos (ENNReal.mul_pos hk.ne' hδ.ne').ne'
  have hdt : δ' ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top hk' hδ') two_ne_zero
  obtain ⟨C, hC, ev⟩ := rare_disk I.hL I.hQ I.hC I.hCL I.h1 I.hm I.h4 I.ht hα hαβ hd'
  refine ⟨δ' / (C + 1), ENNReal.div_pos hd'.ne' (ENNReal.add_ne_top.2 ⟨hC.ne, ENNReal.one_ne_top⟩), ?_⟩
  filter_upwards [ev] with γ h1 hγ s G hG hs
  have hn := below_near hγ
  have := trunk_prob hn
  have h2 := h1 hγ s G hG
  have h3 : C * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ ≤ δ' := by
    calc _ ≤ (C + 1) * (δ' / (C + 1)) := mul_le_mul' (self_le_add_right _ _) hs
      _ ≤ δ' := ENNReal.mul_div_le
  have h4 : ∫⁻ p in SqD γ α β, ne1 (sumOf G (Cut.side γ s p)) ∂(beadLaw γ 2).prod (trunkLaw γ) ≤ ne1 1 * δ :=
    h2.trans ((add_le_add le_rfl h3).trans (ENNReal.add_halves _).le)
  have mS := measurableSet_SqD γ α β
  have a1 : AEMeasurable (fun p => ne1 (sumOf G (Cut.side γ s p))) (((beadLaw γ 2).prod (trunkLaw γ)).restrict (SqD γ α β)) :=
    (aem_side hn (measurable_ne1.comp (S13V.meas_sumOf hG)) s (beadLaw γ 2)).restrict
  have h5 := (mul_meas_ge_le_lintegral₀ a1 (ne1 1)).trans h4
  rw [Measure.restrict_apply' mS] at h5
  refine ((ENNReal.mul_le_mul_iff_right hk.ne' hk').1 (le_trans (mul_le_mul' le_rfl (measure_mono ?_)) h5))
  exact fun p hp => ⟨ne1_mono hp.1, hp.2⟩

end CriticalFK.P290
