import CriticalFK.P290One
import CriticalFK.P290Event
import CriticalFK.P290Kern

/-! P290, 31: below 4 the pieces of almost every single cut disk are good beads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)

variable {γ : ℝ} {M : NSet γ}

theorem massZ_ne (hL : Q3_lengths) (hγ : NearBelow γ) [SigmaFinite (beadLaw γ 2)] :
    P287.massZ (beadLaw γ 2) (fun h => (len γ .left h, len γ .right h)) univ ≠ 0 := by
  intro h0
  have h := P287.lint_massZ (ν := beadLaw γ 2) ((P287.measurable_len γ .left).prodMk (P287.measurable_len γ .right)) (h := fun _ => 1) measurable_const
  simp only [lintegral_one, h0, measure_univ, mul_one] at h
  have h2 := (lintegral_eq_zero_iff ENNReal.measurable_ofReal).1 h.symm
  have h3 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), False := by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with u a b
    have a : ENNReal.ofReal u = 0 := a
    exact absurd (ENNReal.ofReal_eq_zero.1 a) (not_le.2 b)
  rw [ae_iff] at h3
  simp at h3

/-- **All pieces of one disk are good beads.** -/
theorem ae_good_side (hL : Q3_lengths) (hC : Q3_chain) (h1 : Q1) (hm : Q1_match) (hγ : NearBelow γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) :
    ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), ∀ s, sumOf (badB M) (Cut.side γ s p) = 0 := by
  have := sf_two hL hγ
  have hn := below_near hγ
  have := trunk_prob hn
  obtain ⟨c, hW⟩ := exists_weld h1 hγ
  obtain ⟨A, mA, hA, aeA⟩ := exists_curves hn
  refine ae_all_iff.2 fun s => ?_
  let f : P287.D1Bead → ℝ≥0∞ := readB γ A (sideOf s) (sumOf (badB M))
  have mf : Measurable f := measurable_readB mA hA _ (S13V.meas_sumOf (measurable_badB M))
  have h2 := P287.lint_disks hγ (P287.measurable_len γ) mf (g := fun _ => 1) measurable_const
  have h3 : ∫⁻ r, P287.count γ f (fun _ => 1) r ∂disksUpTo γ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_lens hW hL hC hm hγ hM] with r hr
    obtain ⟨a, b, e⟩ := hr
    have e := (e s).1
    rw [sum_sector _ b _ fun j l h c hj => by rw [const_one c]; exact goodWalls_of (outer_of (a j _ hj)).good _, ENNReal.tsum_eq_zero] at e
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    have en := e n
    cases hx : r n with
    | none => rfl
    | some x =>
      rw [hx] at en
      show f x.2 * 1 = 0
      rw [mul_one]
      show (if x.2.2 ∈ A then sumOf (badB M) (sector γ (sideOf s) (RawChain.single x.2)) else 0) = 0
      split_ifs
      · exact en
      · rfl
  rw [h3] at h2
  simp only [mul_one, lintegral_const] at h2
  have mav : Measurable (P287.avg γ f) :=
    Measurable.lintegral_prod_right' (ν := trunkLaw γ) (f := fun q : HField × Curve => f (q.1, fun _ => q.2)) (mf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)))
  have h4 : ∫⁻ y, P287.avg γ f y ∂beadLaw γ 2 = 0 := by
    have h5 := (lintegral_eq_zero_iff (mav.mul_const _)).1 h2.symm
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h5] with y hy
    exact (mul_eq_zero.1 hy).resolve_right (massZ_ne hL hγ)
  have mf' : Measurable fun q : HField × Curve => f (q.1, fun _ => q.2) := mf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
  have h6 : ∫⁻ q, f (q.1, fun _ => q.2) ∂(beadLaw γ 2).prod (trunkLaw γ) = 0 := by rw [lintegral_prod _ mf'.aemeasurable]; exact h4
  filter_upwards [(lintegral_eq_zero_iff mf').1 h6, Measure.quasiMeasurePreserving_snd.ae aeA] with p a b
  have a : (if (fun _ : Fin 1 => p.2) ∈ A then sumOf (badB M) (sector γ (sideOf s) (RawChain.single (p.1, fun _ => p.2))) else 0) = 0 := a
  rw [ite_eq_left b] at a
  exact a

/-- The same for the single pieces. -/
theorem in_of_side {p : Cut} (hc : Good p.2) (h : ∀ s, sumOf (badB M) (Cut.side γ s p) = 0) {s : Side} {q : Piece} (hq : PieceOn p.2 s q) : fd γ p.1 q ∈ M.N := by
  have h1 := piece_le hc (h := p.1) (badB M) hq
  rw [show Cut.side γ s (p.1, p.2) = Cut.side γ s p from rfl, h s] at h1
  exact badB_zero M (le_antisymm h1 zero_le)

end CriticalFK.P290
