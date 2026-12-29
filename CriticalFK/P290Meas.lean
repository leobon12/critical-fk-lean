import CriticalFK.P290Unif
import CriticalFK.P290Fix
import CriticalFK.P290Conv

/-! P290, 33: the test of Q6 as a function of the pieces, and its integral on the sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)

/-- The test of `Q6_pieces`. -/
def uR (γ : ℝ) (φ χ : Window1) (g g' : BeadTest) (p : Cut) : ℝ :=
  φ.fn (sideLens γ p.1).1 * χ.fn (sideLens γ p.1).2 * (laplace γ .right g (pieceList γ .left p) * laplace γ .left g' (pieceList γ .right p))

/-- The same number as a function of the surfaces. -/
def uB {γ : ℝ} (M : NSet γ) (φ χ : Window1) (g g' : BeadTest) (p : Cut) : ℝ≥0∞ :=
  winB M φ.fn .left .right g (p.side γ .left) * winB M χ.fn .right .left g' (p.side γ .right)

/-- One level: outer lengths and good pieces. -/
structure Lv {γ : ℝ} (M : NSet γ) (p : Cut) : Prop where
  out : Outer γ p
  good : ∀ s, sumOf (badB M) (p.side γ s) = 0

variable {γ : ℝ} {M : NSet γ}

theorem exists_pl {p : Cut} (hc : Good p.2) (γ : ℝ) (s : Side) : ∃ d, LOf γ s p d ∧ pieceList γ s p = d.out ∧ p.side γ s = plainBeads γ d.out := by
  have h := (exists_list hc γ p.1 s).1
  exact ⟨h.choose, h.choose_spec, dite_eq_left h, LOf.side_eq hc h.choose_spec⟩

theorem side_zero {p : Cut} (hc : Good p.2) (h : ∀ s q, PieceOn p.2 s q → fd γ p.1 q ∈ M.N) (s : Side) : sumOf (badB M) (p.side γ s) = 0 := by
  obtain ⟨d, hd, -, e⟩ := exists_pl hc γ s
  rw [e]
  refine (allIn_iff d.out).1 fun n x hx => ?_
  have hn : n ∈ occ d.out := by simp [occ, hx]
  obtain ⟨a, b, -⟩ := hd.entry hn
  rw [P285.fieldAt_eq, hx] at b
  rw [show x.2 = fd γ p.1 (d.piece n) from b]
  exact h s _ a

theorem Lv.eq {p : Cut} (H : Lv M p) (φ χ : Window1) (g g' : BeadTest) : uB M φ χ g g' p = ENNReal.ofReal (uR γ φ χ g g' p) := by
  have key : ∀ (ψ : Window1) (s t : Side) (g : BeadTest), winB M ψ.fn s t g (p.side γ s) = ENNReal.ofReal (ψ.fn (len γ s p.1).toReal * laplace γ t g (pieceList γ s p)) := fun ψ s t g => by
    obtain ⟨d, hd, e1, e2⟩ := exists_pl H.out.good γ s
    have h := H.good s
    rw [e2] at h ⊢
    rw [winB_eq ψ.nonneg ((allIn_iff d.out).2 h), e1, outer_total H.out hd]
  unfold uB
  rw [key, key, ← ENNReal.ofReal_mul (mul_nonneg (φ.nonneg _) (lap_mem _ _ _ _).1)]
  congr 1
  unfold uR
  show _ = φ.fn (len γ .left p.1).toReal * χ.fn (len γ .right p.1).toReal * _
  ring

theorem uR_nonneg (φ χ : Window1) (g g' : BeadTest) (p : Cut) : 0 ≤ uR γ φ χ g g' p :=
  mul_nonneg (mul_nonneg (φ.nonneg _) (χ.nonneg _)) (mul_nonneg (lap_mem _ _ _ _).1 (lap_mem _ _ _ _).1)

theorem uR_le {φ χ : Window1} {B : ℝ} (hB : 0 < B) (h : ∀ x, φ.fn x ≤ B ∧ χ.fn x ≤ B) (g g' : BeadTest) (p : Cut) : uR γ φ χ g g' p ≤ B * B := by
  have h1 : φ.fn (sideLens γ p.1).1 * χ.fn (sideLens γ p.1).2 ≤ B * B := mul_le_mul (h _).1 (h _).2 (χ.nonneg _) hB.le
  have h2 := mul_le_one₀ (lap_mem γ .right g (pieceList γ .left p)).2 (lap_mem γ .left g' (pieceList γ .right p)).1 (lap_mem γ .left g' (pieceList γ .right p)).2
  exact (mul_le_mul h1 h2 (mul_nonneg (lap_mem _ _ _ _).1 (lap_mem _ _ _ _).1) (by positivity)).trans (mul_one _).le

theorem aem_uB (hγ : Near γ) (φ χ : Window1) (g g' : BeadTest) : AEMeasurable (uB M φ χ g g') ((beadLaw γ 2).prod (trunkLaw γ)) :=
  (aem_side hγ (measurable_winB φ.cont .left .right g) .left _).mul (aem_side hγ (measurable_winB χ.cont .right .left g') .right _)

/-- The integral of the test. -/
theorem int_uR (hγ : Near γ) (H : ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), Lv M p) (φ χ : Window1) (g g' : BeadTest) :
    ∫ p, uR γ φ χ g g' p ∂(beadLaw γ 2).prod (trunkLaw γ) = (∫⁻ p, uB M φ χ g g' p ∂(beadLaw γ 2).prod (trunkLaw γ)).toReal := by
  have h1 : ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), (uB M φ χ g g' p).toReal = uR γ φ χ g g' p := H.mono fun p hp => by
    rw [hp.eq, ENNReal.toReal_ofReal (uR_nonneg _ _ _ _ _)]
  have h2 : AEStronglyMeasurable (uR γ φ χ g g') ((beadLaw γ 2).prod (trunkLaw γ)) := (aem_uB (M := M) hγ φ χ g g').ennreal_toReal.aestronglyMeasurable.congr h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => uR_nonneg _ _ _ _ _) h2]
  exact congrArg _ (lintegral_congr_ae (H.mono fun p hp => (hp.eq φ χ g g').symm))

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The integral on the sample space. -/
theorem smp_uB (hL : Q3_lengths) (hγ : Near γ) (H : ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), Lv M p) [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) {X : Ω → Curve}
    (hX : HasLawOn P X (trunkLaw γ)) {φ χ : Window1} (h : ∀ x, x ∉ Icc α β → φ.fn x = 0) (g g' : BeadTest) :
    ∫⁻ p, uB M φ χ g g' p ∂(beadLaw γ 2).prod (trunkLaw γ) = ∫⁻ x, wgt γ x * ENNReal.ofReal (uR γ φ χ g g' (smp γ X x)) ∂Qm α β P ∧
      AEMeasurable (fun x => ENNReal.ofReal (uR γ φ χ g g' (smp γ X x))) (Qm α β P) := by
  have hm := aem_uB (M := M) hγ φ χ g g'
  have e0 : ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), hm.mk _ p = ENNReal.ofReal (uR γ φ χ g g' p) := by
    filter_upwards [hm.ae_eq_mk, H] with p a b
    rw [← a, b.eq]
  have e1 := smp_ae hL hγ hα (β := β) hX e0
  have mS : MeasurableSet {p : Cut | (len γ .left p.1).toReal ∈ Icc α β} := ((P287.measurable_len γ .left).ennreal_toReal.comp measurable_fst) measurableSet_Icc
  constructor
  · rw [lintegral_congr_ae hm.ae_eq_mk]
    have h1 : ∫⁻ p, hm.mk _ p ∂(beadLaw γ 2).prod (trunkLaw γ) = ∫⁻ p in {p : Cut | (len γ .left p.1).toReal ∈ Icc α β}, hm.mk _ p ∂(beadLaw γ 2).prod (trunkLaw γ) := by
      rw [← lintegral_indicator mS]
      refine lintegral_congr_ae (e0.mono fun p hp => ?_)
      by_cases k : p ∈ {p : Cut | (len γ .left p.1).toReal ∈ Icc α β}
      · rw [indicator_of_mem k]
      · rw [indicator_of_notMem k]
        show hm.mk _ p = 0
        rw [hp]
        unfold uR
        rw [show φ.fn (sideLens γ p.1).1 = 0 from h _ k]; simp
    rw [h1, smp_int hL hγ hα hX hm.measurable_mk]
    exact lintegral_congr_ae (e1.mono fun x hx => by simp only [hx])
  · exact (hm.measurable_mk.comp_aemeasurable (aem_smp hX.1)).congr e1
end

end CriticalFK.P290
