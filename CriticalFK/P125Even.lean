import CriticalFK.S04Defs
import MoT.S03F2E
import MoT.S03A9AB
import IGBlueprint.Lib.N50_2FinYCov

/-! P125. The even part of a zero boundary field on `B ∪ B̄` is a zero boundary field on `B`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1 QuantumZipper
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- The mirror image of a window. -/
def mir (B : Window) : Window := ⟨star ⁻¹' (B : Set ℂ), B.isOpen.preimage continuous_star⟩

lemma mem_mir {B : Window} {z : ℂ} : z ∈ (mir B : Set ℂ) ↔ star z ∈ (B : Set ℂ) := Iff.rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Window}

lemma star_both (B : Window) : MapsTo star (points (B ⊔ mir B)) (points (B ⊔ mir B)) := by
  rintro z (h | h)
  · exact Or.inr (by show star (star z) ∈ (B : Set ℂ); rwa [star_star])
  · exact Or.inl h

lemma conj_image (B : Window) : Complex.conjLIE '' (mir B : Set ℂ) = (B : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · exact fun hz => ⟨star z, by show star (star z) ∈ (B : Set ℂ); rwa [star_star], by
      show star (star z) = z; exact star_star z⟩

theorem even_cov (hd : Disjoint (B : Set ℂ) (mir B)) (hb : Bornology.IsBounded ((B ⊔ mir B : Window) : Set ℂ))
    {Y : Ω → Fld (B ⊔ mir B)} (hY : IsZeroBoundaryGFF (B ⊔ mir B) Y P) (φ ψ : Test B) :
    cov[fun ω => evenFld B (Y ω) φ, fun ω => evenFld B (Y ω) ψ; P] = zeroGFFTestCov B φ ψ := by
  let W : Window := B ⊔ mir B
  have hBW : B ≤ W := le_sup_left
  have := hY.process.gaussian.isProbabilityMeasure
  have hadm := zbAdmissible_of_isBounded hb
  let a : Test B → Test W := fun φ => asTest W φ
  let b : Test B → Test W := fun φ => asTest W fun z => φ (star z)
  have ha : ∀ φ z, a φ z = φ z := fun φ z => asTest_apply hBW φ z
  have hb' : ∀ φ z, b φ z = φ (star z) := fun φ z => exists_flip (star_both B) hBW φ z
  have hL : ∀ χ : Test W, MemLp (fun ω => Y ω χ) 2 P := fun χ => (hY.process.gaussian.hasGaussianLaw_eval χ).memLp_two
  have hcov := hY.process.covariance_eq
  have h0 : ∀ (φ : Test B) (x : ℂ), x ∉ (B : Set ℂ) → φ x = 0 := fun φ x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
  have a0 : ∀ φ : Test B, ∀ x ∈ (mir B : Set ℂ), a φ x = 0 := fun φ x hx => by
    rw [ha]; exact h0 φ x fun h => Set.disjoint_left.1 hd h hx
  have b0 : ∀ φ : Test B, ∀ x ∈ (B : Set ℂ), b φ x = 0 := fun φ x hx => by
    rw [hb']; exact h0 φ _ fun h => Set.disjoint_left.1 hd hx h
  have eW : (W : Set ℂ) = (B : Set ℂ) ∪ mir B := rfl
  have aa : zeroGFFTestCov (W : Set ℂ) (a φ) (a ψ) = zeroGFFTestCov B φ ψ := by
    rw [GM.zeroGFFTestCov_union_eq_left eW B.isOpen (mir B).isOpen hd (a0 φ) (a0 ψ), funext (ha φ), funext (ha ψ)]
  have bb : zeroGFFTestCov (W : Set ℂ) (b φ) (b ψ) = zeroGFFTestCov B φ ψ := by
    rw [GM.zeroGFFTestCov_union_eq_left (eW.trans (union_comm _ _)) (mir B).isOpen B.isOpen hd.symm (b0 φ) (b0 ψ),
      funext (hb' φ), funext (hb' ψ)]
    have := Lib.N50_2Fin.LowY.cov_iso Complex.conjLIE (mir B : Set ℂ) φ ψ
    rw [conj_image] at this
    exact this
  have ab : ∀ φ ψ : Test B, zeroGFFTestCov (W : Set ℂ) (a φ) (b ψ) = 0 := fun φ ψ =>
    GM.zeroGFFTestCov_eq_zero_of_split eW B.isOpen (mir B).isOpen hd (a0 φ) (b0 ψ)
      ((hadm _).1.2.2) ((hadm _).2.2.2) ((hadm _).1.2.2) ((hadm _).2.2.2)
  have ba : zeroGFFTestCov (W : Set ℂ) (b φ) (a ψ) = 0 := by
    rw [← hcov, covariance_comm, hcov]; exact ab ψ φ
  have e : ∀ φ : Test B, (fun ω => evenFld B (Y ω) φ) = fun ω => (√2)⁻¹ * ((fun ω => Y ω (a φ)) + fun ω => Y ω (b φ)) ω :=
    fun φ => funext fun ω => by
      rw [evenFld_eval (star_both B) hBW]
      show Y ω ((√2)⁻¹ • (a φ + b φ)) = _
      rw [map_smul, map_add]; rfl
  rw [e, e, covariance_const_mul_left, covariance_const_mul_right, covariance_add_left (hL _) (hL _) ((hL _).add (hL _)),
    covariance_add_right (hL _) (hL _) (hL _), covariance_add_right (hL _) (hL _) (hL _), hcov, hcov, hcov, hcov,
    aa, bb, ab, ba, add_zero, zero_add, ← two_mul, ← mul_assoc, ← mul_assoc]
  have : (√2)⁻¹ * (√2)⁻¹ * 2 = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this, one_mul]

/-- **The even part is a zero boundary field.** -/
theorem even_zb (hd : Disjoint (B : Set ℂ) (mir B)) (hb : Bornology.IsBounded ((B ⊔ mir B : Window) : Set ℂ))
    {Y : Ω → Fld (B ⊔ mir B)} (hY : IsZeroBoundaryGFF (B ⊔ mir B) Y P) :
    IsZeroBoundaryGFF B (fun ω => evenFld B (Y ω)) P := by
  have hBW : B ≤ B ⊔ mir B := le_sup_left
  have hm := (measurable_evenFld (star_both B) hBW).comp hY.measurable
  have e : (fun (φ : Test B) ω => evenFld B (Y ω) φ) = (fun (χ : Test (B ⊔ mir B)) ω => Y ω χ) ∘ evenTest (B ⊔ mir B) :=
    funext fun φ => funext fun ω => evenFld_eval (star_both B) hBW _ _
  refine ⟨hm, fun φ => (measurable_eval φ).comp hm, ?_, fun φ => ?_, even_cov hd hb hY⟩
  · rw [e]; exact hY.process.gaussian.comp_right _
  · simp only [evenFld_eval (star_both B) hBW]
    exact hY.process.centered _

end CriticalFK.P125
