import CriticalFK.P471CriticalLocal
import MoT.S03A1BZF
import IGBlueprint.Lib.N21_2FinPush

/-! P612: exact translation covariance of the deterministic edge approximations. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT MoT.Anc
namespace CriticalFK.P612
open MoT.S03A1B

def translatedWindow (U : Window) (c : ℝ) : Window :=
  ⟨(fun z : ℂ => z + c) ⁻¹' points U, U.isOpen.preimage (by fun_prop)⟩

theorem conf_translate (U : Window) (c : ℝ) :
    Conf (fun z : ℂ => z + c) (translatedWindow U c) U :=
  ⟨by fun_prop, fun _ _ _ _ he => add_right_cancel he, fun _ hz => hz⟩

theorem corr_translate (γ c : ℝ) : corr γ (fun z : ℂ => z + c) = fun _ => 0 := by
  funext z
  simp [corr]

theorem translated_test {U : Window} (γ c : ℝ) (h : Fld U)
    (φ : Test (translatedWindow U c)) (ψ : Test U)
    (he : ∀ z : ℂ, ψ (z + c) = φ z) :
    chg γ (translatedWindow U c) (fun z : ℂ => z + c) h φ = h ψ := by
  have hf := conf_translate U c
  have him : (fun z : ℂ => z + c) '' points (translatedWindow U c) = points U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz
      refine ⟨z - c, ?_, sub_add_cancel _ _⟩
      change z - c + c ∈ points U
      simpa using hz
  have hp : Lib.N21_2Fin.IsPush (fun z : ℂ => z + c) (translatedWindow U c) φ ψ := by
    constructor
    · intro y hy
      rw [him] at hy
      exact image_eq_zero_of_notMem_tsupport (fun ht => hy (ψ.tsupport_subset ht))
    · intro z _
      simpa using he z
  unfold chg
  rw [corr_translate, hp.apply hf.diff hf.inj hf.maps continuousOn_const]
  simp

theorem edge_support (s x : ℝ) : tsupport (atScale edgeBump x s) ⊆
    closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) := by
  intro w hw
  have he := Real.exp_pos (-s)
  have q : tsupport edgeBump ⊆ closedBall (Complex.I / 2) (1 / 4) :=
    closure_minimal (fun z hz => by
      rw [mem_closedBall_iff_norm]
      exact (not_le.1 fun q => hz (S10.edgeBump_zero q)).le) isClosed_closedBall
  have h4 := q (tsupport_atScale edgeBump x s hw)
  rw [mem_closedBall_iff_norm] at h4 ⊢
  have h5 : w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) =
      Real.exp (-s) • (Real.exp s • (w - x) - Complex.I / 2) := by
    rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      Complex.real_smul]
    push_cast
    ring
  rw [h5, norm_smul, Real.norm_of_nonneg he.le]
  nlinarith

theorem translated_ball {U : Window} (c : ℝ) (z : ℂ) (r : ℝ) :
    closedBall z r ⊆ points (translatedWindow U c) ↔
      closedBall (z + c) r ⊆ points U := by
  constructor
  · intro h w hw
    have hw' : w - c ∈ closedBall z r := by
      simpa only [mem_closedBall, dist_eq_norm, sub_sub, add_comm] using hw
    have := h hw'
    change w - c + c ∈ points U at this
    simpa using this
  · intro h w hw
    apply h
    simpa only [mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub] using hw

theorem edgeDens_translate {U : Window} (γ c : ℝ) (h : Fld U) (s x : ℝ) :
    edgeDens γ (chg γ (translatedWindow U c) (fun z : ℂ => z + c) h) s x =
      edgeDens γ h s (x + c) := by
  have hc : (x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I + c =
      ((x + c : ℝ) : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I := by
    push_cast; ring
  have hfit := translated_ball (U := U) c
    ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3)
  rw [hc] at hfit
  unfold edgeDens
  by_cases ht : closedBall (((x + c : ℝ) : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)
      (Real.exp (-s) / 3) ⊆ points U
  · rw [if_pos (hfit.2 ht), if_pos ht]
    congr 3
    obtain ⟨h1, h2, -⟩ := atScale_facts S10.edgeBump_smooth
      (fun z hz => (edgeBump_ne hz).2.le) (x : ℂ) s
    obtain ⟨h1', h2', -⟩ := atScale_facts S10.edgeBump_smooth
      (fun z hz => (edgeBump_ne hz).2.le) ((x + c : ℝ) : ℂ) s
    apply translated_test
    intro z
    rw [asTest_co h1 h2 ((edge_support s x).trans (hfit.2 ht)),
      asTest_co h1' h2' ((edge_support s (x + c)).trans ht)]
    simp only [atScale, Complex.ofReal_add]
    congr 2
    ring
  · rw [if_neg (fun h => ht (hfit.1 h)), if_neg ht]

end CriticalFK.P612
