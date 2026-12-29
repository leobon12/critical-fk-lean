import CriticalFK.P201TrCh
import CriticalFK.P201Limit
import CriticalFK.P201Dens
import SupercriticalConformalCovariance.ZBConformal.Pullback
import IGBlueprint.Lib.N48_2FinPrjDns
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Lib.GaMarkov79

/-! P201: the field of an exterior window from the field of a disc: tests, characteristic functions, law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (distPullback distPullback_apply integral_mul_confPushTest
  measurable_distPullback)
open scoped Classical

namespace CriticalFK.P201

/-- The conditional characteristic function of a layer. -/
def rch (U : Window) (A : Layer) (φ : Test U) : ℂ :=
  charGaussian (∫ z, layerMean U A z * φ z) (gv (off U A : Set ℂ) φ)

/-- One point is not seen by the Green variances. -/
theorem gv_punct {U : Window} (W : Window) (q : ℂ) (φ : Test U) :
    gv ((W : Set ℂ) \ {q}) φ = gv (W : Set ℂ) φ := by
  have := Lib.N25_1.zeroGFFTestCov_sdiff_finset W.isOpen {q} φ.continuous φ.hasCompactSupport
    φ.continuous φ.hasCompactSupport
  rwa [Finset.coe_singleton] at this

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ}

/-- The test on the disc. -/
def pu (P : Punct D U q f g) (ψ : Test U) : Test D := asTest D (confPushTest P.hg ψ)

theorem ext_coe {V W : Window} (h : V ≤ W) (φ : Test V) : ⇑(asTest W φ) = φ :=
  QMarkov.asTest_coe φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans h)

theorem pu_coe (P : Punct D U q f g) (ψ : Test U) : ⇑(pu P ψ) = confPushTest P.hg ψ :=
  ext_coe (pn_le D q) _

theorem gv_coe {V W : Window} {φ : Test V} {ψ : Test W} (S : Set ℂ) (h : (φ : ℂ → ℝ) = ψ) : gv S φ = gv S ψ := by
  unfold gv; rw [h]

/-- The green variances of corresponding sets. -/
theorem gv_pu (P : Punct D U q f g) (ψ : Test U) {O : Window} (hO : O ≤ U) {O' : Window}
    (h : ∀ w ∈ U, w ∈ O ↔ g w ∈ O') (hO' : O' ≤ D) : gv (O' : Set ℂ) (pu P ψ) = gv (O : Set ℂ) ψ := by
  have e : g '' (O : Set ℂ) = (O' : Set ℂ) \ {q} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(h w (hO hw)).1 hw, (P.hg.2.mapsTo (hO hw)).2⟩
    · rintro ⟨h1, h2⟩
      have h3 : z ∈ pn D q := ⟨hO' h1, h2⟩
      have h4 := P.gf z h3
      exact ⟨f z, (h _ (P.hf.2.mapsTo h3)).2 (by rw [h4]; exact h1), h4⟩
  rw [← gv_punct O' q, gv_coe _ (pu_coe P ψ)]
  exact Lib.N4_1.greenCov_subdomain_transport P.hg hO O.isOpen (O'.isOpen.sdiff isClosed_singleton) e ψ ψ

theorem int_pu (P : Punct D U q f g) (ψ : Test U) (u : ℂ → ℝ) :
    ∫ z, u z * pu P ψ z = ∫ w, u (g w) * ψ w := by
  rw [pu_coe]; exact integral_mul_confPushTest P.hg ψ u

/-- **Corresponding layers have the same characteristic functions.** -/
theorem rch_pu (P : Punct D U q f g) {A B : Layer} (h : Cor D U g A B) (ψ : Test U) :
    rch D B (pu P ψ) = rch U A ψ := by
  unfold rch
  rw [gv_pu P ψ (off_le U A) (fun w hw => (h w hw).1) (off_le D B), int_pu]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ U
  · show layerMean D B (g w) * ψ w = layerMean U A w * ψ w
    rw [(h w hw).2]
  · show layerMean D B (g w) * ψ w = layerMean U A w * ψ w
    have h0 : ψ w = 0 := ψ.zero_on_compl hw
    rw [h0, mul_zero, mul_zero]

/-- The field. -/
def rf (P : Punct D U q f g) (k : Fld D) : Fld U := distPullback P.hg (restrictField (pn D q) k)

theorem rf_apply (P : Punct D U q f g) (k : Fld D) (ψ : Test U) : rf P k ψ = k (pu P ψ) := by
  unfold rf
  rw [distPullback_apply, Lib.N2_3R.restrictField_apply (pn_le D q)]
  rfl

theorem meas_rf (P : Punct D U q f g) : Measurable (rf P) :=
  (measurable_distPullback P.hg).comp (Lib.N2_3R.measurable_restrictField (pn_le D q))

theorem Punct.admU (_ : Punct D U q f g) (hU : IsDirichletDomain U) : LQGMetric.ZBAdmissible U :=
  P202.admissible_of_dirichlet hU

theorem Punct.admD (P : Punct D U q f g) : LQGMetric.ZBAdmissible D :=
  P202.admissible_of_dirichlet (Or.inl P.dir)

/-- **The law.** -/
theorem rf_law (P : Punct D U q f g) (hU : IsDirichletDomain U) (c : ℝ) :
    (gffLaw D fun _ => c).map (rf P) = gffLaw U fun _ => c := by
  have hG := Lib.N25_2.gff_gffLaw P.admD (m := fun _ => c) (locallyIntegrableOn_const _)
  have hP : IsProbabilityMeasure (gffLaw D fun _ => c) := hG.1
  refine Lib.N9_5Fin.gff_eq (P.admU hU) (locallyIntegrableOn_const _)
    (Lib.N26_1Fin.gff_of_char (P.admU hU) (locallyIntegrableOn_const _) (meas_rf P) fun ψ => ?_)
  have h1 := Lib.N26_1Fin.gff_char P.admD hG (pu P ψ)
  have h2 : greenCov (points D) (pu P ψ) (pu P ψ) = greenCov (points U) ψ ψ :=
    gv_pu P ψ (O := U) le_rfl (O' := D) (fun w hw => ⟨fun _ => (P.hg.2.mapsTo hw).1, fun _ => hw⟩) le_rfl
  rw [h2, int_pu P ψ fun _ => c] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun k => by simp only [rf_apply]; rfl)

/-! ### Tests near the point -/

/-- Integrals and variances of the part away from the point converge. -/
theorem rch_near (P : Punct D U q f g) {χ : ℕ → ℂ → ℝ} (h : Cut (pn D q) χ) (φ : Test D) {B : Layer} {M : ℝ}
    (hB : ∀ z, |layerMean D B z| ≤ M) : Tendsto (fun j => rch D B (near h φ j)) atTop (𝓝 (rch D B φ)) := by
  have hm : Measurable (layerMean D B) := meas_lm measurable_const measurable_const measurable_id
  have h1 := near_lim h φ hm hB
  have e1 : ∫ z, (pn D q : Set ℂ).indicator (fun z => layerMean D B z * φ z) z = ∫ z, layerMean D B z * φ z := by
    refine integral_congr_ae ?_
    have : ∀ᵐ z : ℂ, z ≠ q := by simp [ae_iff]
    filter_upwards [this] with z hz
    by_cases h0 : z ∈ D
    · exact indicator_of_mem (show z ∈ (pn D q : Set ℂ) from ⟨h0, hz⟩) _
    · have h2 : φ z = 0 := φ.zero_on_compl h0
      rw [indicator_of_notMem fun h' => h0 h'.1, h2, mul_zero]
  rw [e1] at h1
  set O : Window := ⟨(off D B : Set ℂ) \ {q}, (off D B).isOpen.sdiff isClosed_singleton⟩
  have h2 := gv_near P.bD h φ (pn_le D q) (A := O) fun z hz => ⟨hz.1.1, hz.2⟩
  have e2 : ∀ ψ : Test D, gv (O : Set ℂ) ψ = gv (off D B : Set ℂ) ψ := fun ψ => gv_punct (off D B) q ψ
  simp only [e2] at h2
  exact (charG_cont.tendsto _).comp (h1.prodMk_nhds h2)

/-- The near part comes from a test of `U`. -/
theorem near_pu (P : Punct D U q f g) {χ : ℕ → ℂ → ℝ} (h : Cut (pn D q) χ) (φ : Test D) (j : ℕ) :
    near h φ j = pu P (confPushTest P.hf (nearV h φ j)) := by
  ext z
  rw [pu_coe, Lib.N48_2Fin.Prj.push_inv P.hf P.hg P.gf]
  rfl

end CriticalFK.P201
