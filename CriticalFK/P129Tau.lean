import CriticalFK.P129Mirror
import CriticalFK.P129Weighted

/-! The reflection `tau` for the local versions of the metric, and the comparison of weighted lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P126 MoT.Anc MoT.S03S2

theorem tau_mp : MeasurePreserving tau := by
  have h1 := (Complex.conjLIE.measurePreserving)
  have h2 := measurePreserving_add_right (volume : Measure ℂ) ((Real.pi : ℝ) * Complex.I)
  exact h2.comp h1

def tauHom : ℂ ≃ₜ ℂ := ⟨⟨tau, tau, tau_tau, tau_tau⟩, tau_cont, tau_cont⟩

theorem tau_smooth : ContDiff ℝ (⊤ : ℕ∞) tau := Complex.conjCLE.contDiff.add contDiff_const

theorem integral_tau (F : ℂ → ℝ) : ∫ x, F (tau x) = ∫ x, F x :=
  tau_mp.integral_comp tauHom.measurableEmbedding F

/-- The reflected test. -/
def tauT {A B : Window} (h : ∀ z, tau z ∈ points A → z ∈ points B) (φ : Test A) : Test B :=
  ⟨fun z => φ (tau z), φ.contDiff.comp tau_smooth, φ.hasCompactSupport.comp_homeomorph tauHom, by
    have : tsupport (fun z => φ (tau z)) = tau ⁻¹' tsupport φ := tsupport_comp_eq_preimage (g := φ) tauHom
    rw [this]
    exact fun z hz => h z (φ.tsupport_subset hz)⟩

theorem tauT_apply {A B : Window} (h : ∀ z, tau z ∈ points A → z ∈ points B) (φ : Test A) (z : ℂ) :
    tauT h φ z = φ (tau z) := rfl

theorem tauD_eq (k : DistC) (φ : TestC) : tauD k φ = k (tauT (fun _ _ => trivial) φ) :=
  tauD_apply k φ _ fun _ => rfl

def tauF (f : C(ℂ, ℝ)) : C(ℂ, ℝ) := ⟨fun z => f (tau z), f.continuous.comp tau_cont⟩

theorem ofCont_apply (f : C(ℂ, ℝ)) (φ : TestC) : ofCont f φ = ∫ z, φ z * f z := by
  rw [ofCont, Distribution.ofFun_apply (f.continuous.locallyIntegrable.locallyIntegrableOn _)]
  rfl

theorem tauD_add (k : DistC) (f : C(ℂ, ℝ)) : tauD (addFun k f) = addFun (tauD k) (tauF f) := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [tauD_eq, addFun, addFun, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, tauD_eq, ofCont_apply, ofCont_apply,
    ← integral_tau]
  congr 2
  funext z
  show φ (tau (tau z)) * f (tau z) = _
  rw [tau_tau]; rfl

/-- The rule for one field on the plane. -/
def Mir (G : Fun) (k : DistC) : Prop := GP G (tauD k) ∧
  ∀ z, Near (length (P126.mt (tauD k))) (fun p a b => length (P126.mt k) (tau ∘ p) a b) z 0

theorem mir_as (hN : NormalizedProxy proxy) {G : Fun} (hG : AS (GP G)) : AS (Mir G) := by
  intro Ω _ P _ X hX
  obtain ⟨g, f, hg, -, e⟩ := LQGMetric.DFGPS.T12.isGFFPlusCont_decomp hX
  filter_upwards [hG Ω P _ (SmallGammaGeodesics.CC.isGFFPlusCont_of_wp hg.1), metric_tau hN hg.1,
    hG Ω P _ (SmallGammaGeodesics.CC.isGFFPlusCont_of_wp (wp_tau hg.1))] with ω h1 h2 h3
  rw [e ω]
  refine ⟨by rw [tauD_add]; exact h3.add _, fun z => ?_⟩
  rw [tauD_add]
  have n1 : Near (length (P126.mt (tauD (g ω)))) (length (P126.mt (addFun (tauD (g ω)) (tauF (f ω))))) z (xi0 * tauF (f ω) z) :=
    fun ε hε => h3.weyl_length _ z hε
  have n2 : Near (length (P126.mt (g ω))) (length (P126.mt (addFun (g ω) (f ω)))) (tau z) (xi0 * f ω (tau z)) :=
    fun ε hε => h1.weyl_length _ _ hε
  have n3 := n2.comp (φ := tau) one_pos tau_cont.continuousOn
  have n4 := n3.congr one_pos (L₁ := length (P126.mt (tauD (g ω)))) (L₁' := fun p a b => length (P126.mt (addFun (g ω) (f ω))) (tau ∘ p) a b)
    fun p a b _ _ _ => ⟨P126.length_congr fun s _ t _ _ => (h2 (p s) (p t)).symm, rfl⟩
  have := n1.symm.trans n4
  rwa [show -(xi0 * tauF (f ω) z) + xi0 * f ω (tau z) = 0 from neg_add_cancel _] at this

/-- **The reflection for the local versions.** -/
theorem loc_tau {G : Fun} {P' : DistC → Prop} {U : Window} (hU : ∀ z ∈ points U, tau z ∈ points U) {x y : Fld U}
    (hxy : ∀ φ ψ : Test U, (∀ z, ψ z = φ (tau z)) → y φ = x ψ)
    (hx : Loc (fun k => GP G k ∧ Mir G k) U x) (hy : Loc (fun k => GP G k ∧ P' k) U y) {z : ℂ} (hz : z ∈ points U) :
    Near (length (localProxy U y)) (fun p a b => length (localProxy U x) (tau ∘ p) a b) z 0 := by
  obtain ⟨c, r, k, h1, ⟨-, hk, hn⟩, C⟩ := hx (tau z) (hU z hz)
  obtain ⟨c', r', k', h1', ⟨hk', -⟩, C'⟩ := hy z hz
  have h1a : z ∈ Metric.ball (tau c) r := by rw [Metric.mem_ball, ← tau_dist, tau_tau]; exact h1
  obtain ⟨ρ, hρ, hs⟩ := exists_small h1a h1'
  have s1 : ∀ w ∈ Metric.ball z ρ, tau w ∈ Metric.ball c r := fun w hw => by
    have := (hs (Metric.ball_subset_ball (by linarith) hw)).1
    rwa [Metric.mem_ball, ← tau_dist, tau_tau] at this
  have s2 : ballW z ρ ≤ ballW c' r' := fun w hw => (hs (Metric.ball_subset_ball (by linarith) hw)).2
  have hcU : ballW c r ≤ U := Metric.ball_subset_closedBall.trans C.sub
  have hcU' : ballW c' r' ≤ U := Metric.ball_subset_closedBall.trans C'.sub
  have eq : restrictTo (ballW z ρ) k' = restrictTo (ballW z ρ) (tauD k) := by
    refine Lib.N25_2.fld_ext fun φ => ?_
    have hAB : ∀ w, tau w ∈ points (ballW z ρ) → w ∈ points (ballW c r) := fun w hw => by
      have := s1 _ hw; rwa [tau_tau] at this
    let ψ : Test (ballW c r) := tauT hAB φ
    have a1 : restrictTo (ballW z ρ) k' φ = y (asTest U φ) := by
      rw [← rest_restrictTo s2, ← C'.eq, rest_rest s2 hcU', S03F1.restrict_eval (s2.trans hcU')]
    have a2 : x (asTest U ψ) = restrictTo (ballW c r) k ψ := by
      rw [← C.eq, S03F1.restrict_eval hcU]
    have a3 : restrictTo (ballW z ρ) (tauD k) φ = restrictTo (ballW c r) k ψ := by
      rw [← P02.restrictField_eq_restrictTo, ← P02.restrictField_eq_restrictTo, S03F1.restrict_eval le_top, S03F1.restrict_eval le_top]
      refine tauD_apply _ _ _ fun w => ?_
      rw [S03F1.asTest_apply le_top, S03F1.asTest_apply le_top]; rfl
    rw [a1, a3, ← a2]
    refine hxy _ _ fun w => ?_
    rw [S03F1.asTest_apply hcU, S03F1.asTest_apply (s2.trans hcU')]; rfl
  refine (hn z).congr hρ fun p a b hab hp hpS => ⟨?_, ?_⟩
  · rw [C'.len p a b hab hp fun t ht => s2 (hpS t ht)]
    exact hk.length_eq hk' eq.symm hab hp hpS
  · exact (C.len _ a b hab (tau_cont.comp_continuousOn hp) fun t ht => s1 _ (hpS t ht)).symm

end CriticalFK.P129
