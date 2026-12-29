import CriticalFK.P126CovA
import CriticalFK.P126Versions

/-! One conformal map `φ : V → U`, one charge `γ`: almost surely, near every point of `V`, the local
version on `U` measures `φ ∘ p` as the local version of the pullback measures `p`, up to `|φ'|` to the
power `xi0 (Q0 - Q γ)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2 SmallGammaGeodesics.CC

variable {φ : ℂ → ℂ} {V U : Window} {c : ℂ} {R R' : ℝ}

theorem Near.comp {L L' : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞} {z : ℂ} {e : ℝ} (h : Near L L' (φ z) e) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hφ : ContinuousOn φ (Metric.ball z ρ₀)) : Near (fun p a b => L (φ ∘ p) a b) (fun p a b => L' (φ ∘ p) a b) z e := by
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := h ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 ((hφ.continuousAt (Metric.ball_mem_nhds z hρ₀)).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
  refine ⟨min δ ρ₀, lt_min hδ hρ₀, fun p a b hab hp hpS => H (φ ∘ p) a b hab
    (hφ.comp hp fun t ht => Metric.ball_subset_ball (min_le_right _ _) (hpS t ht))
    fun t ht => hs (Metric.ball_subset_ball (min_le_left _ _) (hpS t ht))⟩

/-- Covariance near all points of a ball, for one field `k`. -/
def CovBall (G : Fun) (φ : ℂ → ℂ) (U : Window) (c : ℂ) (R' : ℝ) (k : DistC) : Prop :=
  ∃ k₁, GP G k₁ ∧ restrictTo (ballW c R') k₁ = chg gamma0 (ballW c R') φ (restrictTo U k) ∧
    ∀ z ∈ Metric.ball c R', Near (length (mt k₁)) (fun p a b => length (mt k) (φ ∘ p) a b) z 0

theorem covBall_of {G : Fun} (hφ : Conf φ V U) (hR : R' < R) (hs : Metric.closedBall c R ⊆ points V) {x₀ g : DistC}
    {fx cc rc : C(ℂ, ℝ)} (hx₀ : GP G x₀) (hg : GP G g) (hrc : ∀ z ∈ Metric.ball c R', rc (φ z) = -cc z)
    (e : restrictTo (ballW c R') (addFun g cc) = chg gamma0 (ballW c R') φ (restrictTo U (addFun x₀ fx)))
    (h : ∀ z ∈ Metric.ball c R', ∀ w ∈ Metric.ball c R', (proxy g).internal (Metric.ball c R') z w =
      confMetric proxy φ (Metric.ball c R') x₀ (fx + rc) z w) : CovBall G φ U c R' (addFun x₀ fx) := by
  have hn := nbhd_of hφ hR hs
  have hc : ContinuousOn φ (Metric.ball c R') := hn.continuousOn.mono (Metric.ball_subset_ball hR.le)
  refine ⟨_, hg.add cc, e, fun z hz => ?_⟩
  obtain ⟨ρ₀, hρ₀, hρs⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z hz
  have n1 : Near (length (mt g)) (length (mt (addFun g cc))) z (xi0 * cc z) := fun ε hε => hg.weyl_length cc z hε
  have n2 : Near (length (mt (addFun x₀ fx))) (length (mt (addFun (addFun x₀ fx) rc))) (φ z) (xi0 * rc (φ z)) :=
    fun ε hε => (hx₀.add fx).weyl_length rc (φ z) hε
  rw [hrc z hz] at n2
  have n3 := (n2.comp hρ₀ (hc.mono hρs)).symm
  have n4 : Near (length (mt g)) (fun p a b => length (mt (addFun x₀ fx)) (φ ∘ p) a b) z (-(xi0 * -cc z)) := by
    refine n3.congr hρ₀ fun p a b hab hp hpS => ⟨?_, rfl⟩
    have hpB : ∀ t ∈ Icc a b, p t ∈ Metric.ball c R' := fun t ht => hρs (hpS t ht)
    have l1 := length_internal _ hg.isLength (Metric.isOpen_ball (x := c) (ε := R')) hab hp hpB
    have l2 := length_internal _ ((hx₀.add fx).add rc).isLength hn.isOpen_image hab (hc.comp hp hpB) (p := φ ∘ p)
      fun t ht => mem_image_of_mem φ (hpB t ht)
    refine l2.symm.trans (Eq.trans (length_congr fun s hs t ht _ => ?_) l1)
    rw [LQGMetric.DFGPS.T12.addFun_addFun']
    exact (h _ (hpB s hs) _ (hpB t ht)).symm
  have := n1.symm.trans n4
  rwa [show -(xi0 * cc z) + -(xi0 * -cc z) = 0 by ring] at this

theorem covBall_as (hN : NormalizedProxy proxy) {G : Fun} (hG : AS (GP G)) (hφ : Conf φ V U) (hR : R' < R)
    (hs : Metric.closedBall c R ⊆ points V) : AS (CovBall G φ U c R') := by
  intro Ω _ P _ X hX
  obtain ⟨Q, hQ, h1, h2, h3, h4⟩ := exists_coupling hφ hR hs hX
  have hn := nbhd_of hφ hR hs
  have hψ : ∀ z ∈ Metric.ball c R, Function.invFunOn φ (Metric.ball c R) (φ z) = z := fun z hz => hn.invFunOn_apply hz
  have hi := hn.inv hψ
  obtain ⟨β, -, hβ, hβ1⟩ := hi.exists_cutoff
  let rv : C(ℂ, ℝ) → C(ℂ, ℝ) := revCont hi.isOpen_W hi.continuousOn β hβ
  have hrv : ∀ (f : C(ℂ, ℝ)), ∀ z ∈ Metric.ball c R', rv f (φ z) = -f z := fun f z hz => by
    have := revCont_eq_on hi.isOpen_W hi.continuousOn hβ (S := φ '' Metric.ball c R')
      (fun y hy => hβ1 y (subset_closure hy)) f (φ z) (mem_image_of_mem φ hz)
    rwa [hψ z (Metric.ball_subset_ball hR.le hz)] at this
  have hrm : Measurable rv := measurable_revCont _ _ β hβ
  have m1 : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hf : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => q.2.1 + rv q.2.2.2 :=
    ContinuousMap.measurable_iff_eval.2 fun w =>
      (ContinuousMap.measurable_iff_eval.1 m1 w).add (ContinuousMap.measurable_iff_eval.1 (hrm.comp m2) w)
  have hCC : ConfCov gamma0 proxy := masterCCStrong_of_masterCCLE masterCCLE_holds gamma0 gamma0_spec.1 gamma0_spec.2.1 proxy hN.1
  have h5 := hCC φ _ _ hn Q _ _ _ h2 h1 hf (h4.mono fun q hq => coupling_of_chart hφ hR hs (fun z hz => by
    show q.2.1 (φ z) + rv q.2.2.2 (φ z) = _
    rw [hrv _ z hz, sub_eq_add_neg]) hq)
  have h6 : ∀ᵐ q ∂Q, CovBall G φ U c R' (addFun q.1 q.2.1) := by
    filter_upwards [h4, h5, hG _ Q _ (isGFFPlusCont_of_wp h1), hG _ Q _ (isGFFPlusCont_of_wp h2)] with q b1 b2 b3 b4
    exact covBall_of hφ hR hs b3 b4 (hrv _) b1 b2
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : PolishSpace C(ℂ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h7 := ThickPoints.Ha.ae_map_of_ae (measurable_addFun.comp (measurable_fst.prodMk m1)) h6
  refine ae_of_ae_map hX.1.aemeasurable (p := CovBall G φ U c R') ?_
  rw [← h3]; exact h7

/-- Covariance near all points of `V`. -/
def Cov (G : Fun) (φ : ℂ → ℂ) (V U : Window) (k : DistC) : Prop :=
  ∀ z ∈ points V, ∃ (c : ℂ) (r : ℝ), z ∈ Metric.ball c r ∧ Metric.closedBall c r ⊆ points V ∧ CovBall G φ U c r k

theorem cov_as (hN : NormalizedProxy proxy) {G : Fun} (hG : AS (GP G)) (hφ : Conf φ V U) : AS (Cov G φ V U) := by
  intro Ω _ P _ X hX
  have h0 : ∀ z ∈ points V, ∃ r > 0, Metric.closedBall z r ⊆ points V := fun z hz =>
    Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hz)
  choose! r hr hrs using h0
  obtain ⟨t, htV, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := points V) (f := fun z => Metric.ball z (r z / 2))
    fun z hz => nhdsWithin_le_nhds (Metric.ball_mem_nhds z (half_pos (hr z hz)))
  have h1 : ∀ᵐ ω ∂P, ∀ z ∈ t, CovBall G φ U z (r z / 2) (X ω) := (ae_ball_iff htc).2 fun z hz =>
    covBall_as hN hG hφ (half_lt_self (hr z (htV hz))) (hrs z (htV hz)) Ω P X hX
  filter_upwards [h1] with ω h1 z hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hz)
  exact ⟨w, _, hzw, (Metric.closedBall_subset_closedBall (half_le_self (hr w (htV hw)).le)).trans (hrs w (htV hw)), h1 w hw⟩

/-- **One conformal map.** -/
theorem fixed_map (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) (hφ : Conf φ V U) (γ : ℝ)
    {μ : Measure (Fld U)} (H : LocGFF U μ) : ∀ᵐ x ∂μ, ∀ z ∈ points V,
      Near (length (localProxy V (chg γ V φ x))) (fun p a b => length (localProxy U x) (φ ∘ p) a b) z
        (chargeWeight γ * Real.log ‖deriv φ z‖) := by
  obtain ⟨G, hG⟩ := exists_gp hN
  have hT : AS fun _ => True := fun _ _ _ _ _ _ => ae_of_all _ fun _ => trivial
  filter_upwards [loc_ae hV hG (cov_as hN hG hφ) H,
    ae_of_ae_map (measurable_chg gamma0 hφ).aemeasurable (loc_ae hV hG hT (locGFF_chg gamma0 hφ H)),
    ae_of_ae_map (measurable_chg γ hφ).aemeasurable (loc_ae hV hG hT (locGFF_chg γ hφ H))] with x h1 h2 h3 z hz
  have hd : ContinuousOn (fun w => (Q0 - LQGMetric.Q γ) * Real.log ‖deriv φ w‖) (points V) :=
    continuousOn_const.mul (((hφ.diff.deriv V.isOpen).continuousOn.norm).log fun w hw => norm_ne_zero_iff.2 (hφ.deriv_ne hw))
  have e : chg gamma0 V φ x = chg γ V φ x + regular V fun w => (Q0 - LQGMetric.Q γ) * Real.log ‖deriv φ w‖ := by
    rw [chg_eq gamma0 hφ, chg_eq γ hφ, add_assoc, ← reg_add (loc_cont (hφ.corr_cont γ)) (loc_cont hd)]
    congr 1
    refine reg_congr fun w _ => ?_
    show LQGMetric.Q gamma0 * _ = LQGMetric.Q γ * _ + (LQGMetric.Q gamma0 - LQGMetric.Q γ) * _
    ring
  have n1 := loc_shift hd e h3 h2 hz
  obtain ⟨c, r, k, hzc, ⟨hk, hck⟩, C⟩ := h1 (φ z) (hφ.maps hz)
  obtain ⟨c₁, r₁, hz₁, hs₁, k₁, hk₁, e₁, N₁⟩ := hck z hz
  obtain ⟨c', r', k', hzc', ⟨hk', -⟩, C'⟩ := h2 z hz
  obtain ⟨σ, hσ, hσs⟩ := exists_small hz₁ hzc'
  have hca : ContinuousAt φ z := hφ.diff.continuousOn.continuousAt (V.isOpen.mem_nhds hz)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (hca.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hzc))
  set τ := min σ δ
  have hτ : 0 < τ := lt_min hσ hδ
  have s0 : Metric.ball z τ ⊆ Metric.ball z (2 * σ) := Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have s1 : ballW z τ ≤ ballW c₁ r₁ := fun w hw => (hσs (s0 hw)).1
  have s2 : ballW z τ ≤ ballW c' r' := fun w hw => (hσs (s0 hw)).2
  have s3 : ballW z τ ≤ V := s1.trans (Metric.ball_subset_closedBall.trans hs₁)
  have s4 : MapsTo φ (points (ballW z τ)) (points (ballW c r)) := fun w hw =>
    hδs (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hcr : ballW c r ≤ U := Metric.ball_subset_closedBall.trans C.sub
  have hCτ : Conf φ (ballW z τ) (ballW c r) := ⟨hφ.diff.mono s3, hφ.inj.mono s3, s4⟩
  have hC₁ : Conf φ (ballW c₁ r₁) U := conf_mono hφ (Metric.ball_subset_closedBall.trans hs₁)
  have eq : restrictTo (ballW z τ) k₁ = restrictTo (ballW z τ) k' := by
    rw [← rest_restrictTo s1, e₁, rest_chg gamma0 hC₁ s1, ← chg_rest gamma0 hCτ hcr, rest_restrictTo hcr, ← C.eq,
      chg_rest gamma0 hCτ hcr, ← rest_restrictTo s2, ← C'.eq,
      rest_rest s2 (Metric.ball_subset_closedBall.trans C'.sub), rest_chg gamma0 hφ s3]
  have n2 : Near (length (localProxy V (chg gamma0 V φ x))) (fun p a b => length (localProxy U x) (φ ∘ p) a b) z 0 := by
    refine (N₁ z hz₁).congr hτ fun p a b hab hp hpS => ⟨?_, ?_⟩
    · rw [C'.len p a b hab hp fun t ht => s2 (hpS t ht)]
      exact hk₁.length_eq hk' eq hab hp hpS
    · exact (C.len _ a b hab ((hφ.diff.continuousOn.mono s3).comp hp hpS) fun t ht => s4 (hpS t ht)).symm
  have := n1.trans n2
  rwa [add_zero, ← mul_assoc] at this

end CriticalFK.P126
