import CriticalFK.P155Mix
import CriticalFK.P155Fam
import MoT.S03A10BB

/-! P155, part 9: the change of coordinates for a random map which is, on each of countably many small balls, a function of
data independent of the rough part of the field in the ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P155
open CriticalFK.S06 CriticalFK.P126 MoT.Anc MoT.S03S2

/-- A conformal map of a ball into a closed ball, seen on a dense sequence. -/
theorem maps_iff {f : ℂ → ℂ} {C : Window} {S : Window} (hf : Conf f C S) {z c : ℂ} {r s : ℝ} (hs : 0 < s)
    (hC : Metric.ball z r ⊆ points C) :
    MapsTo f (Metric.ball z r) (Metric.ball c s) ↔ ∀ n, den n ∈ Metric.ball z r → f (den n) ∈ Metric.closedBall c s := by
  refine ⟨fun h n hn => Metric.ball_subset_closedBall (h hn), fun h => ?_⟩
  have h1 : f '' Metric.ball z r ⊆ Metric.closedBall c s := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    have ho : IsOpen (Metric.ball z r ∩ f ⁻¹' (Metric.closedBall c s)ᶜ) :=
      (hf.diff.continuousOn.mono hC).isOpen_inter_preimage Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
    obtain ⟨n, hw⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho ⟨w, hw, hn⟩
    exact hw.2 (h n hw.1)
  have h2 : IsOpen (f '' Metric.ball z r) :=
    SmallGammaGeodesics.CC.isOpen_image_conf Metric.isOpen_ball (hf.diff.mono hC) (hf.inj.mono hC)
  have h3 := interior_maximal h1 h2
  rw [interior_closedBall _ hs.ne'] at h3
  exact fun w hw => h3 (mem_image_of_mem _ hw)

/-- An affine map of a ball into a ball. -/
theorem conf_default {z c : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Conf (fun w : ℂ => c + ((s / r : ℝ) : ℂ) * (w - z)) (ballW z r) (ballW c s) := by
  have h0 : ((s / r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hs hr).ne'
  refine ⟨by fun_prop, fun x _ y _ h => ?_, fun w hw => ?_⟩
  · have := mul_left_cancel₀ h0 (add_left_cancel h); exact sub_left_injective this
  · have hw' : ‖w - z‖ < r := mem_ball_iff_norm.1 hw
    refine mem_ball_iff_norm.2 ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hs hr).le]
    calc s / r * ‖w - z‖ < s / r * r := by gcongr
      _ = s := div_mul_cancel₀ _ hr.ne'

theorem ball_conn {z : ℂ} {r : ℝ} (hr : 0 < r) : IsConnected (points (ballW z r)) :=
  (convex_ball z r).isConnected ⟨z, Metric.mem_ball_self hr⟩

/-- In a window the local version measures paths as the version of the bigger window. -/
theorem win_ae (hV : LocalVersion localProxy) {U V : Window} (hVU : V ≤ U) (hc : IsConnected (points V)) {μ : Measure (Fld U)}
    (H : LocGFF U μ) : ∀ᵐ x ∂μ, InteriorMetric (points V) (localProxy V (restrictField V x)) ∧
      ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ points V) →
        length (localProxy U x) p a b = length (localProxy V (restrictField V x)) p a b := by
  have h1 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField hVU).aemeasurable (hV.2.1 _ _ (P127.loc_rest hVU H) hc)
  filter_upwards [h1, hV.2.2 U _ hVU μ H] with x h1 h2
  exact ⟨h1, fun p a b hab hp hpC => all_of_01 h1.1 h2 hab hp hpC⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One cell of the mixture, with a continuous part which may depend on everything. -/
theorem dom_mix {C B : Window} (hC : Bornology.IsBounded (points C)) (hB : Bornology.IsBounded (points B)) (γ : ℝ)
    {Q : Type} [MeasurableSpace Q] {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C B) (hm : ∀ z ∈ points C, Measurable fun q => Φ q z)
    {X ζ : Ω → Fld B} (mX : Measurable X) (mζ : Measurable ζ) (hζ : DomGFF B (P.map ζ))
    (hX : ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points B) ∧ X o = ζ o + regular B v) {θ : Ω → Q} (mθ : Measurable θ)
    (hi : IndepFun θ ζ P) {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points C) :
    DomGFF (ballW z₀ (ρ / 2)) (P.map fun o => restrictField (ballW z₀ (ρ / 2)) (chg γ C (Φ (θ o)) (X o))) := by
  have hb : ballW z₀ (ρ / 2) ≤ C := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hS
  have mr := Lib.N2_3R.measurable_restrictField hb
  have mc : Measurable fun p : Q × Fld B => chg γ C (Φ p.1) p.2 := (S05M6.measurable_chg_family γ hΦ hm).comp measurable_swap
  have : IsProbabilityMeasure (P.map θ) := (Measure.isProbabilityMeasure_map_iff mθ.aemeasurable).2 inferInstance
  have h1 := mix (m := P.map θ) hC hB γ hΦ hm hζ hρ hS
  rw [← (indepFun_iff_map_prod_eq_prod_map_map mθ.aemeasurable mζ.aemeasurable).1 hi,
    Measure.map_map (g := fun p : Q × Fld B => restrictField (ballW z₀ (ρ / 2)) (chg γ C (Φ p.1) p.2)) (mr.comp mc) (mθ.prodMk mζ)] at h1
  refine dom_of_diff (mr.comp (mc.comp (mθ.prodMk mX))) (mr.comp (mc.comp (mθ.prodMk mζ))) h1 ?_
  filter_upwards [hX] with o ⟨v, hv, h⟩
  have hc := hΦ (θ o)
  have cu : ContinuousOn (fun z => v (Φ (θ o) z)) (points C) := hv.comp hc.diff.continuousOn hc.maps
  refine ⟨fun z => v (Φ (θ o) z), cu.mono hb, ?_⟩
  show restrictField _ (chg γ C (Φ (θ o)) (X o)) = restrictField _ (chg γ C (Φ (θ o)) (ζ o)) + _
  rw [h, chg_add γ hc _ hv, rest_add hb, rest_reg hb (loc_cont cu)]

theorem loc_mix {C B : Window} (hC : Bornology.IsBounded (points C)) (hB : Bornology.IsBounded (points B)) (γ : ℝ)
    {Q : Type} [MeasurableSpace Q] {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C B) (hm : ∀ z ∈ points C, Measurable fun q => Φ q z)
    {X ζ : Ω → Fld B} (mX : Measurable X) (mζ : Measurable ζ) (hζ : DomGFF B (P.map ζ))
    (hX : ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points B) ∧ X o = ζ o + regular B v) {θ : Ω → Q} (mθ : Measurable θ)
    (hi : IndepFun θ ζ P) : LocGFF C (P.map fun o => chg γ C (Φ (θ o)) (X o)) := by
  refine locGFF_of fun z hz => ?_
  obtain ⟨ρ, hρ, hS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (C.isOpen.mem_nhds hz)
  have hb : Metric.closedBall z (ρ / 2) ⊆ points C := (Metric.closedBall_subset_closedBall (by linarith)).trans hS
  refine ⟨ρ / 2, by positivity, hb, ?_⟩
  have mg : Measurable fun o => chg γ C (Φ (θ o)) (X o) := (S05M6.measurable_chg_family γ hΦ hm).comp (mX.prodMk mθ)
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField (Metric.ball_subset_closedBall.trans hb)) mg]
  exact dom_mix hC hB γ hΦ hm mX mζ hζ hX mθ hi hρ hS

/-- **The transfer.** -/
theorem transfer (hNP : NormalizedProxy proxy) (hV : LocalVersion localProxy) {D S : Window} (hD : IsConnected (points D))
    {γ : ℝ} {H : Ω → Fld S} (mH : Measurable H) (hH : LocGFF S (P.map H))
    {F : Ω → ℂ → ℂ} {N : Set Ω} (mN : MeasurableSet N) (hF : ∀ o ∈ N, Conf (F o) D S)
    {G : Ω → Fld D} (mG : Measurable G) (hG : ∀ o ∈ N, G o = chg γ D (F o) (H o))
    {c : ℕ → ℂ} {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hcs : ∀ k, Metric.ball (c k) (s k) ⊆ points S)
    {X : ℕ → Type} [∀ k, MeasurableSpace (X k)] {θ : ∀ k, Ω → X k} (mθ : ∀ k, Measurable (θ k))
    {f : ∀ k, X k → ℂ → ℂ} (mf : ∀ k, ∀ z ∈ points D, Measurable fun x => f k x z) {E : ∀ k, Set (X k)} (mE : ∀ k, MeasurableSet (E k))
    (hE : ∀ k, ∀ x ∈ E k, Conf (f k x) D S)
    {ζ : ∀ k, Ω → Fld (ballW (c k) (s k))} (mζ : ∀ k, Measurable (ζ k)) (hζ : ∀ k, DomGFF (ballW (c k) (s k)) (P.map (ζ k)))
    (hd : ∀ k, ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points (ballW (c k) (s k))) ∧
      restrictField (ballW (c k) (s k)) (H o) = ζ k o + regular _ v)
    (hi : ∀ k, IndepFun (θ k) (ζ k) P) (hfF : ∀ k, ∀ᵐ o ∂P, θ k o ∈ E k → EqOn (F o) (f k (θ k o)) (points D))
    (cover : ∀ z ∈ points D, ∃ r > 0, Metric.closedBall z r ⊆ points D ∧
      ∀ᵐ o ∂P, o ∈ N → ∃ k, θ k o ∈ E k ∧ MapsTo (F o) (Metric.ball z r) (Metric.ball (c k) (s k))) :
    ∀ᵐ o ∂P, o ∈ N → InteriorMetric (points D) (localProxy D (G o)) ∧ Goal γ D S (G o) (H o) (F o) := by
  classical
  choose! r hr hrD hcov using cover
  -- the maps of one cell
  let E' : ∀ (_ : ℂ) (k : ℕ), Set (X k) := fun z k =>
    E k ∩ {x | ∀ n, den n ∈ Metric.ball z (r z) → f k x (den n) ∈ Metric.closedBall (c k) (s k)}
  have hbD : ∀ z ∈ points D, Metric.ball z (r z) ⊆ points D := fun z hz => Metric.ball_subset_closedBall.trans (hrD z hz)
  have mE' : ∀ z ∈ points D, ∀ k, MeasurableSet (E' z k) := fun z hz k => by
    refine (mE k).inter (measurableSet_setOfPred.2 (Measurable.forall fun n => ?_))
    by_cases hn : den n ∈ Metric.ball z (r z)
    · simp only [hn, true_imp_iff]
      exact measurableSet_setOfPred.1 ((mf k _ (hbD z hz hn)) Metric.isClosed_closedBall.measurableSet)
    · simp only [hn, false_imp_iff]; exact measurable_const
  let Φ : ∀ (_ : ℂ) (k : ℕ), X k → ℂ → ℂ := fun z k x =>
    if x ∈ E' z k then f k x else fun w => c k + ((s k / r z : ℝ) : ℂ) * (w - z)
  have hΦ : ∀ z ∈ points D, ∀ k x, Conf (Φ z k x) (ballW z (r z)) (ballW (c k) (s k)) := fun z hz k x => by
    by_cases h : x ∈ E' z k
    · have e : Φ z k x = f k x := ite_eq_left h
      rw [e]
      have h1 := hE k x h.1
      exact ⟨h1.diff.mono (hbD z hz), h1.inj.mono (hbD z hz), (maps_iff h1 (hs k) (hbD z hz)).2 h.2⟩
    · have e : Φ z k x = _ := ite_eq_right h
      rw [e]; exact conf_default (hr z hz) (hs k)
  have mΦ : ∀ z ∈ points D, ∀ k, ∀ w ∈ points (ballW z (r z)), Measurable fun x => Φ z k x w := fun z hz k w hw => by
    have e : (fun x => Φ z k x w) = fun x => if x ∈ E' z k then f k x w else c k + ((s k / r z : ℝ) : ℂ) * (w - z) := by
      funext x; by_cases h : x ∈ E' z k <;> simp only [Φ, h, ite_true, ite_false]
    rw [e]
    exact Measurable.ite (mE' z hz k) (mf k w (hbD z hz hw)) measurable_const
  -- the cell which is used
  have hcell : ∀ z ∈ points D, ∀ᵐ o ∂P, o ∈ N → ∃ k, θ k o ∈ E' z k ∧ EqOn (F o) (Φ z k (θ k o)) (points (ballW z (r z))) := by
    intro z hz
    filter_upwards [hcov z hz, ae_all_iff.2 hfF] with o h1 h2 hoN
    obtain ⟨k, k1, k2⟩ := h1 hoN
    have h3 := h2 k k1
    have h4 : θ k o ∈ E' z k := ⟨k1, (maps_iff (hE k _ k1) (hs k) (hbD z hz)).1 fun w hw => h3 (hbD z hz hw) ▸ k2 hw⟩
    have e : Φ z k (θ k o) = f k (θ k o) := ite_eq_left h4
    exact ⟨k, h4, fun w hw => by rw [e]; exact h3 (hbD z hz hw)⟩
  -- the fields of the cells
  let B : ℕ → Window := fun k => ballW (c k) (s k)
  let R : ∀ (k : ℕ), Ω → Fld (B k) := fun k o => restrictField (B k) (H o)
  have mR : ∀ k, Measurable (R k) := fun k => (Lib.N2_3R.measurable_restrictField (hcs k)).comp mH
  have hGc : ∀ z ∈ points D, ∀ o ∈ N, ∀ k, EqOn (F o) (Φ z k (θ k o)) (points (ballW z (r z))) →
      restrictField (ballW z (r z)) (G o) = chg γ (ballW z (r z)) (Φ z k (θ k o)) (R k o) := fun z hz o ho k h => by
    rw [hG o ho, rest_chg γ (hF o ho) (hbD z hz), chg_congr' γ h]
    exact (chg_rest γ (hΦ z hz k _) (hcs k) (H o)).symm
  have bB : ∀ (z : ℂ) (t : ℝ), Bornology.IsBounded (points (ballW z t)) := fun z t => Metric.isBounded_ball
  -- the law of the new field
  have hGl : LocGFF D ((P.restrict N).map G) := by
    refine locGFF_of fun z hz => ?_
    have r0 := hr z hz
    have hS : Metric.closedBall z (r z / 2) ⊆ points (ballW z (r z)) := Metric.closedBall_subset_ball (by linarith)
    have hb1 : ballW z (r z / 2 / 2) ≤ ballW z (r z) := Metric.ball_subset_ball (by linarith)
    have hb2 : Metric.closedBall z (r z / 2 / 2) ⊆ points D := (Metric.closedBall_subset_closedBall (by linarith)).trans (hrD z hz)
    have hb3 : ballW z (r z / 2 / 2) ≤ D := Metric.ball_subset_closedBall.trans hb2
    have mr3 := Lib.N2_3R.measurable_restrictField hb3
    refine ⟨r z / 2 / 2, by positivity, hb2, ?_⟩
    have h1 := fun k => dom_mix (P := P) (bB z (r z)) (bB (c k) (s k)) γ (hΦ z hz k) (mΦ z hz k) (mR k) (mζ k) (hζ k) (hd k) (mθ k) (hi k)
      (half_pos r0) hS
    refine dom_count h1 (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
    rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero] at h0
    have h2 : ∀ k, ∀ᵐ o ∂P, restrictField (ballW z (r z / 2 / 2)) (chg γ (ballW z (r z)) (Φ z k (θ k o)) (R k o)) ∉ A := fun k => by
      have m1 : Measurable fun o => restrictField (ballW z (r z / 2 / 2)) (chg γ (ballW z (r z)) (Φ z k (θ k o)) (R k o)) :=
        (Lib.N2_3R.measurable_restrictField hb1).comp ((S05M6.measurable_chg_family γ (hΦ z hz k) (mΦ z hz k)).comp ((mR k).prodMk (mθ k)))
      exact ae_of_ae_map m1.aemeasurable (measure_eq_zero_iff_ae_notMem.1 (h0 k))
    rw [Measure.map_map mr3 mG]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    refine (ae_map_iff (mr3.comp mG).aemeasurable hA.compl).2 ((ae_restrict_iff' mN).2 ?_)
    filter_upwards [hcell z hz, ae_all_iff.2 h2] with o k1 k2 hoN
    obtain ⟨k, -, k3⟩ := k1 hoN
    show restrictField _ (G o) ∉ A
    rw [← rest_rest hb1 (hbD z hz), hGc z hz o hoN k k3]
    exact k2 k
  -- countably many balls
  obtain ⟨t, htD, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := points D) (f := fun z => Metric.ball z (r z))
    fun z hz => nhdsWithin_le_nhds (Metric.ball_mem_nhds z (hr z hz))
  have A0 : ∀ᵐ o ∂P, o ∈ N → InteriorMetric (points D) (localProxy D (G o)) :=
    (ae_restrict_iff' mN).1 (ae_of_ae_map mG.aemeasurable (hV.2.1 D _ hGl hD))
  have A1 : ∀ᵐ o ∂P, ∀ z ∈ t, o ∈ N → _ := (ae_ball_iff htc).2 fun z hz =>
    (ae_restrict_iff' mN).1 (ae_of_ae_map mG.aemeasurable (win_ae hV (hbD z (htD hz)) (ball_conn (hr z (htD hz))) hGl))
  have A2 : ∀ᵐ o ∂P, ∀ k, _ := ae_all_iff.2 fun k => ae_of_ae_map mH.aemeasurable (win_ae hV (V := ballW (c k) (s k)) (hcs k) (ball_conn (hs k)) hH)
  have A3 : ∀ᵐ o ∂P, ∀ z ∈ t, ∀ k, Goal γ (ballW z (r z)) (ballW (c k) (s k)) (chg γ (ballW z (r z)) (Φ z k (θ k o)) (R k o)) (R k o)
      (Φ z k (θ k o)) := (ae_ball_iff htc).2 fun z hz => ae_all_iff.2 fun k => by
    have hz' := htD hz
    have l1 := loc_mix (P := P) (bB z (r z)) (bB (c k) (s k)) γ (hΦ z hz' k) (mΦ z hz' k) (mR k) (mζ k) (hζ k) (hd k) (mθ k) (hi k)
    refine cond_rule hNP hV (ball_conn (hr z hz')) (ball_conn (hs k)) γ (hΦ z hz' k) (mΦ z hz' k) (mR k) (mζ k)
      (S03A10B.loc_of_dom (hζ k)) (hd k) (mθ k) (hi k) (A2.mono fun o ho => (ho k).1) ?_
    exact ae_of_ae_map ((S05M6.measurable_chg_family γ (hΦ z hz' k) (mΦ z hz' k)).comp ((mR k).prodMk (mθ k))).aemeasurable
      (hV.2.1 _ _ l1 (ball_conn (hr z hz')))
  have A4 := (ae_ball_iff htc).2 fun z hz => hcell z (htD hz)
  filter_upwards [A0, A1, A2, A3, A4] with o a0 a1 a2 a3 a4 hoN
  refine ⟨a0 hoN, fun w hw => ?_⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht hw)
  obtain ⟨k, -, hk⟩ := a4 z hz hoN
  have hz' := htD hz
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball w hwz
  have h1 := a3 z hz k w hwz
  have ed : deriv (F o) w = deriv (Φ z k (θ k o)) w := hk.deriv Metric.isOpen_ball hwz
  rw [ed]
  refine h1.congr hρ fun p a b hab hp hpS => ⟨?_, ?_⟩
  · rw [(a1 z hz hoN).2 p a b hab hp fun u hu => hρs (hpS u hu), hGc z hz' o hoN k hk]
  · have hc := hΦ z hz' k (θ k o)
    have h2 : ∀ u ∈ Icc a b, (Φ z k (θ k o) ∘ p) u ∈ points (ballW (c k) (s k)) := fun u hu => hc.maps (hρs (hpS u hu))
    rw [← (a2 k).2 _ a b hab (hc.diff.continuousOn.comp hp fun u hu => hρs (hpS u hu)) h2]
    refine length_congr fun x hx y hy _ => ?_
    show localProxy S (H o) (Φ z k (θ k o) (p x)) (Φ z k (θ k o) (p y)) = localProxy S (H o) (F o (p x)) (F o (p y))
    rw [hk (hρs (hpS x hx)), hk (hρs (hpS y hy))]

end CriticalFK.P155
