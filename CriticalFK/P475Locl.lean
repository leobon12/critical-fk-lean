import CriticalFK.P155Master
import MoT.S03S2G

/-! P475: **the field of the critical disk through a random conformal map** which does not see the field inside a compact part of its image is
locally a free field. The proofs are the parts of `P155.transfer`, `P155.master_noise`, `P155.master` about the class of fields, without metrics. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P475
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06 CriticalFK.P126 CriticalFK.P155

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The transfer**, the part about the class of fields (from `P155.transfer`). -/
theorem loc_transfer {D S : Window}
    {γ : ℝ} {H : Ω → Fld S} (mH : Measurable H)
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
    LocGFF D ((P.restrict N).map G) := by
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

end Transfer

variable {E : Type} [MeasurableSpace E]

/-- The conclusion for all samples of the noise, for a map which is conformal and measurable everywhere. -/
theorem loc_noise {s : ℝ} (hs : 0 < s) [StandardBorelSpace E] [Nonempty E] {η : Measure E}
    [IsProbabilityMeasure η] {Fs : (StripNoise × I) × E → ℂ → ℂ} (hFs : ∀ o, Conf (Fs o) dWin quantumStrip)
    (mFs : ∀ z ∈ points dWin, Measurable fun o => Fs o z) {M' A' : Set ((StripNoise × I) × E)} (mM : MeasurableSet M')
    (hA : ∀ᵐ o ∂(stripNoiseLaw.prod (volume : Measure I)).prod η, o ∈ A')
    (key : ∀ c ρ, Metric.closedBall c ρ ⊆ points quantumStrip → ∀ o o', seen c ρ o = seen c ρ o' → o ∈ A' → o' ∈ A' → o ∈ M' →
      Metric.closedBall c ρ ⊆ Fs o '' points dWin → o' ∈ M' ∧ EqOn (Fs o') (Fs o) (points dWin)) :
    LocGFF dWin ((((stripNoiseLaw.prod (volume : Measure I)).prod η).restrict M').map fun o => chg 2 dWin (Fs o) (S04.diskField 2 s o.1.1)) := by
  let Om := (StripNoise × I) × E
  let P : Measure Om := (stripNoiseLaw.prod (volume : Measure I)).prod η
  have sbF : ∀ W : Window, StandardBorelSpace (Fld W) := fun W => LQGMetric.standardBorelSpace_distOn W
  have sbH : StandardBorelSpace HField := sbF hWin
  have sbO : StandardBorelSpace Om := std_sample
  obtain ⟨c, ρ, q, hρ, hcb, hqD, hball, hcov⟩ := rational_data
  choose ζ mζ hζd hζl hζi using fun k => rough (hρ k) (hcb k)
  have mR : ∀ k, Measurable fun Y : HField => restrictField (outW (c k) (ρ k)) (latS Y) := fun k =>
    (Lib.N2_3R.measurable_restrictField sdiff_subset).comp meas_latS
  have mθ : ∀ k, Measurable (seen (E := E) (c k) (ρ k)) := fun k => (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)).prodMk
    ((mR k).comp measurable_fst.fst.snd)
  have sbX : ∀ k, StandardBorelSpace ((TwoSided × (I × E)) × Fld (outW (c k) (ρ k))) := fun k => std_seen _
  have neO : Nonempty Om := inferInstance
  choose sel mσ hσ using fun k => S16C6.exists_choice (P := P) (mθ k).aemeasurable hA
  let H : Om → StripField := fun o => S04.diskField 2 s o.1.1
  have mH : Measurable H := (meas_field hs).comp measurable_fst.fst
  have mG : Measurable fun o : Om => chg 2 dWin (Fs o) (H o) := (S05M6.measurable_chg_family 2 hFs mFs).comp (mH.prodMk measurable_id)
  let Ek : ∀ k, Set ((TwoSided × (I × E)) × Fld (outW (c k) (ρ k))) := fun k =>
    {x | sel k x ∈ M'} ∩ {x | dist (c k) (Fs (sel k x) (q k)) + ρ k < (1 - ‖q k‖) * ‖deriv (Fs (sel k x)) (q k)‖ / 4}
  have mEk : ∀ k, MeasurableSet (Ek k) := fun k => by
    refine ((mσ k) mM).inter (measurableSet_lt ?_ ?_)
    · exact (measurable_const.dist ((mFs _ (hqD k)).comp (mσ k))).add_const _
    · exact (((S05M6.measurable_deriv (fun o => (hFs o).diff) mFs (hqD k)).comp (mσ k)).norm.const_mul _).div_const _
  have hsub : ∀ k, points (ballW (c k) (ρ k / 2)) ⊆ points quantumStrip := fun k =>
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by have := hρ k; linarith))).trans (hcb k)
  refine loc_transfer (P := P) (D := dWin) (S := quantumStrip) (γ := 2) mH
    (F := Fs) (N := M') mM (fun o _ => hFs o) (G := fun o => chg 2 dWin (Fs o) (H o)) mG (fun o _ => rfl) (c := c) (s := fun k => ρ k / 2)
    (fun k => half_pos (hρ k)) hsub (θ := fun k => seen (c k) (ρ k)) mθ (f := fun k x => Fs (sel k x)) (fun k z hz => (mFs z hz).comp (mσ k))
    (E := Ek) mEk (fun k x _ => hFs _) (ζ := fun k o => ζ k o.1.1.2) (fun k => (mζ k).comp measurable_fst.fst.snd)
    (fun k => by rw [lat_map (mζ k)]; exact hζl k) ?_ ?_ ?_ ?_
  · intro k
    filter_upwards [lat_ae (η := η) (hζd k), good_ae' (η := η)] with o ⟨v, hv, h⟩ hg
    obtain ⟨u, hu, h'⟩ := radial_part s hg (hsub k)
    refine ⟨fun z => v z + u z, hv.add hu, ?_⟩
    rw [h', h, add_assoc, ← reg_add (loc_cont hv) (loc_cont hu)]
  · exact fun k => lat_ind (mζ k) (mR k) (hζi k (outW (c k) (ρ k)) sdiff_subset (Set.disjoint_left.2 fun z hz hz' => hz.2 (Metric.ball_subset_closedBall hz'))).symm
  · intro k
    filter_upwards [hσ k, hA] with o h1 h3 hx
    exact (key _ _ (hcb k) _ _ h1.2 h1.1 h3 hx.1 (hball k _ (hFs _) hx.2)).2
  · intro z hz
    obtain ⟨r, hr, hrD, hr'⟩ := hcov z hz
    refine ⟨r, hr, hrD, ?_⟩
    filter_upwards [ae_all_iff.2 hσ, hA] with o h1 h2 hoM
    obtain ⟨k, hk1, hk2⟩ := hr' _ (hFs o)
    obtain ⟨h8, h9⟩ := key _ _ (hcb k) o _ (h1 k).2.symm h2 (h1 k).1 hoM (hball k _ (hFs _) hk1)
    refine ⟨k, ⟨h8, ?_⟩, hk2⟩
    show dist (c k) (Fs (sel k (seen (c k) (ρ k) o)) (q k)) + ρ k < (1 - ‖q k‖) * ‖deriv (Fs (sel k (seen (c k) (ρ k) o))) (q k)‖ / 4
    rw [h9 (hqD k), h9.deriv dWin.isOpen (hqD k)]; exact hk1

end CriticalFK.P475
