import CriticalFK.P155Parts

/-! P155, part 17b: the rule for a random conformal map which does not change when the field of the disk is changed inside a
compact part of its image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06 CriticalFK.P126

variable {E : Type} [MeasurableSpace E]

theorem std_sample [StandardBorelSpace E] : StandardBorelSpace ((StripNoise × I) × E) := by
  have h : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have b : StandardBorelSpace TwoSided := inferInstance
  have c : StandardBorelSpace (TwoSided × HField) := StandardBorelSpace.prod
  have d : StandardBorelSpace ((TwoSided × HField) × I) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod
theorem std_seen [StandardBorelSpace E] (W : Window) : StandardBorelSpace ((TwoSided × (I × E)) × Fld W) := by
  have h : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have b : StandardBorelSpace TwoSided := inferInstance
  have c : StandardBorelSpace (I × E) := StandardBorelSpace.prod
  have d : StandardBorelSpace (TwoSided × (I × E)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- The conclusion for all samples of the noise, for a map which is conformal and measurable everywhere. -/
theorem master_noise (hNP : NormalizedProxy proxy) (hV : LocalVersion localProxy) {s : ℝ} (hs : 0 < s) [StandardBorelSpace E] [Nonempty E] {η : Measure E}
    [IsProbabilityMeasure η] {Fs : (StripNoise × I) × E → ℂ → ℂ} (hFs : ∀ o, Conf (Fs o) dWin quantumStrip)
    (mFs : ∀ z ∈ points dWin, Measurable fun o => Fs o z) {M' A' : Set ((StripNoise × I) × E)} (mM : MeasurableSet M')
    (hA : ∀ᵐ o ∂(stripNoiseLaw.prod (volume : Measure I)).prod η, o ∈ A')
    (key : ∀ c ρ, Metric.closedBall c ρ ⊆ points quantumStrip → ∀ o o', seen c ρ o = seen c ρ o' → o ∈ A' → o' ∈ A' → o ∈ M' →
      Metric.closedBall c ρ ⊆ Fs o '' points dWin → o' ∈ M' ∧ EqOn (Fs o') (Fs o) (points dWin)) :
    ∀ᵐ o ∂(stripNoiseLaw.prod (volume : Measure I)).prod η, o ∈ M' →
      InteriorMetric (points dWin) (localProxy dWin (chg 2 dWin (Fs o) (S04.diskField 2 s o.1.1))) ∧
        Goal 2 dWin quantumStrip (chg 2 dWin (Fs o) (S04.diskField 2 s o.1.1)) (S04.diskField 2 s o.1.1) (Fs o) := by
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
  have lH : P.map H = stripNoiseLaw.map (S04.diskField 2 s) := by
    have e : H = S04.diskField 2 s ∘ Prod.fst ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (meas_field hs) (measurable_fst.comp measurable_fst), ← Measure.map_map measurable_fst measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have mG : Measurable fun o : Om => chg 2 dWin (Fs o) (H o) := (S05M6.measurable_chg_family 2 hFs mFs).comp (mH.prodMk measurable_id)
  let Ek : ∀ k, Set ((TwoSided × (I × E)) × Fld (outW (c k) (ρ k))) := fun k =>
    {x | sel k x ∈ M'} ∩ {x | dist (c k) (Fs (sel k x) (q k)) + ρ k < (1 - ‖q k‖) * ‖deriv (Fs (sel k x)) (q k)‖ / 4}
  have mEk : ∀ k, MeasurableSet (Ek k) := fun k => by
    refine ((mσ k) mM).inter (measurableSet_lt ?_ ?_)
    · exact (measurable_const.dist ((mFs _ (hqD k)).comp (mσ k))).add_const _
    · exact (((S05M6.measurable_deriv (fun o => (hFs o).diff) mFs (hqD k)).comp (mσ k)).norm.const_mul _).div_const _
  have hsub : ∀ k, points (ballW (c k) (ρ k / 2)) ⊆ points quantumStrip := fun k =>
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by have := hρ k; linarith))).trans (hcb k)
  refine transfer (P := P) hNP hV (D := dWin) (S := quantumStrip) P127.conn_disk (γ := 2) mH (by rw [lH]; exact loc_field hs)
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

theorem master (hNP : NormalizedProxy proxy) (hV : LocalVersion localProxy) {s : ℝ} (hs : 0 < s) [StandardBorelSpace E] {η : Measure E}
    [IsProbabilityMeasure η] {F : S05.D × E → ℂ → ℂ} {N A : Set (S05.D × E)} (mN : NullMeasurableSet N ((S05.K 2 s).prod η))
    (mF : ∀ z ∈ points dWin, AEMeasurable (fun w => F w z) (((S05.K 2 s).prod η).restrict N)) (hF : ∀ w ∈ N, Conf (F w) dWin dWin)
    (hA : ∀ᵐ w ∂(S05.K 2 s).prod η, w ∈ A) (hI : Inert F N A) :
    ∀ᵐ w ∂(S05.K 2 s).prod η, w ∈ N → InteriorMetric (points dWin) (localProxy dWin (chg 2 dWin (F w) (unitField 2 w.1.1))) ∧
      Goal 2 dWin dWin (chg 2 dWin (F w) (unitField 2 w.1.1)) (unitField 2 w.1.1) (F w) := by
  classical
  obtain ⟨lab, mlab, hlab⟩ := root_rep hs
  obtain ⟨M, mM, hMN, hNM, mFM⟩ := borel_version mN mF hF
  let m : (StripNoise × I) × E → S05.D × E := rooted s lab
  let P : Measure ((StripNoise × I) × E) := (stripNoiseLaw.prod (volume : Measure I)).prod η
  have mm₀ : Measurable fun p : StripNoise × I => (stOf s p.1, lab (stOf s p.1).2.2 p.2) :=
    ((meas_stOf hs).comp measurable_fst).prodMk (mlab.comp (((meas_stOf hs).comp measurable_fst).snd.snd.prodMk measurable_snd))
  have mm : Measurable m := (mm₀.comp measurable_fst).prodMk measurable_snd
  have hP : P.map m = (S05.K 2 s).prod η := by
    have pk : IsProbabilityMeasure (S05.K 2 s) := by rw [← hlab]; exact (Measure.isProbabilityMeasure_map_iff mm₀.aemeasurable).2 inferInstance
    have := Measure.map_prod_map (stripNoiseLaw.prod (volume : Measure I)) η mm₀ measurable_id
    rw [Measure.map_id, hlab] at this
    exact this.symm
  have neE : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact IsProbabilityMeasure.ne_zero η (Measure.eq_zero_of_isEmpty η)
  -- the maps, for all samples
  let Fh : (StripNoise × I) × E → ℂ → ℂ := fun o => if m o ∈ M then F (m o) else id
  have eFh : ∀ o, m o ∈ M → Fh o = F (m o) := fun o h => ite_eq_left h
  have hFh : ∀ o, Conf (Fh o) dWin dWin := fun o => by
    by_cases h : m o ∈ M
    · rw [eFh o h]; exact hF _ (hMN h)
    · have e : Fh o = id := ite_eq_right h
      rw [e]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  have mFh : ∀ z ∈ points dWin, Measurable fun o => Fh o z := fun z hz => by
    have e : (fun o => Fh o z) = (fun w => M.indicator (fun w => F w z) w + Mᶜ.indicator (fun _ => id z) w) ∘ m := by
      funext o
      by_cases h : m o ∈ M <;> simp [Fh, h]
    rw [e]; exact (mFM id z hz).comp mm
  have mtoS : Measurable toS := by unfold toS uncayley; exact Complex.measurable_log.comp (by fun_prop)
  have hG₀ : ∀ᵐ o ∂P, o ∈ {o | m o ∈ A ∧ (m o ∈ N → m o ∈ M)} := by
    have := hA.and hNM
    rw [← hP] at this
    exact ae_of_ae_map mm.aemeasurable this
  have T := master_noise hNP hV hs (η := η) (Fs := fun o => toS ∘ Fh o) (fun o => conf_toS.comp (hFh o)) (fun z hz => mtoS.comp (mFh z hz))
    (M' := m ⁻¹' M) (mm mM) hG₀ fun c ρ hcb o o' h h1 h2 h3 h4 => by
      have h3' : m o ∈ M := h3
      simp only [eFh o h3'] at h4 ⊢
      obtain ⟨h6, h7⟩ := seen_swap hF hI hcb h h1.1 (hMN h3') h4
      have h8 : m o' ∈ M := h2.2 h6
      refine ⟨h8, ?_⟩
      rw [eFh o' h8]
      exact fun z hz => congrArg toS (h7 hz)
  have mH : Measurable fun o : (StripNoise × I) × E => S04.diskField 2 s o.1.1 := (meas_field hs).comp measurable_fst.fst
  have B : ∀ᵐ o ∂P, Goal 2 dWin quantumStrip (chg 2 dWin toS (S04.diskField 2 s o.1.1)) (S04.diskField 2 s o.1.1) toS := by
    have h1 : ∀ᵐ p ∂stripNoiseLaw, Goal 2 dWin quantumStrip (chg 2 dWin toS (S04.diskField 2 s p)) (S04.diskField 2 s p) toS :=
      ae_of_ae_map (meas_field hs).aemeasurable (fixed_map hNP hV conf_toS 2 (loc_field hs))
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)
  rw [← hP]
  have sbF : ∀ W : Window, StandardBorelSpace (Fld W) := fun W => LQGMetric.standardBorelSpace_distOn W
  have sbH : StandardBorelSpace HField := sbF hWin
  have sbO : StandardBorelSpace ((StripNoise × I) × E) := std_sample
  have sbD : StandardBorelSpace (S05.D × E) := by
    have a1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
    have a2 : StandardBorelSpace StripField := sbF _
    exact inferInstanceAs (StandardBorelSpace (((StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ) × E))
  refine S34J1.ae_map' mm ?_
  filter_upwards [T, B, hG₀] with o h1 h2 h3 hoN
  have hM' : m o ∈ M := h3.2 hoN
  obtain ⟨h4, h5⟩ := h1 hM'
  have eG : chg 2 dWin (toS ∘ F (m o)) (S04.diskField 2 s o.1.1) = chg 2 dWin (F (m o)) (unitField 2 (m o).1.1) := by
    show _ = chg 2 dWin (F (m o)) (chg 2 dWin toS (S04.diskField 2 s o.1.1))
    rw [chg_comp 2 conf_toS (hF _ hoN)]
  simp only [eFh o hM'] at h4 h5
  rw [eG] at h4 h5
  exact ⟨h4, goal_disk (hF _ hoN) h5 h2⟩

end CriticalFK.P155
