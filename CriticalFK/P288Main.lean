import CriticalFK.P288Prob
import CriticalFK.P288Weak
import CriticalFK.P163Lift
import CriticalFK.S41StatementsFirst

/-! P288, 22: **Q5, convergence of the trunk** with all its pieces and their marks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo S41
open IGBlueprint.Lib.N7_2Fin (crv)

instance : Nonempty Sm := ⟨⟨fun _ => 0, continuous_const⟩⟩

/-- Contractions of the half-plane which converge on a dense set converge locally uniformly. -/
theorem loc_unif {Φn : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ} (hn : ∀ᶠ n in atTop, DifferentiableOn ℂ (Φn n) QuantumZipper.H ∧ MapsTo (Φn n) QuantumZipper.H QuantumZipper.H)
    (h : DifferentiableOn ℂ Φ QuantumZipper.H ∧ MapsTo Φ QuantumZipper.H QuantumZipper.H)
    (hl : ∀ j, Tendsto (fun n => toH (Φn n (denseSeq UpperHalfPlane j))) atTop (𝓝 (toH (Φ (denseSeq UpperHalfPlane j))))) :
    TendstoLocallyUniformlyOn Φn Φ atTop QuantumZipper.H := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let x' : UpperHalfPlane := ⟨x, hx⟩
  have hin : Tendsto (fun y : ℂ => toH y) (𝓝[QuantumZipper.H] x) (𝓝 x') := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.nhds_eq_comap, tendsto_comap_iff]
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (toH_coe hy).symm
  have h1 : Tendsto (fun y : ℕ × ℂ => toH (Φn y.1 y.2)) (atTop ×ˢ 𝓝[QuantumZipper.H] x) (𝓝 (toH (Φ x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := (denseRange_denseSeq UpperHalfPlane).exists_mem_open Metric.isOpen_ball ⟨x', Metric.mem_ball_self (show 0 < ε / 4 by positivity)⟩
    have h2 := hn.and ((hl j).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)))
    have h3 := (hin.eventually (Metric.ball_mem_nhds x' (show 0 < ε / 4 by positivity))).and self_mem_nhdsWithin
    filter_upwards [h2.prod_mk h3] with y hy
    obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4, d5⟩ := hy
    have e1 := pick d1 d2 (u := toH y.2) (v := denseSeq UpperHalfPlane j)
    have e2 := pick h.1 h.2 (u := denseSeq UpperHalfPlane j) (v := x')
    rw [toH_coe (show 0 < y.2.im from d5)] at e1
    have hj' : dist (denseSeq UpperHalfPlane j) x' < ε / 4 := hj
    have d3' : dist (toH (Φn y.1 (denseSeq UpperHalfPlane j))) (toH (Φ (denseSeq UpperHalfPlane j))) < ε / 4 := d3
    have d4' : dist (toH y.2) x' < ε / 4 := d4
    have t1 := dist_triangle_right (toH y.2) (denseSeq UpperHalfPlane j) x'
    have t2 := dist_triangle4 (toH (Φn y.1 y.2)) (toH (Φn y.1 (denseSeq UpperHalfPlane j))) (toH (Φ (denseSeq UpperHalfPlane j))) (toH (Φ x))
    change dist (toH (Φ (denseSeq UpperHalfPlane j))) (toH (Φ x)) ≤ _ at e2
    linarith
  have h2 : Tendsto (fun y : ℕ × ℂ => Φn y.1 y.2) (atTop ×ˢ 𝓝[QuantumZipper.H] x) (𝓝 (Φ x)) := by
    have h3 := (UpperHalfPlane.continuous_coe.tendsto _).comp h1
    rw [toH_coe (h.2 hx)] at h3
    refine h3.congr' ?_
    filter_upwards [hn.prod_mk (self_mem_nhdsWithin (s := QuantumZipper.H) (a := x))] with y hy
    exact toH_coe (hy.1.2 hy.2)
  have h3 : Tendsto (fun y : ℕ × ℂ => Φ y.2) (atTop ×ˢ 𝓝[QuantumZipper.H] x) (𝓝 (Φ x)) := (h.1.continuousOn x hx).tendsto.comp tendsto_snd
  have h4 := h3.prodMk_nhds h2
  exact h4.mono_right (nhds_le_uniformity _)

theorem sign_inj {s s' : Side} (h : |s.sign - s'.sign| < 1) : s = s' := by
  cases s <;> cases s' <;> first | rfl | (exfalso; norm_num [Side.sign] at h)

/-- The points and the positions which are tested. -/
abbrev Ix := {q : ℚ × ℚ // 0 < q.2} × ℕ

/-- All observables of a path. -/
def Ob (f : Sm) (i : Ix) : UpperHalfPlane × ℝ := obs (sg f) (qq i.1.1) (denseSeq UpperHalfPlane i.2)

/-- **The deterministic end**: convergence of all observables gives the convergence of the pieces. -/
theorem pieces {ρn : ℕ → ℝ} {ρ : ℝ} {fn : ℕ → Sm} {f : Sm} (hn : ∀ n, Ok (ρn n) (fn n)) (h : Ok ρ f) (hl : ∀ i, Tendsto (fun n => Ob (fn n) i) atTop (𝓝 (Ob f i)))
    (q : ℚ × ℚ) (hq : 0 < q.2) : ∃ s F, MarkedAt (crv f) ⟨q.1, q.2⟩ s F ∧ ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, MarkedAt (crv (fn n)) ⟨q.1, q.2⟩ s (G n)) ∧
      TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H := by
  have hP := pk_spec (h.pt q hq)
  have hPn := fun n => pk_spec ((hn n).pt q hq)
  obtain ⟨F, hF, hF'⟩ := hP.marked h.eqs.toReg
  choose G hG hG' using fun n => (hPn n).marked (hn n).eqs.toReg
  rw [h.path] at hF
  have hs : ∀ᶠ n in atTop, (pk (sg (fn n)) (qq q)).1.side = (pk (sg f) (qq q)).1.side := by
    have h1 : Tendsto (fun n => (pk (sg (fn n)) (qq q)).1.side.sign) atTop (𝓝 (pk (sg f) (qq q)).1.side.sign) :=
      (continuous_snd.tendsto _).comp (hl (⟨q, hq⟩, 0))
    filter_upwards [h1.eventually (Metric.ball_mem_nhds _ one_pos)] with n h2
    exact sign_inj h2
  refine ⟨_, F, hF, G, hs.mono fun n h1 => ?_, ?_⟩
  · have h2 := hG n
    rw [(hn n).path, h1] at h2
    exact h2
  · have e : localCoord F = fun w' => localCoord (pk (sg f) (qq q)).1.chart ((‖(pk (sg f) (qq q)).2‖ : ℂ) * w') := funext hF'
    have en : (fun n => localCoord (G n)) = fun n w' => localCoord (pk (sg (fn n)) (qq q)).1.chart ((‖(pk (sg (fn n)) (qq q)).2‖ : ℂ) * w') := funext fun n => funext (hG' n)
    rw [e, en]
    exact loc_unif (.of_forall fun n => (hPn n).norm_map) hP.norm_map fun j => (continuous_fst.tendsto _).comp (hl (⟨q, hq⟩, j))

theorem trunk_eq {γ : ℝ} (h3 : 3 < γ ^ 2) (h4 : γ ^ 2 ≤ 4) : trunkLaw γ = (law (γ ^ 2) ((γ ^ 2 - 6) / 2)).map crv := by
  rw [← chordal_eq ⟨by linarith, h4⟩ (by linarith)]
  have e : chainWeight γ - 2 = (γ ^ 2 - 6) / 2 := by unfold chainWeight; ring
  show chordal (γ ^ 2) (.adjacent (chainWeight γ - 2) (chainWeight γ - 2)) = _
  rw [e]

/-- **Convergence for the parameters `κ_n → 4`.** -/
theorem conv {kn : ℕ → ℝ} (hk : ∀ n, 3 < kn n ∧ kn n ≤ 4) (hkl : Tendsto kn atTop (𝓝 4)) :
    PieceConvergence (fun n => (law (kn n) ((kn n - 6) / 2)).map crv) ((law 4 ((4 - 6) / 2)).map crv) := by
  let μ : ℕ → Measure Sm := fun n => law (kn n) ((kn n - 6) / 2)
  let ν : Measure Sm := law 4 ((4 - 6) / 2)
  have ho : ∀ n, ordinary (kn n) := fun n => ⟨by linarith [(hk n).1], (hk n).2⟩
  have hr : ∀ n, -2 < (kn n - 6) / 2 := fun n => by linarith [(hk n).1]
  have ho4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  have hr4 : (-2 : ℝ) < (4 - 6) / 2 := by norm_num
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n => law_prob (ho n) (hr n)
  have hν : IsProbabilityMeasure ν := law_prob ho4 hr4
  have mn : ∀ n, Measurable fun x : (ℕ → Sm) × Sm => x.1 n := fun n => (measurable_pi_apply n).comp measurable_fst
  have okall : ∀ Q : Measure ((ℕ → Sm) × Sm), (∀ n, Q.map (fun x => x.1 n) = μ n) → Q.map Prod.snd = ν →
      ∀ᵐ x ∂Q, (∀ n, Ok ((kn n - 6) / 2) (x.1 n)) ∧ Ok ((4 - 6) / 2) x.2 := fun Q h1 h2 =>
    (ae_all_iff.2 fun n => ae_of_ae_map (mn n).aemeasurable (by rw [h1]; exact ae_ok (ho n) (hr n))).and
      (ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact ae_ok ho4 hr4))
  -- the first coupling: the Brownian motions converge
  have hw : S03.WeakLimit (fun n => (μ n).map (bb (kn n) ((kn n - 6) / 2))) (ν.map (bb 4 ((4 - 6) / 2))) := by
    have e : ∀ n, (μ n).map (bb (kn n) ((kn n - 6) / 2)) = ν.map (bb 4 ((4 - 6) / 2)) := fun n => bb_law (ho n) (hr n) ho4 hr4
    refine ⟨fun n => inferInstance, inferInstance, fun φ => ?_⟩
    simp only [e]
    exact tendsto_const_nhds
  obtain ⟨Q, hQ, hQn, hQ', hQc⟩ := P163.couple_observations μ ν (fun n => bb (kn n) ((kn n - 6) / 2)) (bb 4 ((4 - 6) / 2)) (fun n => meas_bb _ _) (meas_bb _ _) hw
  have hL : ∀ᵐ x ∂Q, Lim x.1 x.2 := by
    filter_upwards [hQc, okall Q hQn hQ'] with x h1 h2
    exact ⟨fun T ε hε => W_unif hk hkl h2.1 h2.2 h1 T hε, fun σ t => gap_lim hk hkl h2.1 h2.2 h1 σ t⟩
  -- measurable versions of the observables
  have an : ∀ n (i : Ix), AEMeasurable (fun f => Ob f i) (μ n) := fun n i => aem_obs (hk n).1 (hk n).2 rfl i.1.2 _
  have a4 : ∀ i : Ix, AEMeasurable (fun f => Ob f i) ν := fun i => aem_obs (by norm_num) le_rfl rfl i.1.2 _
  let On : ℕ → Sm → Ix → UpperHalfPlane × ℝ := fun n f i => (an n i).mk _ f
  let O4 : Sm → Ix → UpperHalfPlane × ℝ := fun f i => (a4 i).mk _ f
  have mOn : ∀ n, Measurable (On n) := fun n => Measurable.of_eval fun i => (an n i).measurable_mk
  have mO4 : Measurable O4 := Measurable.of_eval fun i => (a4 i).measurable_mk
  have eqall : ∀ Q : Measure ((ℕ → Sm) × Sm), (∀ n, Q.map (fun x => x.1 n) = μ n) → Q.map Prod.snd = ν →
      ∀ᵐ x ∂Q, (∀ n i, Ob (x.1 n) i = On n (x.1 n) i) ∧ ∀ i, Ob x.2 i = O4 x.2 i := fun Q h1 h2 =>
    (ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_of_ae_map (mn n).aemeasurable (by rw [h1]; exact (an n i).ae_eq_mk)).and
      (ae_all_iff.2 fun i => ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact (a4 i).ae_eq_mk))
  have hw2 : S03.WeakLimit (fun n => (μ n).map (On n)) (ν.map O4) := by
    refine ⟨fun n => inferInstance, inferInstance, fun φ => ?_⟩
    have h1 := weak_of_prob (Q := Q) (Fn := fun n i x => On n (x.1 n) i) (F := fun i x => O4 x.2 i) (fun n i => (measurable_pi_apply i).comp ((mOn n).comp (mn n)))
      (fun i η hη ε hε => by
        filter_upwards [obs_prob hk hQn hQ' hL i.1.2 (denseSeq UpperHalfPlane i.2) hη hε] with n h2
        refine le_trans (measure_mono_ae ?_) h2
        filter_upwards [eqall Q hQn hQ'] with x hx h3
        have h4 : η < dist (On n (x.1 n) i) (O4 x.2 i) := h3
        rw [← hx.1 n i, ← hx.2 i] at h4
        exact h4) φ
    have e1 : ∀ n, ∫ y, φ y ∂(μ n).map (On n) = ∫ x, φ (On n (x.1 n)) ∂Q := fun n => by
      rw [← hQn n, integral_map (mOn n).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
      have hm : Measurable fun y => φ (On n y) := φ.continuous.measurable.comp (mOn n)
      exact integral_map (mn n).aemeasurable hm.aestronglyMeasurable
    have e2 : ∫ y, φ y ∂ν.map O4 = ∫ x, φ (O4 x.2) ∂Q := by
      rw [← hQ', integral_map mO4.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
      have hm : Measurable fun y => φ (O4 y) := φ.continuous.measurable.comp mO4
      exact integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable
    simp only [e1, e2]
    exact h1
  -- the second coupling: all observables converge
  obtain ⟨R, hR, hRn, hR', hRc⟩ := P163.couple_observations μ ν On O4 mOn mO4 hw2
  refine ⟨(ℕ → Sm) × Sm, inferInstance, R, fun n x => crv (x.1 n), fun x => crv x.2, hR, fun n => ⟨(N7_2Fin.measurable_crv.comp (mn n)).aemeasurable, ?_⟩,
    ⟨(N7_2Fin.measurable_crv.comp measurable_snd).aemeasurable, ?_⟩, ?_⟩
  · show R.map (fun x => crv (x.1 n)) = (μ n).map crv
    rw [← hRn n, Measure.map_map N7_2Fin.measurable_crv (mn n)]; rfl
  · show R.map (fun x => crv x.2) = ν.map crv
    rw [← hR', Measure.map_map N7_2Fin.measurable_crv measurable_snd]; rfl
  · filter_upwards [hRc, okall R hRn hR', eqall R hRn hR'] with x h1 h2 h3 q hq
    refine pieces h2.1 h2.2 (fun i => ?_) q hq
    simp only [h3.1, h3.2]
    exact (tendsto_pi_nhds.1 h1) i

/-- **Q5, convergence of the trunk.** No hypothesis is used. -/
theorem Q5_curves_of : S41.Q5_curves := by
  intro γ hγ hl
  have h3 : ∀ n, 3 < γ n ^ 2 ∧ γ n ^ 2 ≤ 4 := fun n => by
    obtain ⟨h1, h2⟩ := hγ n
    have h0 : 0 < γ n := (Real.sqrt_nonneg 3).trans_lt h1
    exact ⟨(Real.sqrt_lt' h0).1 h1, by nlinarith⟩
  have hk : Tendsto (fun n => γ n ^ 2) atTop (𝓝 4) := by
    have := hl.pow 2
    rwa [show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have e : (fun n => trunkLaw (γ n)) = fun n => (law (γ n ^ 2) ((γ n ^ 2 - 6) / 2)).map crv := funext fun n => trunk_eq (h3 n).1 (h3 n).2
  have e4 : trunkLaw 2 = (law 4 ((4 - 6) / 2)).map crv := by
    have := trunk_eq (γ := 2) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  rw [e, e4]
  exact conv h3 hk

end CriticalFK.P288
