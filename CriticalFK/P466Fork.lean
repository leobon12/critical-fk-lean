import CriticalFK.P466Raw
import CriticalFK.P466Hit

/-! P466: **`S44.Q13_fork`** from `Q13_target` and `Q13_restart` (and the almost sure properties of `crit`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open CriticalFK.S05 CriticalFK.S44
open CriticalFK.S07 hiding signedExploration

/-- What is used of one path. -/
structure Half (x y y' : ℂ) (g : Geometry) : Prop where
  gen : P106.Gen g
  far : Tendsto (parentTrace (geometricMarks x y) g) atTop (𝓝 y)
  miss : ∀ s, parentTrace (geometricMarks x y) g s ≠ y'
  lt : ∀ j a b, g.excursion j = some (a, b) → a < b
  inner : ∀ j a b, g.excursion j = some (a, b) → ∀ t ∈ Icc a b, ‖parentTrace (geometricMarks x y) g t‖ < 1
  gap : ∀ t, ZeroGap g t ↔ ¬ InTour g t

/-- The point of the line over a point of the circle. -/
theorem mi_real {x m v : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (h : v ≠ x * m ^ 2) : (P110.Mi x m v).im = 0 := by
  have hc : ∀ {z : ℂ}, ‖z‖ = 1 → (starRingEnd ℂ) z = z⁻¹ := fun {z} hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have x0 := P110.ne_zero_of_norm hx
  have m0 := P110.ne_zero_of_norm hm
  have v0 := P110.ne_zero_of_norm hv
  have h1 : v - x * m ^ 2 ≠ 0 := sub_ne_zero.2 h
  have h2 : v⁻¹ - x⁻¹ * m⁻¹ ^ 2 ≠ 0 := by
    intro k; refine h1 ?_
    have : v⁻¹ = (x * m ^ 2)⁻¹ := by rw [mul_inv, ← inv_pow]; exact sub_eq_zero.1 k
    exact sub_eq_zero.2 (inv_injective this)
  refine Complex.conj_eq_iff_im.1 ?_
  unfold P110.Mi
  rw [map_div₀, map_mul, map_sub, map_sub, map_mul, map_pow, hc hx, hc hm, hc hv, div_eq_div_iff h2 h1]
  field_simp
  ring

section
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X Y Y' : Ω → ℂ} {c : ℝ}

theorem ae_half (h1 : CritMap_exists) (hc : Fair c) (h2 : Q13_loops) (h3 : Q13_trunk) (hX : Measurable X) (hY : Measurable Y)
    (hY' : Measurable Y') (hg : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω) ∧ GoodMarks (X ω) (Y' ω) ∧ Y ω ≠ Y' ω) :
    ∀ᵐ w ∂ν.prod (levelLaw c), Half (X w.1) (Y w.1) (Y' w.1) (geo c (X w.1) (Y w.1) w.2) := by
  have hg1 : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω) := hg.mono fun _ h => h.1
  let p : Ω → ℂ := fun ω => P110.Mi (X ω) (P101.mid (X ω) (Y ω)) (Y' ω)
  have hp : Measurable p := by
    have h4 : Measurable fun ω => P101.mid (X ω) (Y ω) := by
      have h := hX.prodMk hY
      have h2 := P101.measurable_mid.comp h
      exact h2
    show Measurable fun ω => P110.Mi (X ω) (P101.mid (X ω) (Y ω)) (Y' ω)
    unfold P110.Mi
    fun_prop
  have hv : ∀ {x y y' : ℂ}, GoodMarks x y → y ≠ y' → y' ≠ x * P101.mid x y ^ 2 := fun {x y y'} h hne => by
    rw [P101.mid_sq h.1 h.2.1]; exact hne.symm
  have a1 := ae_field' (ν := ν) hc hX hY hg1 (R := fun k => IsTour k (crit k)) (crit_spec h1).2.2
  have a2 := ae_field' (ν := ν) hc hX hY hg1 (tour_im h1 h2)
  have a3 := ae_field (ν := ν) hc hX hY hg1 (R := fun ω k => ∀ t, (crit k).full t ≠ p ω) (measurable_miss hp) (by
    filter_upwards [hg] with ω hω
    refine ae_miss h1 h2 h3 (mi_real hω.1.1 (P101.mid_norm _ _) hω.2.1.2.1 (hv hω.1 hω.2.2)) ?_
    show _ * _ / _ ≠ (0 : ℂ)
    exact div_ne_zero (mul_ne_zero (P110.ne_zero_of_norm (P101.mid_norm _ _)) (sub_ne_zero.2 hω.2.1.2.2)) (sub_ne_zero.2 (hv hω.1 hω.2.2)))
  have a4 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (X w.1) (Y w.1) ∧ GoodMarks (X w.1) (Y' w.1) ∧ Y w.1 ≠ Y' w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hg
  filter_upwards [a1, a2, a3, a4] with w b1 b2 b3 b4
  have e : geo c (X w.1) (Y w.1) w.2 = crit (chordField c (X w.1) (Y w.1) w.2) := geometry_eq _ _ _ _ b4.1
  rw [e]
  have hd : P112.Marks (geometricMarks (X w.1) (Y w.1)) := b4.1
  have hG := b1.fine.gen
  have hi := P101.mid_im b4.1.1 b4.1.2.1 b4.1.2.2
  have hm := P101.mid_norm (X w.1) (Y w.1)
  refine ⟨hG, ?_, ?_, fun j a b hj => ?_, fun j a b hj t ht => ?_, b1.zeroGap_iff⟩
  · have h5 : Tendsto (crit (chordField c (X w.1) (Y w.1) w.2)).full atTop (Bornology.cobounded ℂ) := by
      have h6 : Tendsto (crit (chordField c (X w.1) (Y w.1) w.2)).full atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 b1.far
      have h7 : comap pt (𝓝 pole) = Bornology.cobounded ℂ := by
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
        exact OnePoint.comap_coe_nhds_infty
      rw [h7] at h6
      exact h6
    exact ((P114.ma_infty hd).comp h5).congr fun s => (P114.ma_trace hd hG.tame s).symm
  · intro s hs
    rw [P112.trace_eq hd hG.tame] at hs
    refine b3 s (P110.mo_inj b4.1.1 hm hi (hG.tame.2 s) (le_of_eq (mi_real b4.1.1 hm b4.2.1.2.1 (hv b4.1 b4.2.2)).symm) ?_)
    exact hs.trans (P110.mo_mi b4.1.1 hm hi (hv b4.1 b4.2.2)).symm
  · obtain ⟨n, -, hn⟩ := b1.tours j a b hj; exact hn.lt
  · rw [P112.trace_eq hd hG.tame]
    exact P110.mo_lt b4.1.1 hm hi (b2 j a b hj t ht)

end

/-- The deterministic fork holds almost surely. -/
theorem ae_fork (h1 : CritMap_exists) (h2 : Q13_loops) (h3 : Q13_trunk) (h4 : Q13_target) (c : ℝ) (hc : Fair c)
    (ν : Measure (ℂ × ℂ × ℂ)) (hν : TwoTargets ν) : ∀ᵐ w ∂ν.prod (levelLaw c),
      Fork w.1.1 w.1.2.1 w.1.2.2 (geo c w.1.1 w.1.2.1 w.2) (geo c w.1.1 w.1.2.2 w.2) := by
  have := hν.1
  have a1 := ae_half (ν := ν) (X := fun e => e.1) (Y := fun e => e.2.1) (Y' := fun e => e.2.2) h1 hc h2 h3 measurable_fst
    measurable_snd.fst measurable_snd.snd hν.2
  have a2 := ae_half (ν := ν) (X := fun e => e.1) (Y := fun e => e.2.2) (Y' := fun e => e.2.1) h1 hc h2 h3 measurable_fst
    measurable_snd.snd measurable_snd.fst (hν.2.mono fun _ h => ⟨h.2.1, h.1, h.2.2.symm⟩)
  have a3 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks w.1.1 w.1.2.1 ∧ GoodMarks w.1.1 w.1.2.2 ∧ w.1.2.1 ≠ w.1.2.2 :=
    Measure.quasiMeasurePreserving_fst.ae hν.2
  filter_upwards [a1, a2, a3, h4 c ν hν] with w b1 b2 b3 b4
  exact ⟨b3.1, b3.2.1, b3.2.2, b1.gen, b2.gen, b1.far, b2.far, b1.miss, b2.miss, b1.lt, b2.lt, b1.inner, b2.inner, b1.gap, b2.gap, b4⟩

/-- At its time of separation the second path is free. -/
theorem Fork.side {x y y' : ℂ} {g g' : Geometry} (F : Fork x y y' g g') :
    (∃ t, parentTrace (geometricMarks x y') g' t ∈ arc x y' y) ∧ ZeroGap g' (sep x y' y g') ∧ ¬ StartsTour g' (sep x y' y g') := by
  obtain ⟨t, h⟩ := F.same
  have e := F.same_time h
  obtain ⟨φ, ht, h'⟩ := runs_of_same h
  have h1 : parentTrace (geometricMarks x y') g' t ∈ arc x y' y := by
    rw [← ht, h'.2.2.2 _ le_rfl, arc_comm]; exact F.sep_mem
  have ho := off_circle F.lt' F.inner' (arc_norm F.good.1 h1)
  exact ⟨⟨t, h1⟩, by rw [← e]; exact ⟨(F.gap' _).2 ho.1, ho.2.1⟩⟩

theorem loc_eq {x y : ℂ} (hm : GoodMarks x y) {F : SignedRecord} (ht : P103.Tame F.geometry) :
    loc x y F = parentTrace (geometricMarks x y) F.geometry :=
  funext fun s => (P112.trace_eq (d := geometricMarks x y) hm ht s).symm

/-- **`S44.Q13_fork`.** -/
theorem Q13_fork_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_loops) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_transport) (h5 : CriticalFK.S44.Q13_target) (h6 : CriticalFK.S44.Q13_restart) :
    CriticalFK.S44.Q13_fork := by
  intro c ν hν
  have := hν.1
  have hF := ae_fork h1 h2 h3 h5 c (h4.2.1 c) ν hν
  let X : ℂ × ℂ × ℂ → ℂ := fun e => e.1
  let Y : ℂ × ℂ × ℂ → ℂ := fun e => e.2.1
  let Y' : ℂ × ℂ × ℂ → ℂ := fun e => e.2.2
  have hloc : ∀ᵐ w ∂ν.prod (levelLaw c),
      loc (X w.1) (Y' w.1) (signedExploration c (X w.1) (Y' w.1) w.2) =
        parentTrace (geometricMarks (X w.1) (Y' w.1)) (geo c (X w.1) (Y' w.1) w.2) :=
    hF.mono fun w F => loc_eq F.good' F.tame'
  have hhit : ∀ᵐ w ∂ν.prod (levelLaw c),
      hit (X w.1) (Y' w.1) (Y w.1) (signedExploration c (X w.1) (Y' w.1) w.2) =
        Fork.sep (X w.1) (Y' w.1) (Y w.1) (geo c (X w.1) (Y' w.1) w.2) := by
    filter_upwards [hF, hloc] with w F e
    rw [hit_eq (by rw [e]; exact F.cont') (by rw [e]; exact F.side.1), e]; rfl
  have hstop : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y' ω) ∧ AEStop c (X ω) (Y' ω) (hit (X ω) (Y' ω) (Y ω)) := by
    filter_upwards [hν.2, Measure.ae_ae_of_ae_prod hF, Measure.ae_ae_of_ae_prod hloc] with ω hω a1 a2
    refine ⟨hω.2.1, stop_hit c _ _ _ ?_⟩
    filter_upwards [a1, a2] with J F e
    rw [e]; exact ⟨F.cont', F.side.1⟩
  have hR := h6.1 c (ℂ × ℂ × ℂ) inferInstance ν X Y' (fun ω F => hit (X ω) (Y' ω) (Y ω) F) hν.1 measurable_fst measurable_snd.snd
    (measurable_hit measurable_fst measurable_snd.snd measurable_snd.fst) hstop (by
      filter_upwards [hF, hhit] with w F e
      show Free _ _
      rw [e]; exact F.side.2)
  filter_upwards [hF, hhit, hR] with w F e R
  obtain ⟨n, ch, r1, r2, r3, r4, r5, r6⟩ := F.fork
  refine ⟨n, ch, r1, r2, r3, _, r4, ?_⟩
  rw [r5, r6]
  have R' : Continues c w.2 w.1.1 w.1.2.2 (geo c w.1.1 w.1.2.2 w.2) (hit (X w.1) (Y' w.1) (Y w.1) (signedExploration c (X w.1) (Y' w.1) w.2))
    (restChart w.1.1 w.1.2.2 (geo c w.1.1 w.1.2.2 w.2) (hit (X w.1) (Y' w.1) (Y w.1) (signedExploration c (X w.1) (Y' w.1) w.2)))
    (restTip w.1.1 w.1.2.2 (geo c w.1.1 w.1.2.2 w.2) (hit (X w.1) (Y' w.1) (Y w.1) (signedExploration c (X w.1) (Y' w.1) w.2)))
    (restEnd w.1.1 w.1.2.2 (geo c w.1.1 w.1.2.2 w.2) (hit (X w.1) (Y' w.1) (Y w.1) (signedExploration c (X w.1) (Y' w.1) w.2))) := R
  rw [e] at R'
  exact R'

end CriticalFK.P466
