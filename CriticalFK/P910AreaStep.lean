import CriticalFK.P910Area
import CriticalFK.P910Consistent

/-! P910: convergence of all areas along one subsequence, from the branch principle and the exact law of the disks. The upper
half is an argument with outer measures: events of the finite fan are never assumed to be measurable. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

/-- If `Y` is finally at least `t` where `α > t`, and `t ≤ Y n` is not more likely than `α > t`, then `t ≤ Y n` where `α ≤ t` is unlikely. -/
theorem upper_half {W : Type} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q] {α : W → ℝ} (hα : Measurable α)
    {Y : ℕ → W → ℝ} {H : ℕ → W → Prop} (t : ℝ) (h1 : ∀ᵐ v ∂Q, ∀ᶠ n in atTop, H n v)
    (h2 : ∀ᵐ v ∂Q, t < α v → ∀ᶠ n in atTop, t ≤ Y n v)
    (h3 : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n in atTop, Q {v | H n v ∧ t ≤ Y n v} ≤ Q {v | t < α v} + η) :
    Tendsto (fun n => Q {v | (∀ m ≥ n, H m v ∧ (t < α v → t ≤ Y m v)) ∧ t ≤ Y n v ∧ α v ≤ t}) atTop (𝓝 0) := by
  let G : ℕ → Set W := fun n => {v | ∀ m ≥ n, H m v ∧ (t < α v → t ≤ Y m v)}
  let E : Set W := {v | t < α v}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hα
  have hm : Monotone fun n => G n ∩ E := fun n m hnm v hv => ⟨fun l hl => hv.1 l (hnm.trans hl), hv.2⟩
  have hU : Q (⋃ n, G n ∩ E) = Q E := by
    refine measure_congr ?_
    filter_upwards [h1, h2] with v a1 a2
    refine propext ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hv
      exact hn.2
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (a1.and (a2 hv))
      exact mem_iUnion.2 ⟨N, fun m hm => ⟨(hN m hm).1, fun _ => (hN m hm).2⟩, hv⟩
  have h4 := tendsto_measure_iUnion_atTop (μ := Q) hm
  rw [hU] at h4
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  have h5 : ∀ᶠ n in atTop, Q E ≤ Q (G n ∩ E) + η / 2 := by
    by_cases h0 : Q E = 0
    · exact .of_forall fun n => by rw [h0]; exact zero_le
    · have h6 : Q E - η / 2 < Q E := ENNReal.sub_lt_self (measure_ne_top _ _) h0 hη2.ne'
      filter_upwards [h4.eventually (lt_mem_nhds h6)] with n hn
      exact tsub_le_iff_right.1 hn.le
  filter_upwards [h5, h3 _ hη2] with n n1 n2
  let B : Set W := G n ∩ {v | t ≤ Y n v}
  have b1 : Q (G n ∩ E) + Q {v | (∀ m ≥ n, H m v ∧ (t < α v → t ≤ Y m v)) ∧ t ≤ Y n v ∧ α v ≤ t} ≤ Q B := by
    rw [← measure_inter_add_sdiff B hE]
    refine add_le_add (measure_mono fun v hv => ⟨⟨hv.1, (hv.1 n le_rfl).2 hv.2⟩, hv.2⟩) (measure_mono fun v hv => ?_)
    exact ⟨⟨hv.1, hv.2.1⟩, fun h => absurd (show t < α v from h) (not_lt.2 hv.2.2)⟩
  have b2 : Q B ≤ Q (G n ∩ E) + η := by
    calc Q B ≤ Q {v | H n v ∧ t ≤ Y n v} := measure_mono fun v hv => ⟨(hv.1 n le_rfl).1, hv.2⟩
      _ ≤ Q E + η / 2 := n2
      _ ≤ Q (G n ∩ E) + η / 2 + η / 2 := by gcongr
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 (b1.trans b2)

/-- Large areas at the root, at all perimeters and windows. -/
theorem area_all [IsProbabilityMeasure unitLaw] (t : ℝ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ K : ℕ, ∀ k w,
    fanLaw k (hit w [] 0 {l | K ≤ l.1.1 ∧ t ≤ ownArea l.1}) ≤ unitLaw {y | t < y.totalArea} + η := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (root_area t hη)
  refine ⟨K, fun k w => ?_⟩
  by_cases hk : K ≤ k
  · refine (measure_mono ?_).trans (hK k hk)
    rintro x ⟨J, hJ, c, hc, -, -, h1⟩
    change t ≤ ownArea c.disk.filling at h1
    rw [root_filling hc] at h1
    exact h1
  · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
    rintro x ⟨J, hJ, c, hc, -, h1, -⟩ hx
    change K ≤ c.disk.filling.1 at h1
    rw [root_filling hc] at h1
    exact hk (hx ▸ h1)

variable {Ω Z W : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] {T : TreeSpace Ω}

theorem limArea_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Measurable fun z => limArea Φ z a :=
  P483.measurable_totalArea.comp (h.1.2.1.comp (h.2.2.2.2.1 a))

/-- **One generation of areas**, from the generation behind it. -/
theorem area_step (hB : Branching) {Φ : FanSpace T Z} (hΦ : IsFan Φ) (hD : ∀ a, Φ.law.map (fun z => T.disk (Φ.node z a)) = unitLaw)
    (hreg : ∀ᵐ z ∂Φ.law, Regular Φ z) {d : ℕ} {k : ℕ → ℕ} {w : ℕ → Window} {Q : Measure W} {X : ℕ → W → FanInput} {g : W → Z}
    (hk : Tendsto k atTop atTop) (hQ : Joint Φ k Q X g) (hraw : ∀ᵐ v ∂Q, Raw Φ (fun n => X n v) w (g v) (d + 1)) {m : ℕ} (hm : m ≤ d)
    (hnext : ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length = m + 1 → Tendsto (fun n => areaAt (X n v) (w n) a) atTop (𝓝 (limArea Φ (g v) a))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length = m →
      Tendsto (fun n => areaAt (X (s n) v) (w (s n)) a) atTop (𝓝 (limArea Φ (g v) a)) := by
  have := hQ.1
  have hu : IsProbabilityMeasure unitLaw := P660.unit_prob hΦ.1
  have hreg' : ∀ᵐ v ∂Q, Regular Φ (g v) := by
    rw [← hQ.2.2.2.2] at hreg
    exact ae_of_ae_map hQ.2.2.2.1.aemeasurable hreg
  have hper : ∀ᵐ v ∂Q, ∀ n, (X n v).1.1 = k n := ae_all_iff.2 fun n => by
    have h1 := fanLaw_perimeter (k n)
    rw [← hQ.2.2.1 n] at h1
    exact ae_of_ae_map (hQ.2.1 n).aemeasurable h1
  have hlow : ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length = m → ∀ ε > 0, ∀ᶠ n in atTop, limArea Φ (g v) a - ε ≤ areaAt (X n v) (w n) a := by
    filter_upwards [hreg', hraw, hnext] with v v1 v2 v3 a ha
    obtain ⟨A, a1, -, a3⟩ := v2.2.2.2 a (by omega)
    exact lower_node v1 A a1 a3 fun i => v3 _ (by simp [ha])
  let H : List ℕ → ℕ → W → Prop := fun a n v => ∃ J, I01.joinedDisk (X n v).1.2 = some J ∧ ∃ c,
    fanFrom J (X n v).2 (w n) a = some c ∧ Robust J (X n v).2 (w n) a a.length ∧ Nat.sqrt (k n) ≤ c.disk.filling.1
  have hH : ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length = m → ∀ᶠ n in atTop, H a n v := by
    filter_upwards [hreg', hraw, hper] with v v1 v2 v3 a ha
    have hsz := v1.2.2.2.1
    filter_upwards [robust_eventually v2.1 v2.2.1 hsz a (by omega) a.length, size_near v2.2.1 (a := a) (by omega) (half_pos (hsz a)),
      hk.eventually (sqrt_small (half_pos (hsz a))), v2.1.eventually_gt_atTop 0] with n h1 h2 h3 h4
    obtain ⟨J, hJ, c, hc, h5, -⟩ := h2
    have h4' : (0 : ℝ) < k n := by rw [← v3 n]; exact_mod_cast h4
    replace h5 : |(c.disk.filling.1 : ℝ) / k n - Φ.size (g v) a| < Φ.size (g v) a / 2 := by
      rw [← v3 n]; exact h5
    rw [abs_lt] at h5
    have h8 : Φ.size (g v) a / 2 * k n < c.disk.filling.1 := by
      rw [← lt_div_iff₀ h4']; linarith [h5.1]
    exact ⟨J, hJ, c, hc, h1 J hJ, by exact_mod_cast h3.trans h8.le⟩
  have hlaw : ∀ a (t : ℝ), Q {v | t < limArea Φ (g v) a} = unitLaw {y | t < y.totalArea} := by
    intro a t
    have hS : MeasurableSet {y : LoopDisk | t < y.totalArea} := measurableSet_lt measurable_const P483.measurable_totalArea
    have hd : Measurable fun z => T.disk (Φ.node z a) := hΦ.1.2.1.comp (hΦ.2.2.2.2.1 a)
    rw [← hD a, Measure.map_apply hd hS, ← hQ.2.2.2.2, Measure.map_apply hQ.2.2.2.1 (hd hS)]
    rfl
  obtain ⟨s, hs, hbad⟩ := P187.borel_cantelli (Q := Q) (ι := ℚ × {a : List ℕ // a.length = m})
    (B := fun κ n => {v | (∀ l ≥ n, H κ.2.1 l v ∧ ((κ.1 : ℝ) < limArea Φ (g v) κ.2.1 → (κ.1 : ℝ) ≤ areaAt (X l v) (w l) κ.2.1)) ∧
      (κ.1 : ℝ) ≤ areaAt (X n v) (w n) κ.2.1 ∧ limArea Φ (g v) κ.2.1 ≤ κ.1}) (by
      rintro ⟨t, a, ha⟩
      refine upper_half (Q := Q) ((limArea_measurable hΦ a).comp hQ.2.2.2.1) (t : ℝ) (hH.mono fun v hv => hv a ha) ?_ fun η hη => ?_
      · filter_upwards [hlow] with v hv ht
        filter_upwards [hv a ha _ (sub_pos.2 ht)] with n hn
        simpa using hn
      · obtain ⟨K, hK⟩ := area_all (t : ℝ) hη
        filter_upwards [(sqrt_tendsto.comp hk).eventually_ge_atTop K] with n hn
        have h1 : {v | H a n v ∧ (t : ℝ) ≤ areaAt (X n v) (w n) a} ⊆
            X n ⁻¹' hit (w n) a a.length {l | K ≤ l.1.1 ∧ (t : ℝ) ≤ ownArea l.1} := by
          rintro v ⟨⟨J, hJ, c, hc, hr, h2⟩, h3⟩
          rw [areaAt_eq hJ hc] at h3
          exact ⟨J, hJ, c, hc, hr, le_trans hn h2, h3⟩
        refine (measure_mono h1).trans ((Measure.le_map_apply (hQ.2.1 n).aemeasurable _).trans ?_)
        rw [hQ.2.2.1 n]
        refine (hB _ _ hK (k n) (w n) a).trans (le_of_eq ?_)
        exact congrArg (· + η) (hlaw a t).symm)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hbad, hH, hlow] with v v1 v2 v3 a ha
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hs.tendsto_atTop.eventually (v3 a ha _ (half_pos (sub_pos.2 hb)))] with n hn
    linarith
  · obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hb
    have h1 : ∀ᶠ n in atTop, ∀ l ≥ n, H a l v ∧ ((t : ℝ) < limArea Φ (g v) a → (t : ℝ) ≤ areaAt (X l v) (w l) a) := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (v2 a ha)
      exact (eventually_ge_atTop N).mono fun n hn l hl => ⟨hN l (hn.trans hl), fun h => absurd h (not_lt.2 ht1.le)⟩
    filter_upwards [v1 (t, ⟨a, ha⟩), hs.tendsto_atTop.eventually h1] with n n1 n2
    by_contra hc
    exact n1 ⟨n2, ht2.le.trans (not_lt.1 hc), ht1.le⟩

theorem AreaRefine_of (hB : Branching) (hD : DiskLaw) : AreaRefine := by
  intro Ω Z _ _ _ _ T Φ hΦ W _ d k w Q X g hw hQ hraw
  have hreg := FanRegular_of Ω Z T Φ hΦ
  have hreg' : ∀ᵐ v ∂Q, Regular Φ (g v) := by
    have h1 := hreg
    rw [← hQ.2.2.2.2] at h1
    exact ae_of_ae_map hQ.2.2.2.1.aemeasurable h1
  -- downward in the generation
  have key : ∀ j ≤ d + 1, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ v ∂Q, ∀ a : List ℕ, d + 1 - j ≤ a.length → a.length ≤ d + 1 →
      Tendsto (fun n => areaAt (X (s n) v) (w (s n)) a) atTop (𝓝 (limArea Φ (g v) a)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨id, strictMono_id, ?_⟩
      filter_upwards [hraw, hreg'] with v v1 v2 a h1 h2
      exact (area_iff v1.1 v1.2.1 h2 (v2.2.2.2.1 a)).1 (v1.2.2.1 a (by omega)).1
    | succ j ih =>
      intro hj
      obtain ⟨s, hs, h1⟩ := ih (by omega)
      obtain ⟨t, ht, h2⟩ := area_step hB hΦ (hD Ω Z T Φ hΦ) hreg (d := d) (m := d - j) (w := w ∘ s) (hw.1.comp hs.tendsto_atTop)
        (joint_sub hQ s) (hraw.mono fun v hv => raw_sub hv hs) (by omega)
        (h1.mono fun v hv a ha => hv a (by omega) (by omega))
      refine ⟨s ∘ t, hs.comp ht, ?_⟩
      filter_upwards [h1, h2] with v v1 v2 a a1 a2
      by_cases h : a.length = d - j
      · exact v2 a h
      · exact (v1 a (by omega) a2).comp ht.tendsto_atTop
  obtain ⟨s, hs, h1⟩ := key (d + 1) le_rfl
  refine ⟨s, hs, ?_⟩
  filter_upwards [h1, hraw, hreg'] with v v1 v2 v3 a ha
  have h2 := raw_sub v2 hs
  exact (area_iff h2.1 h2.2.1 ha (v3.2.2.2.1 a)).2 (v1 a (by omega) ha)

#print axioms AreaRefine_of
end CriticalFK.P910
