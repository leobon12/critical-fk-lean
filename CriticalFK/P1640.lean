import CriticalFK.P1640Good
import CriticalFK.P1640Length
import CriticalFK.P1160Law
import CriticalFK.P1599Plan

/-! P1640: `P1599.Gap4`. From the sizes 1, 2, ... to all sizes, with lengths bounded below. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P1640
open I01 P1599 P557

/-- The whole size used for size P. -/
def base (P : ℝ) : ℝ := ((max 1 ⌊P⌋₊ : ℕ) : ℝ)

theorem base_pos (P : ℝ) : 0 < base P := by unfold base; positivity

theorem base_ratio {l : Filter ℕ} {P : ℕ → ℝ} (h : Tendsto P l atTop) : Ratio l P (fun j => base (P j)) := by
  have hb : ∀ᶠ j in l, base (P j) ≤ P j ∧ P j ≤ base (P j) + 1 := by
    filter_upwards [h.eventually_ge_atTop 1] with j hj
    have h1 : 1 ≤ ⌊P j⌋₊ := (Nat.one_le_floor_iff _).2 hj
    unfold base
    rw [max_eq_right h1]
    exact ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one _).le⟩
  have h2 : Tendsto (fun j => base (P j)) l atTop :=
    tendsto_atTop_mono' l (hb.mono fun j hj => by linarith [hj.2]) (tendsto_atTop_add_const_right l (-1) h)
  have h3 : Tendsto (fun j => 1 + (base (P j))⁻¹) l (𝓝 1) := by simpa using (tendsto_inv_atTop_zero.comp h2).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (hb.mono fun j hj => ?_) (hb.mono fun j hj => ?_)
  · exact (one_le_div (base_pos _)).2 hj.1
  · rw [div_le_iff₀ (base_pos _), add_mul, inv_mul_cancel₀ (base_pos _).ne', one_mul]; exact hj.2

/-- The laws for all sizes. -/
def allLaw (J : ℝ → Measure FullStage) (P : ℝ) : Measure FullStage := mixLaw (density P (base P)) (J (base P))

/-- Along some subsequence the stages are kept with probability close to one. -/
theorem keep_along (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}
    (hy : IsRawChartExtraction y) {P : ℕ → ℝ} (hP : ∀ j, 0 < P j) (hPl : Tendsto P atTop atTop) (hr : Ratio atTop P y.primary.scale) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun j => keep (P (s j)) (y.primary.scale (s j))) atTop (𝓝 1) := by
  obtain ⟨s, hs, Y, mY, p, hsc, hp, hf, -, hl⟩ := P1160.free_exists h1 h3 P hP hPl
  refine ⟨s, hs, ?_⟩
  have hy' : ∀ j, 0 < y.primary.scale j ∧ Measurable (y.primary.finite j) ∧ y.primary.law.map (y.primary.finite j) = pairLaw (y.primary.scale j) := finite_law hy
  have S1 : Settling y.primary.law (fun j => y.primary.scale (s j)) (fun j => y.primary.finite (s j)) := by
    refine ⟨P1599.prob hy, fun j => (hy' (s j)).2, ?_⟩
    filter_upwards [ripe_ae h1 h3 hy.1.1] with ω hω
    exact ⟨_, hω.base.len, hω.base.blue.comp hs.tendsto_atTop⟩
  have S2 : Settling p.law (fun j => P (s j)) p.finite := by
    refine ⟨hp, fun j => ⟨(hf j).1, by rw [(hf j).2, hsc]; rfl⟩, ?_⟩
    filter_upwards [hl] with ω hω
    have hpos : 0 < (p.limit ω).perimeter [] := (hω.2 []).root
    refine ⟨_, hpos, ?_⟩
    cases hv : (p.limit ω).tree [] with
    | inl u =>
      exfalso
      simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv] at hpos
    | inr v =>
      have := P1153.blue_limit (p := p) (ω := ω) (by rw [hsc]; exact hPl.comp hs.tendsto_atTop) hv (hω.1 [])
      rw [hsc] at this
      exact this
  exact keep_tendsto S1 S2 (fun j => hP _) (fun j => (hy' _).1) (hr.comp hs.tendsto_atTop)

/-- A subsequence with the first N places kept along which the refusals are summable. -/
theorem summable_along {q : ℕ → ℝ≥0∞} (h : ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun j => q (s j)) atTop (𝓝 1)) (N : ℕ) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ j < N, t j = j) ∧ ∑' j, (1 - q (t j)) ≠ ⊤ := by
  obtain ⟨s, hs, h⟩ := h
  have hf : ∀ n : ℕ, ∃ᶠ k in atTop, N ≤ k ∧ 1 - q k ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
    have hpow : (0:ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
    have h2 : Tendsto (fun j => 1 - q (s j)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h (.inl ENNReal.one_ne_top)
    exact hs.tendsto_atTop.frequently ((hs.tendsto_atTop.eventually_ge_atTop N).and (h2.eventually_le_const hpow)).frequently
  obtain ⟨φ, hφ, h4⟩ := extraction_forall_of_frequently hf
  refine ⟨fun j => if j < N then j else φ j, strictMono_nat_of_lt_succ fun j => ?_, fun j hj => ite_eq_left hj, ?_⟩
  · by_cases a : j + 1 < N
    · simp only [a, show j < N by omega, ite_true]; omega
    · by_cases b : j < N
      · simp only [a, b, ite_true, ite_false]; exact b.trans_le (h4 (j+1)).1
      · simp only [a, b, ite_false]; exact hφ (Nat.lt_succ_self j)
  · have hle : ∀ j, 1 - q (if j < N then j else φ j) ≤ (if j < N then 1 else 0) + (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
      by_cases b : j < N
      · simp only [b, ite_true]; exact tsub_le_self.trans le_self_add
      · simp only [b, ite_false, zero_add]; exact (h4 j).2
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_add]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [tsum_eq_sum (s := Finset.range N) fun j hj => by simp [Finset.mem_range] at hj; simp [hj]]
      exact ENNReal.sum_ne_top.2 fun j _ => by split_ifs <;> simp
    · rw [ENNReal.tsum_geometric]; simp

theorem supply_all (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hm : I01.MosaicLimitsExist)
    {Λ : Measure SurfaceInput} {J : ℝ → Measure FullStage} (hJ : Supply Λ J wholeSizes) : Supply Λ (allLaw J) univ := by
  intro P N hP hPl
  have hR := base_ratio hPl
  have hnl : Tendsto (fun j => base (P j)) atTop atTop := by
    have h2 := ((ratio_symm hR).pos_mul_atTop one_pos hPl)
    exact h2.congr fun j => by field_simp [(hP j).1.ne']
  obtain ⟨Ω, mΩ, sΩ, y, r, hr, h0, hg, hsc, hl⟩ := hJ (fun j => base (P j)) N (fun j => ⟨base_pos _, _, rfl⟩) hnl
  have hy := hg.raw
  have hPr : Ratio atTop (P ∘ r) y.primary.scale := by rw [hsc]; exact hR.comp hr.tendsto_atTop
  obtain ⟨t, ht, ht0, hsum⟩ := summable_along (q := fun j => keep ((P ∘ r) j) (y.primary.scale j))
    (keep_along h1 h3 hy (fun j => (hP _).1) (hPl.comp hr.tendsto_atTop) hPr) N
  have hg' := hg.restrict ht
  have hP' : ∀ j, 0 < (P ∘ r ∘ t) j := fun j => (hP _).1
  have hsc' : ∀ j, (y.restrict t).primary.scale j = base (P (r (t j))) := fun j => by
    change y.primary.scale (t j) = _; rw [hsc]; rfl
  refine ⟨Ω × Room Ω, inferInstance, inferInstance, renew (y.restrict t) (P ∘ r ∘ t), r ∘ t, hr.comp ht, fun j hj => ?_,
    renew_good hg'.raw hP' h1 h3 hm hg' (hPr.comp ht.tendsto_atTop) hsum, rfl, fun j => ?_⟩
  · rw [Function.comp_apply, ht0 j hj, h0 j hj]
  · refine (stage_law hg'.raw (fun _ => density_measurable _ _) (mean_one hg'.raw hP') j).trans ?_
    have e : (y.restrict t).primary.law.map (stageRead (y.restrict t) j) = J (base (P (r (t j)))) := hl (t j)
    rw [e, hsc']; rfl

/-- One bound for finitely many sizes. -/
theorem one_bound {p : ℕ → ℝ → Prop} (hp : ∀ n c c', 0 < c → c ≤ c' → p n c' → p n c) (h : ∀ n, ∃ c, 0 < c ∧ p n c) (K : ℕ) :
    ∃ c, 0 < c ∧ ∀ n ≤ K, p n c := by
  induction K with
  | zero => obtain ⟨c, a, b⟩ := h 0; exact ⟨c, a, fun n hn => by rwa [Nat.le_zero.1 hn]⟩
  | succ K ih =>
    obtain ⟨c, a, b⟩ := h (K+1)
    obtain ⟨c', a', b'⟩ := ih
    refine ⟨min c c', lt_min a a', fun n hn => ?_⟩
    rcases Nat.le_succ_iff.1 hn with h | h
    · exact hp _ _ _ (lt_min a a') (min_le_right _ _) (b' n h)
    · exact h ▸ hp _ _ _ (lt_min a a') (min_le_left _ _) b

theorem lengths_all {Λ : Measure SurfaceInput} {J : ℝ → Measure FullStage} (hJ : Supply Λ J wholeSizes) : LengthsBelow (allLaw J) := by
  intro η M hη
  have key : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ P, ((n+1 : ℕ):ℝ) ≤ P → P ≤ 2 * ((n+1 : ℕ):ℝ) →
      (mixLaw (density P ((n+1 : ℕ):ℝ)) (J ((n+1 : ℕ):ℝ))).map chartOf {s | stageEL s ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal η := fun n => by
    obtain ⟨Ω, mΩ, sΩ, y, r, hr, h0, hg, hsc, hl⟩ := hJ (fun j => ((n + 1 + j : ℕ) : ℝ)) 1 (fun j => ⟨by positivity, _, rfl⟩)
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j (n+1)) tendsto_id))
    have e0 : r 0 = 0 := h0 0 one_pos
    have e1 : y.primary.scale 0 = ((n+1 : ℕ):ℝ) := by rw [hsc]; simp [e0]
    have e2 : y.primary.law.map (stageRead y 0) = J ((n+1 : ℕ):ℝ) := by rw [hl 0, e0]
    have := length_near hg.raw 0 hη
    rwa [e1, e2] at this
  obtain ⟨c, hc, h⟩ := one_bound (fun n c c' _ hcc h P a b =>
    (measure_mono fun s hs => le_trans hs (ENNReal.ofReal_le_ofReal hcc)).trans (h P a b)) key ⌊M⌋₊
  refine ⟨c, hc, fun P hP => ?_⟩
  have hf : 1 ≤ ⌊P⌋₊ := (Nat.one_le_floor_iff _).2 hP.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hf
  have eb : base P = ((n+1 : ℕ):ℝ) := by unfold base; rw [max_eq_right hf, hn]
  have b1 : ((n+1 : ℕ):ℝ) ≤ P := by rw [← hn]; exact Nat.floor_le (by linarith [hP.1])
  have b2 : P ≤ 2 * ((n+1 : ℕ):ℝ) := by
    have a1 : P < (⌊P⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one P
    have a2 : (1:ℝ) ≤ ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [hn] at a1; linarith
  have := h n (by have := Nat.floor_le_floor hP.2; omega) P b1 b2
  rw [allLaw, eb]; exact this

/-- **`P1599.Gap4`: from the whole sizes to all sizes.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hm : I01.MosaicLimitsExist) : CriticalFK.P1599.Gap4 :=
  fun _ J hJ => ⟨allLaw J, supply_all h1 h3 hm hJ, lengths_all hJ⟩

end CriticalFK.P1640

#print axioms CriticalFK.P1640.Gap4_of
