import CriticalFK.P1715
import CriticalFK.P1664Seeds
import CriticalFK.P1160Mass

/-! P590: one named disk of the mixed pair with exactly n+1 edges, as long as the perimeter of the OTHER side
lies in a window: it is dominated by critical disks with fresh numbers, up to a constant. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P590
open I01 S03 S48 P659 P1664 P1715 P564
open P1160 (Window fillings_bound)

/-- `P1160.code_bound` with an event which may depend on both perimeters. -/
theorem code_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ) (s : Bool)
    (A : ℕ × ℕ → Set S08.Filling),
    (n : ℝ≥0∞) * mixedCode P {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Window m (B n) s c ∧ codeDisk c s ∈ A c.1} ≤
      K * mixedCode P {c | codeDisk c s ∈ A c.1} := by
  obtain ⟨K, hK, h⟩ := fillings_bound hm
  refine ⟨K, hK, h.mono fun n hn P s A => ?_⟩
  rw [mixedCode, S09.normalizedFinite, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm K]
  refine mul_le_mul_right ?_ _
  rw [Measure.sum_apply _ .of_discrete, Measure.sum_apply _ .of_discrete, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hp
  · rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm K,
      Measure.map_apply .of_discrete .of_discrete, Measure.map_apply .of_discrete .of_discrete]
    exact mul_le_mul_right (hn s p.1 p.2 (A p)) _
  · simp

/-- The law of a spot in code and tapes. -/
def spotLaw (P : ℝ) (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) (C : S08.Filling) : ℝ≥0∞ :=
  (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) (codeHit s fs sp C)

theorem spotLaw_spread (hF : FanSpots) {P : ℝ} (hP : 0 < P) (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot)
    (hl : ∀ p, (sp p).Legal) : Spread (spotLaw P s fs sp) := by
  have h0 : ∀ p : ℕ × ℕ, ∃ q : ℕ → ℝ≥0∞, ∑' n, q n ≤ 1 ∧ ∀ C : S08.Filling, 0 < C.1 →
      P660.cellLaw p (codeHit s fs sp C) ≤ q C.1 * P480.crit C.1 {C} := by
    intro p
    by_cases hp : 0 < sideOf s p
    · obtain ⟨q, h1, h2⟩ := hF (sideOf s p) hp none (fun _ h => by cases h) (fs p.1) (sp p.1) (hl p.1)
      refine ⟨q, h1, fun C hC => (cell_le s fs sp C p).trans ?_⟩
      rw [ite_eq_left hp]
      exact h2 C hC
    · refine ⟨fun _ => 0, by simp, fun C _ => (cell_le s fs sp C p).trans ?_⟩
      rw [ite_eq_right hp]
      exact zero_le
  choose q hq1 hq2 using h0
  have hν := P660.index_prob hP
  set ν := S09.normalizedFinite (P660.indexLaw P)
  have h1 : ∑' p, ν {p} = 1 := by
    have h := lintegral_countable' (μ := ν) (fun _ : ℕ × ℕ => 1)
    simpa using h.symm
  refine ⟨fun n => ∑' p, ν {p} * q p n, ?_, fun C hC => ?_⟩
  · rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    calc ∑' p, ν {p} * ∑' n, q p n ≤ ∑' p, ν {p} * 1 := by gcongr with p; exact hq1 p
      _ = 1 := by simp [h1]
  · unfold spotLaw
    rw [P660.mixed_eq, Measure.bind_apply (codeHit_measurable s fs sp C) (Measurable.of_discrete).aemeasurable,
      lintegral_countable', ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [mul_comm, mul_assoc]
    gcongr
    exact hq2 p C hC

/-- Exactly n+1 edges and the other side in the window. -/
def Zone (m P : ℝ) (s : Bool) (n : ℕ) : Set PalmSample := {x | x.1 = n ∧ Window m P s (readCode x)}

theorem zone_measurable (m P : ℝ) (s : Bool) (n : ℕ) : MeasurableSet (Zone m P s n) :=
  (P594.measurableSet_size n).inter
    (readCode_measurable (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m P s c})))

theorem zone_tape (m P : ℝ) (s : Bool) (n : ℕ) (x : PalmSample) (u : Seeds) :
    P1302.setTape x u ∈ Zone m P s n ↔ x ∈ Zone m P s n := Iff.rfl

/-- The filling of a named disk inside of the zone. -/
theorem zone_le {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (fs : ℕ → List Rule)
    (sp : ℕ → Spot) (C : S08.Filling), 0 < C.1 → ((n + 1 : ℕ) : ℝ≥0∞) *
      (pairLaw (unitScale n)).restrict (Zone m (unitScale n) s n) {x | ∃ D, palmFound x s fs sp = some D ∧ D.filling = C} ≤
        K * spotLaw (unitScale n) s fs sp C := by
  obtain ⟨K, hK, h⟩ := code_bound hm
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, hB.eventually_ge_atTop 2] with n h1 hB2 s fs sp C hC
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
  set σ : Measure (Bool → Seeds) := Measure.pi fun _ : Bool => seedsLaw with hσ
  rw [Measure.restrict_apply' (zone_measurable _ _ _ _)]
  have hκ : Measurable fun x : PalmSample => (readCode x, tapes hr x) := readCode_measurable.prodMk (tapes_measurable hr)
  let W' : Set (P191.CutCode × (Bool → Seeds)) :=
    {z | z.1.2.2 ∈ volumeConstraint (n+1) z.1.1.1 z.1.1.2 ∧ Window m (B (n+1)) s z.1 ∧ z ∈ codeHit s fs sp C}
  have mW := codeHit_measurable s fs sp C
  have mW' : MeasurableSet W' := (measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2}))).inter
    ((measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m (B (n+1)) s c}))).inter mW)
  have e2 : pairLaw P ({x | ∃ D, palmFound x s fs sp = some D ∧ D.filling = C} ∩ Zone m P s n) ≤
      ((mixedCode P).prod σ) W' := by
    rw [← code_tapes_law hr hP0, Measure.map_apply hκ mW']
    have hbit : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := ae_iff.2 (bit_null P)
    refine measure_mono_ae ?_
    filter_upwards [P1161.code_volume P, hbit, dense_pair hP0, dense_tapes hP0 s] with x hv ht hx hy
    rintro ⟨⟨D, hD, hDC⟩, h5, h6⟩
    have h5' : x.1 = n := h5
    rw [h5'] at hv
    have hp : 0 < (codeDisk (readCode x) s).1 := by
      by_contra h0
      have := zero_side hr ht s (by omega) fs sp hD
      rw [hDC] at this
      omega
    refine ⟨hv, by rw [← hP]; exact h6, hp, ?_⟩
    have h := (P1715.keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp hx hy fs sp C
      ⟨D, hD, hDC⟩
    change ((codeDisk (readCode x) s, tapes hr x s) : FanInput) ∈ fanHit none (fs (palmBlue x)) (sp (palmBlue x)) C at h
    rw [blue_eq hr ht] at h
    exact h
  refine (mul_le_mul_right e2 _).trans ?_
  unfold spotLaw
  rw [Measure.prod_apply_symm mW', Measure.prod_apply_symm mW, ← lintegral_const_mul _ (measurable_measure_prodMk_right mW'),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right mW)]
  exact lintegral_mono fun u => h1 P s fun p => {D | 0 < D.1 ∧ ((D, u s) : FanInput) ∈ fanHit none (fs p.1) (sp p.1) C}

/-- `P1664.part_le` inside of an event which does not read the numbers. -/
theorem part_le (h : SpotBlind) (P : ℝ) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot)
    (hs : ∀ p, (s p).Legal) (T : ℕ → Prop) {A : Set FanInput} (hA : MeasurableSet A) (d : DiskCode)
    {Z : Set PalmSample} (hZ : MeasurableSet Z) (hZ' : ∀ x u, P1302.setTape x u ∈ Z → x ∈ Z) :
    (pairLaw P).restrict Z (part red fs s T A d) ≤
      (pairLaw P).restrict Z {x | palmCode red fs s x = d} * weight T A (codeFilling d) := by
  rw [Measure.restrict_apply' hZ, Measure.restrict_apply' hZ]
  rcases (part red fs s T A d).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀, hc₀, D₀, hD₀, hp₀, hT₀, -⟩
  · rw [h0, empty_inter, measure_empty]; exact zero_le
  obtain ⟨k, ⟨⟨M, a⟩, u₀⟩, t₀⟩ := x₀
  change EmbeddedDisk (ST1.representative M) at D₀
  have hd : d = ⟨k,M,some D₀⟩ := by
    rw [← hc₀]
    exact congrArg (fun o => (⟨k,M,o⟩ : DiskCode)) hD₀
  subst hd
  obtain ⟨hfit, -⟩ := h _ hx₀ red fs s hs D₀ hD₀
  obtain ⟨J, hJ, hJe⟩ := joinedDisk_spec D₀.filling.2 (P481.CapSphere_of D₀.filling hp₀).1
  have hw : weight T A (codeFilling ⟨k,M,some D₀⟩) = seedsLaw {v | ((D₀.filling,v) : FanInput) ∈ A} :=
    ite_eq_left ⟨hp₀, hT₀⟩
  rw [hw]
  have hS : MeasurableSet {v : Seeds | ((D₀.filling,v) : FanInput) ∈ A} := measurable_prodMk_left hA
  have hinj := P1118.diskIndex_injective hfit hJe
  let E : Set PalmSample := {x | (x.2.2.2 = false ∧ palmCode red fs s x = ⟨k,M,some D₀⟩) ∧ x ∈ Z}
  have key := P1302.fresh (P1118.diskIndex D₀ J) hinj P E _ hS
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro x ⟨⟨hx, hc, D, hD, -, -, hA'⟩, hz⟩
    refine ⟨⟨⟨hx, hc⟩, hz⟩, ?_⟩
    clear hz
    obtain ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ := x
    unfold palmCode at hc
    rw [hD] at hc
    simp only [Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [heq_eq_eq, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain rfl := Option.some.inj (eq_of_heq hc)
    have h1 := hA' J hJ
    have h2 : localizedDiskSeeds ((⟨M',a'⟩,u') : FiniteSample k') D J =
        fun q => u' (P1118.diskIndex D J q) :=
      funext fun q => P1118.seeds_index ((⟨M',a'⟩,u') : FiniteSample k') D J q
    change ((D.filling,localizedDiskSeeds ((⟨M',a'⟩,u') : FiniteSample k') D J) : FanInput) ∈ A at h1
    rw [h2] at h1
    exact h1
  · refine mul_le_mul' (measure_mono ?_) (le_of_eq rfl)
    rintro x ⟨u, ⟨⟨hx, hc⟩, hz⟩, hu⟩
    refine ⟨?_, hZ' x u hz⟩
    clear hz
    obtain ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ := x
    have hc' := hc
    unfold palmCode at hc
    simp only [P1302.setTape, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [heq_eq_eq, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    have hf := eq_of_heq hc
    have h1 := (h _ hx red fs s hs D₀ hf).2 hp₀ J hJ u' fun q hq => (hu q hq).symm
    exact congrArg (fun o => (⟨k',M',o⟩ : DiskCode)) h1

/-- A named disk with sizes `T` and inside numbers in `A`. -/
def spotEvent (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (T : ℕ → Prop) (A : Set FanInput) : Set PalmSample :=
  {x | ∃ D, palmFound x red fs s = some D ∧ 0 < D.filling.1 ∧ T D.filling.1 ∧
      ∀ J, joinedDisk D.filling.2 = some J → ((D.filling,localizedDiskSeeds x.2.1 D J) : FanInput) ∈ A}

theorem spot_sum (h2 : SpotBlind) (P : ℝ) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot)
    (hs : ∀ p, (s p).Legal) (T : ℕ → Prop) {A : Set FanInput} (hA : MeasurableSet A)
    {Z : Set PalmSample} (hZ : MeasurableSet Z) (hZ' : ∀ x u, P1302.setTape x u ∈ Z → x ∈ Z) :
    (pairLaw P).restrict Z (spotEvent red fs s T A) ≤
      ∑' C, (pairLaw P).restrict Z {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C} * weight T A C := by
  set μ := (pairLaw P).restrict Z with hμ
  have hm := palmCode_measurable red fs s
  have hcover : spotEvent red fs s T A ⊆ {x | ¬ x.2.2.2 = false} ∪ ⋃ d, part red fs s T A d := by
    intro x hx
    by_cases hb : x.2.2.2 = false
    · exact Or.inr (mem_iUnion.2 ⟨_, hb, rfl, hx⟩)
    · exact Or.inl hb
  have hfm : Measurable fun x => codeFilling (palmCode red fs s x) :=
    (measurable_of_countable codeFilling).comp hm
  have hb : μ {x | ¬ x.2.2.2 = false} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (bit_null P).le) zero_le
  calc _ ≤ 0 + ∑' d, μ (part red fs s T A d) := by
        refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
        rw [hb]
        gcongr
        exact measure_iUnion_le _
    _ ≤ ∑' d, μ.map (palmCode red fs s) {d} * weight T A (codeFilling d) := by
        rw [zero_add]
        refine ENNReal.tsum_le_tsum fun d => (part_le h2 P red fs s hs T hA d hZ hZ').trans (le_of_eq ?_)
        rw [Measure.map_apply hm (measurableSet_singleton _)]
        rfl
    _ = ∫⁻ x, weight T A (codeFilling (palmCode red fs s x)) ∂μ := by
        rw [← lintegral_map (f := fun d => weight T A (codeFilling d)) (measurable_of_countable _) hm,
          lintegral_countable']
        exact tsum_congr fun d => mul_comm _ _
    _ = ∑' C, μ {x | codeFilling (palmCode red fs s x) = C} * weight T A C := by
        rw [← lintegral_map (f := weight T A) (measurable_of_countable _) hfm, lintegral_countable']
        refine tsum_congr fun C => ?_
        rw [Measure.map_apply hfm (measurableSet_singleton _), mul_comm]
        rfl
    _ ≤ ∑' C, μ {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C} * weight T A C := by
        refine ENNReal.tsum_le_tsum fun C => ?_
        by_cases hC : 0 < C.1
        · refine mul_le_mul' (measure_mono fun x hx => ?_) le_rfl
          change codeFilling ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ = C at hx
          unfold codeFilling at hx
          cases hf : palmFound x red fs s with
          | none =>
            rw [hf] at hx
            rw [← hx] at hC
            exact absurd hC (lt_irrefl 0)
          | some D =>
            rw [hf] at hx
            exact ⟨D, hf, hx⟩
        · have : weight T A C = 0 := ite_eq_right fun h => hC h.1
          simp [this]

theorem size_inv : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, pairLaw (unitScale n) (P594.sizeSet n) ≠ 0 ∧
    pairLaw (unitScale n) (P594.sizeSet n) ≠ ⊤ ∧
    (pairLaw (unitScale n) (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  refine ⟨C, hC, h'.mono fun n h2 => ?_⟩
  have p1 : IsProbabilityMeasure (pairLaw (unitScale n)) :=
    pairLaw_probability P660.ring_law (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hz : pairLaw (unitScale n) (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw _ (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw (unitScale n)) (P594.sizeSet n)
  refine ⟨hz, ht, ?_⟩
  calc (pairLaw (unitScale n) (P594.sizeSet n))⁻¹ = 1 * (pairLaw (unitScale n) (P594.sizeSet n))⁻¹ := (one_mul _).symm
    _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) (P594.sizeSet n) * (pairLaw (unitScale n) (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]

/-- **One spot, exactly n+1 edges.** -/
theorem exact_spot (hF : FanSpots) (h2 : SpotBlind) {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot), (∀ p, (s p).Legal) → ∀ (T : ℕ → Prop) (A : Set FanInput),
      MeasurableSet A → ∀ t : ℝ≥0∞, (∀ n, T n → fanLaw n A ≤ t) →
        exactPalmLaw n (unitScale n) (spotEvent red fs s T A ∩ {x | Window m (unitScale n) red (readCode x)}) ≤ K * t := by
  obtain ⟨K, hK, h⟩ := zone_le hm
  obtain ⟨C, hC, h'⟩ := size_inv
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  filter_upwards [h, h'] with n h3 ⟨hz, ht, h4⟩ red fs s hs T A hA t hAt
  have hP0 : 0 < unitScale n := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  have e : spotEvent red fs s T A ∩ {x | Window m (unitScale n) red (readCode x)} ∩ P594.sizeSet n =
      spotEvent red fs s T A ∩ Zone m (unitScale n) red n := by
    ext x; exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [e, ← Measure.restrict_apply' (zone_measurable _ _ _ _)]
  have e1 := spot_sum h2 (unitScale n) red fs s hs T hA (zone_measurable m (unitScale n) red n) fun x u h => h
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ∑' D, (pairLaw (unitScale n)).restrict (Zone m (unitScale n) red n)
          {x | ∃ E, palmFound x red fs s = some E ∧ E.filling = D} * weight T A D := mul_le_mul' h4 e1
    _ = C * ∑' D, ((n + 1 : ℕ) : ℝ≥0∞) * (pairLaw (unitScale n)).restrict (Zone m (unitScale n) red n)
          {x | ∃ E, palmFound x red fs s = some E ∧ E.filling = D} * weight T A D := by
        rw [mul_assoc, ← ENNReal.tsum_mul_left]
        simp only [mul_assoc]
    _ ≤ C * ∑' D, K * (spotLaw (unitScale n) red fs s D * weight T A D) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun D => ?_) _
        rw [← mul_assoc K]
        by_cases hD : 0 < D.1
        · exact mul_le_mul_left (h3 red fs s D hD) _
        · have : weight T A D = 0 := ite_eq_right fun h => hD h.1
          simp [this]
    _ ≤ C * (K * t) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact spread_sum (spotLaw_spread hF hP0 red fs s hs) hA hAt
    _ = _ := (mul_assoc _ _ _).symm

end CriticalFK.P590
