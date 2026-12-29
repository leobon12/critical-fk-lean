import CriticalFK.P1259Start
import CriticalFK.P494Inputs
import CriticalFK.P360Central
import CriticalFK.P191OneSide
import CriticalFK.P502Finite
import CriticalFK.P508Placement

/-! P1259: the averaged cut laws against two critical disks, on a window of perimeters. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01 S03

/-- The base weights of a window are bounded (from the ring Riemann sum with a trivial readout). -/
theorem weights_bounded {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ W : ℝ, 0 < W ∧ ∀ᶠ n in atTop,
    ∑' p : ℕ × ℕ, (if scaleWindow a b n p.1 then ENNReal.ofReal (S09.basePairWeight n p.1 p.2)
      else 0) ≤ ENNReal.ofReal W := by
  have h := P494.base_sum Unit (fun _ _ _ => Measure.dirac ()) (fun _ => Measure.dirac ())
    (fun _ _ _ => inferInstance) (fun _ _ => inferInstance) measurable_const
    (fun k l s _ _ _ => ⟨fun _ => inferInstance, inferInstance, fun f _ _ => tendsto_const_nhds⟩)
    a b ha hab
  have h1 := P360.mass_tendsto h
  set R := (S09.perimeterMixture a b fun _ => Measure.dirac ()).real (univ : Set Unit)
  have hR : 0 ≤ R := measureReal_nonneg
  refine ⟨R + 1, by linarith, ?_⟩
  filter_upwards [h1.eventually_lt_const (lt_add_one R)] with n hn
  have := h.1 n
  have e : ∑' p : ℕ × ℕ, (if scaleWindow a b n p.1 then
      ENNReal.ofReal (S09.basePairWeight n p.1 p.2) else 0) =
      S09.baseMixture a b (fun _ _ _ => Measure.dirac ()) n (univ : Set Unit) := by
    rw [ENNReal.tsum_prod', S09.baseMixture, Measure.sum_apply _ .univ]
    refine tsum_congr fun k => ?_
    rw [Measure.sum_apply _ .univ]
    refine tsum_congr fun l => ?_
    split_ifs <;> simp
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hn.le

/-- The word is integrated out. -/
theorem ring_integral (n k l : ℕ) (H : Disk k × Disk l → ℝ≥0∞) :
    ∫⁻ q, H q.2 ∂(ringFillings k l).restrict {q | q.2 ∈ volumeConstraint n k l} =
      ∫⁻ D, H D ∂constrainedPair n k l := by
  have h1 : IsProbabilityMeasure (ringWordLaw k l) := (P505.ring_law.2.2.2 k l).1
  have h2 : IsProbabilityMeasure (independentDisks k l) := (P505.ring_law.2.2.2 k l).2.1
  have e : (ringFillings k l).map Prod.snd = independentDisks k l := by
    rw [ringFillings, Measure.map_snd_prod, measure_univ, one_smul]
  rw [constrainedPair, ← e, Measure.restrict_map measurable_snd .of_discrete,
    lintegral_map .of_discrete measurable_snd]
  rfl

theorem bad_integral (Q : ℕ → Prop) (M k : ℕ) :
    ∫⁻ D, bad Q M ⟨k, D⟩ ∂criticalDisk k = diskLaw k {x | M < codeCount Q (diskCode x.1 x.2)} := by
  have h : MeasurableSet {x : Disk k × (ℕ → Bool) | M < codeCount Q (diskCode x.1 x.2)} :=
    P504.code_measurable P503.DiskEncoding_of k (MeasurableSet.of_discrete (s := {d | M < codeCount Q d}))
  rw [diskLaw, Measure.prod_apply h]
  rfl

/-- **Transfer.** In a window the bad cuts have intensity at most `W C ε`. -/
theorem cut_transfer (hL : S19.L10_7) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ (Q : ℕ → Prop) (M : ℕ) (j : Bool) (ε : ℝ≥0∞),
      (∀ p, S19.PerimeterWindow a b n p →
        diskLaw p {x | M < codeCount Q (diskCode x.1 x.2)} ≤ ε) →
      ∫⁻ c, badCut Q M a b n j c ∂P191.fillingIntensity n ≤ ENNReal.ofReal R * ε := by
  obtain ⟨C, hC, h1⟩ := hL.1 a b ha hab
  obtain ⟨W, hW, h2⟩ := weights_bounded ha hab
  refine ⟨W * C, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 Q M j ε hε
  rw [P191.fillingIntensity, lintegral_sum_measure, ENNReal.ofReal_mul hW.le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_left h2 _)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  obtain ⟨k, l⟩ := p
  by_cases hw : S19.PerimeterWindow a b n k ∧ S19.PerimeterWindow a b n l
  swap
  · have : ∀ q : RingWord k l × (Disk k × Disk l), badCut Q M a b n j ⟨(k,l), q⟩ = 0 :=
      fun q => ite_eq_right hw
    split_ifs
    all_goals first
      | (rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete]; simp [this])
      | simp
  have hB : 0 < S03.B n := by
    have h3 : (0 : ℝ) < k := by exact_mod_cast hw.1.1
    rcases (B_nonneg n).lt_or_eq with h | h
    · exact h
    · have := hw.1.2.2; rw [← h] at this; linarith
  have hs : scaleWindow a b n k := ⟨(le_div_iff₀ hB).2 hw.1.2.1, (div_le_iff₀ hB).2 hw.1.2.2⟩
  rw [ite_eq_left (show 0 < (k,l).1 + (k,l).2 from Nat.add_pos_left hw.1.1 _), ite_eq_left hs,
    lintegral_smul_measure, lintegral_map .of_discrete .of_discrete, smul_eq_mul]
  have e : ∀ q : RingWord k l × (Disk k × Disk l), badCut Q M a b n j ⟨(k,l), q⟩ =
      (fun D : Disk k × Disk l => bad Q M (if j then ⟨k, D.1⟩ else ⟨l, D.2⟩)) q.2 :=
    fun q => ite_eq_left hw
  simp_rw [e]
  have e' := ring_integral n k l
    (fun D : Disk k × Disk l => bad Q M (if j then ⟨k, D.1⟩ else ⟨l, D.2⟩))
  rw [e', P191.prefactor_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm (n : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  obtain ⟨h3, h4⟩ := h1 k l hw.1 hw.2
  cases j
  · refine (h4 (fun D => bad Q M ⟨l, D⟩) .of_discrete).trans ?_
    rw [bad_integral]; exact mul_le_mul_right (hε l hw.2) _
  · refine (h3 (fun D => bad Q M ⟨k, D⟩) .of_discrete).trans ?_
    rw [bad_integral]; exact mul_le_mul_right (hε k hw.1) _

/-- The root codes of the repaired recursion. -/
def rootCount (Q : ℕ → Prop) {n : ℕ} (j : Bool) (c : ST1.F (ST4.size n)) (u : Seeds) : ℕ :=
  codeCount Q (diskCode (side j (loopOf c (startOf c u))).2 (tape j u))

theorem startOf_measurable {n : ℕ} (c : ST1.F (ST4.size n)) : Measurable[_, ⊤] (startOf c) := by
  let _ : MeasurableSpace (ST1.Flag (ST4.size n)) := ⊤
  unfold startOf
  split_ifs with h
  · exact (measurable_of_countable (fun i : ℕ => (centralFlags c (Nat.find h)).getD i
      (ST1.root _,false))).comp (((measurable_pi_apply _).mul_const _).nat_floor)
  · exact measurable_const

theorem rootCount_measurable (Q : ℕ → Prop) (M : ℕ) {n : ℕ} (j : Bool) :
    MeasurableSet {x : FiniteSample n | M < rootCount Q j x.1.1 x.2} := by
  have hc : Measurable (fun s : ST1.Sample (ST4.size n) => s.1) :=
    P508.measurable_sigma fun _ => measurable_const
  have hs : MeasurableSet {p : ST1.F (ST4.size n) × Seeds | M < rootCount Q j p.1 p.2} := by
    have hf : Measurable (fun p : ST1.F (ST4.size n) × Seeds => (M < rootCount Q j p.1 p.2 : Prop)) := by
      apply measurable_from_prod_countable_right
      intro c
      refine measurable_to_prop ?_
      let _ : MeasurableSpace (ST1.Flag (ST4.size n)) := ⊤
      have e : (fun u : Seeds => (M < rootCount Q j c u : Prop)) ⁻¹' {True} =
          ⋃ t : ST1.Flag (ST4.size n), startOf c ⁻¹' {t} ∩
            tape j ⁻¹' {τ | M < codeCount Q (diskCode (side j (loopOf c t)).2 τ)} := by
        ext u; simp [rootCount]
      rw [e]
      refine MeasurableSet.iUnion fun t => ((startOf_measurable c) trivial).inter ?_
      exact (measurable_pi_iff.2 fun i => P659.coin_measurable.comp
        (measurable_pi_apply (5,[0, if j then 0 else 1],i)) : Measurable (tape j))
        (bad_measurable Q M _)
    exact hf.setOf
  exact ((hc.comp measurable_fst).prodMk measurable_snd) hs

theorem window_measurable {n : ℕ} (P : ST1.F (ST4.size n) → Prop) :
    MeasurableSet {s : ST1.Sample (ST4.size n) | P s.1} :=
  (P508.measurable_sigma (fun _ => measurable_const) :
    Measurable (fun s : ST1.Sample (ST4.size n) => s.1)) (MeasurableSet.of_discrete (s := {c | P c}))

/-- One root of the actual sample, on the event of a central loop in the window `m`. -/
theorem root_bound (Q : ℕ → Prop) (M : ℕ) {n : ℕ} (j : Bool) (m : ℕ) :
    finiteLaw n {x | centralFlags x.1.1 m ≠ [] ∧ M < rootCount Q j x.1.1 x.2} ≤
      ∫⁻ c, badCut Q M (1 / (m+1 : ℝ)) (m+1) (n+1) j c ∂P191.fillingIntensity (n+1) := by
  have := P502.seedsLaw_probability
  have hS : MeasurableSet {x : FiniteSample n | centralFlags x.1.1 m ≠ [] ∧
      M < rootCount Q j x.1.1 x.2} :=
    (measurable_fst (window_measurable fun c => centralFlags c m ≠ [])).inter
      (rootCount_measurable Q M j)
  rw [finiteLaw, Measure.prod_apply hS]
  have hi := P191.cut_intensity (n := ST4.size n) P505.ring_law
  change _ ≤ ∫⁻ c, _ ∂P191.fillingIntensity (ST4.size n)
  rw [← hi, Measure.lintegral_bind
    (P191.measurable_class fun c => ∑ L, P191.cutLaw c L).aemeasurable
    Measurable.of_discrete.aemeasurable]
  refine lintegral_mono fun y => ?_
  rw [lintegral_finsetSum_measure]
  by_cases hm : centralFlags y.1 m ≠ []
  · exact (measure_mono fun u hu => hu.2).trans (start_bound Q M j y.1 m hm)
  · have : Prod.mk y ⁻¹' {x : FiniteSample n | centralFlags x.1.1 m ≠ [] ∧
        M < rootCount Q j x.1.1 x.2} = ∅ := by
      ext u; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact fun h => hm h.1
    rw [this, measure_empty]; exact zero_le

/-- Band at most `K` gives the perimeter level. -/
theorem level_of_band {w : ℝ} (hw : 0 ≤ w) {K p : ℕ} (hp : 0 < p)
    (h : ⌊Real.log (w / p)⌋₊ ≤ K) : w * Real.exp (-(K + 1 : ℝ)) < p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  rcases hw.lt_or_eq with hw | rfl
  · have h1 : Real.log (w / p) < K + 1 :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ h)
    have h2 := (Real.log_lt_iff_lt_exp (by positivity)).1 h1
    rw [div_lt_iff₀ hp0] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  · simpa using hp0

theorem root_length {n : ℕ+} {M : ST1.Decorated n} {w : ℝ} (hw : 0 ≤ w) (K : ℕ)
    (z : EmbeddedCode M) (hz : P1253.Good z) :
    (((balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)).filter
      (fun q => ⌊Real.log (w / q.1.perimeter)⌋₊ ≤ K)).length ≤
      codeCount (fun p => w * Real.exp (-(K + 1 : ℝ)) < p) z.1 := by
  rcases Nat.eq_zero_or_pos z.1.perimeter with h0 | h0
  · have h1 : (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp [P1253.nodes_zero _ z hz.wf h0 q hq]
    rw [h1]; simp
  · rw [codeCount, ← nodes_codes _ z hz h0, List.filter_map, List.length_map, List.filter_filter]
    refine (List.monotone_filter_right _ fun q hq => ?_).length_le
    simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp] at hq ⊢
    exact ⟨hq.2, level_of_band hw hq.2 hq.1⟩

theorem two_length {n : ℕ+} {M : ST1.Decorated n} {w : ℝ} (hw : 0 ≤ w) (K : ℕ)
    (z₁ z₂ : EmbeddedCode M) (h₁ : P1253.Good z₁) (h₂ : P1253.Good z₂) {N : ℕ}
    (c₁ : codeCount (fun p => w * Real.exp (-(K + 1 : ℝ)) < p) z₁.1 ≤ N)
    (c₂ : codeCount (fun p => w * Real.exp (-(K + 1 : ℝ)) < p) z₂.1 ≤ N) :
    ((([z₁, z₂] : List (EmbeddedCode M)).flatMap fun z =>
      (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)).filter
      (fun q => ⌊Real.log (w / q.1.perimeter)⌋₊ ≤ K)).length ≤ 2*N := by
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_append, List.length_append, two_mul]
  exact add_le_add ((root_length hw K z₁ h₁).trans c₁) ((root_length hw K z₂ h₂).trans c₂)

/-- Too many trunks of small band need too many codes in one of the two roots. -/
theorem count_split (n K M : ℕ) (x : FiniteSample n) (hx : x ∉ coarseCount n K (2*M)) :
    ∃ j, M < rootCount (fun p => S03.B (n+1) * Real.exp (-(K + 1 : ℝ)) < p) j x.1.1 x.2 := by
  by_contra hc
  push Not at hc
  apply hx
  have hb := centralStart_false x
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop ⟨n, x, centralStart x⟩) hb
  obtain ⟨g1, g2⟩ := P1253.embeddedCut_geometry _ hb hp
  have he : rootBalancedCodes x = [(diskCode pair.1.filling.2 (tape true x.2), pair.1),
      (diskCode pair.2.filling.2 (tape false x.2), pair.2)] := by
    unfold rootBalancedCodes; dsimp only; rw [hp]; rfl
  have hp' : embeddedCut (loopOf x.1.1 (startOf x.1.1 x.2)) = some pair := hp
  have s1 : side true (loopOf x.1.1 (startOf x.1.1 x.2)) = pair.1.filling := by simp [side, hp']
  have s2 : side false (loopOf x.1.1 (startOf x.1.1 x.2)) = pair.2.filling := by simp [side, hp']
  have c1 := hc true
  have c2 := hc false
  unfold rootCount at c1 c2
  rw [s1] at c1
  rw [s2] at c2
  have d1 := P503.DiskEncoding_of.1 _ pair.1.filling.2 (tape true x.2)
  have d2 := P503.DiskEncoding_of.1 _ pair.2.filling.2 (tape false x.2)
  change ((sphereTrunks x).filter (fun t => t.band ≤ K)).length ≤ 2*M
  have hl : ((sphereTrunks x).filter (fun t => t.band ≤ K)).length =
      ((sphereBalancedCodes x).filter
        (fun q => ⌊Real.log (S03.B (n+1) / q.1.perimeter)⌋₊ ≤ K)).length := by
    rw [sphereTrunks, List.filter_map, List.length_map]; rfl
  rw [hl, sphereBalancedCodes, he]
  exact two_length (B_nonneg (n+1)) K (diskCode pair.1.filling.2 (tape true x.2), pair.1)
    (diskCode pair.2.filling.2 (tape false x.2), pair.2) ⟨d1.1, d1.2.1, g1⟩ ⟨d2.1, d2.2.1, g2⟩ c1 c2

/-- The repaired `P508.Gap7` from the existence of central loops. -/
theorem Gap7_core (hE : CentralExists) : Gap7 := by
  intro _ hP hL K η hη
  obtain ⟨m, hm⟩ := hE (η/2) (half_pos hη)
  have hab : 1 / (((m+1 : ℕ) : ℝ)+1) < ((m+1 : ℕ) : ℝ)+1 := by
    have : (0:ℝ) ≤ ((m+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (1:ℝ) < ((m+1 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_lt_one (by linarith)).2 h1 |>.trans h1
  have ha : 0 < 1 / (((m+1 : ℕ) : ℝ)+1) := by positivity
  obtain ⟨R, hR, h1⟩ := cut_transfer hL ha hab
  obtain ⟨M, h2⟩ := disk_tail hP ha hab.le K (η := η/(4*R)) (by positivity)
  refine ⟨2*M, ?_⟩
  filter_upwards [hm, (tendsto_add_atTop_nat 1).eventually h1,
    (tendsto_add_atTop_nat 1).eventually h2] with n hm h1 h2
  set Q : ℕ → Prop := fun p => S03.B (n+1) * Real.exp (-(K + 1 : ℝ)) < p
  have := P502.seedsLaw_probability
  have hmono : ∀ y : ST1.Sample (ST4.size n), centralFlags y.1 (m+1) = [] → centralFlags y.1 m = [] := by
    intro y h
    simp only [centralFlags, Finset.toList_eq_nil, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies] at h ⊢
    exact fun t ht => h ⟨ht.1, window_mono m.le_succ ht.2.1, window_mono m.le_succ ht.2.2⟩
  have hsub : (coarseCount n K (2*M))ᶜ ⊆ ({y | centralFlags y.1 m = []} ×ˢ univ) ∪
      ({x | centralFlags x.1.1 (m+1) ≠ [] ∧ M < rootCount Q true x.1.1 x.2} ∪
        {x | centralFlags x.1.1 (m+1) ≠ [] ∧ M < rootCount Q false x.1.1 x.2}) := by
    intro x hx
    by_cases h : centralFlags x.1.1 (m+1) = []
    · exact Or.inl ⟨hmono x.1 h, trivial⟩
    · obtain ⟨j, hj⟩ := count_split n K M x hx
      cases j
      · exact Or.inr (Or.inr ⟨h, hj⟩)
      · exact Or.inr (Or.inl ⟨h, hj⟩)
  have hr : ∀ j, finiteLaw n {x | centralFlags x.1.1 (m+1) ≠ [] ∧ M < rootCount Q j x.1.1 x.2} ≤
      ENNReal.ofReal (η/4) := fun j => by
    refine (root_bound Q M j (m+1)).trans ((h1 Q M j _ h2).trans ?_)
    rw [← ENNReal.ofReal_mul hR.le]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; field_simp
  have h0 : finiteLaw n ({y | centralFlags y.1 m = []} ×ˢ univ) ≤ ENNReal.ofReal (η/2) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]; exact hm
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add h0 ((measure_union_le _ _).trans (add_le_add (hr true) (hr false)))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; linarith

end CriticalFK.P1259
