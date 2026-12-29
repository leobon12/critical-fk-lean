import CriticalFK.P1601Local

/-! P1601: the selection near K is good for almost every pair of local fields, for all large N. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1601
open MoT.S03S2 S10 S15 P348 P348.Fix P557

theorem ring_ne : (points ringWindow).Nonempty := ⟨1, by change 1 / 2 < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < 3; rw [norm_one]; norm_num⟩

/-- The pair of a ring inside W, read from the fields in W. -/
theorem locW_fields {W : Window} {c : GridCode} (h : Inside W c) (f : PlaneField × S10.AuxiliaryField) :
    locW ringWindow ringGeometry (S16.localFields W f) c = shellPair c f := by
  have hi := h.toIn
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp ringWindow _ (restrictField W f.1)) _ = shift (MoT.S03F1.comp ringWindow _ f.1) _
    rw [comp_rest hi.conf le_top]; rfl
  · exact (pull_local ring_ne hi.conf f.2).symm

theorem localFields_measurable (W : Window) : Measurable (S16.localFields W) :=
  ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk ((P200.Aux.measurable_part W).comp measurable_snd)

theorem cat0_measurable : cat0.IsMeasurable := by
  refine ⟨measurable_const, fun _ => measurable_const, fun _ => measurable_const⟩

/-- The failure of a test which reads the pair only. -/
theorem failure_le (E : ℤ → Set Pr) (hE : ∀ i, MeasurableSet (E i)) (i : ℤ) :
    (tst E).prototypeFailure 4 i ≤ prototypePairLaw ringWindow 4 (E i)ᶜ := by
  rw [← lintegral_indicator_one (hE i).compl]
  refine lintegral_mono fun f => ?_
  change ∑ j ∈ Finset.range 1, (if j = 0 then 1 else 0) * S10.phaseLaw {_u | f ∉ E i} ≤ _
  rw [Finset.sum_range_one, ite_eq_left rfl, one_mul]
  by_cases h : f ∈ E i
  · simp [h]
  · rw [indicator_of_mem (show f ∈ (E i)ᶜ from h)]
    exact prob_le_one

variable {Rl : ℝ} (F : Fx Rl)

/-- Half the inverse of the number of classes. -/
abbrev bb (q : ℕ) : ℝ := 1 / (2 * q)

/-- The part of the conclusion which needs probability. -/
def GoodSet (K : Set ℂ) (β : ℝ) (N : ℕ) (S : Finset GridCode) : Prop :=
  (∀ x ∈ K, β * N ≤ ((S.filter fun c => inAncestry ringGeometry x (ringAt c) ∧ x ∈ shellHole ringGeometry (ringAt c)).card : ℝ)) ∧
    S.card ≤ 2 ^ (24 * N)

theorem SK_inside {K : Set ℂ} {W : Window} {δ : ℝ} (hW : Metric.thickening δ K ⊆ points W) {N : ℕ}
    (hN : 49 * Real.exp (-(Real.log 2 / 9) * N) < δ) {E : ℤ → Set Pr} {p : LocalPair W} {c : GridCode} (hc : c ∈ SK F K E N p) :
    Inside W c ∧ c ∈ F.cnd N (lbl N) ∧ sucW (tst E) ringGeometry (p, 0) c := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
  obtain ⟨h3, -, h4, -⟩ := Finset.mem_filter.1 h1
  refine ⟨fun z hz => ?_, h3, h4⟩
  obtain ⟨x, hx, h5⟩ := near_dist h2
  have h6 := cnd_radius F h3
  have h7 : dist z (ringAt c).center ≤ 40 * (ringAt c).radius := hz
  have h8 := dist_triangle_right z x (ringAt c).center
  have := radius_pos c
  exact hW (Metric.mem_thickening_iff.2 ⟨x, hx, by linarith⟩)

theorem SK_measurable {K : Set ℂ} {W : Window} {δ : ℝ} (hW : Metric.thickening δ K ⊆ points W) {N : ℕ}
    (hN : 49 * Real.exp (-(Real.log 2 / 9) * N) < δ) {E : ℤ → Set Pr} (hE : ∀ i, MeasurableSet (E i)) :
    Measurable fun p : LocalPair W => SK F K E N p := by
  have e : ∀ p : LocalPair W, SK F K E N p = (sel ringGeometry F.k0 F.L (F.w / 4) ((F.cnd N (lbl N)).filter (Inside W)) (qW (p, 0))
      (sucW (tst E) ringGeometry (p, 0))).filter (Near K) := fun p =>
    sel_local hW hN (fun c hc => cnd_radius F hc) (fun c hc => cnd_radius F (Finset.mem_filter.1 hc).1)
      (fun c hc => by simp [hc]) (fun _ _ => rfl) (fun _ _ => Iff.rfl) _ _ _
  simp only [e]
  have h1 := (measurable_sel (W := W) (t := tst E) (k0 := F.k0) (L := F.L) (H := F.w / 4) ring_ne
    ⟨cat0_measurable, fun _ _ => measurable_fst, hE⟩ (F := (F.cnd N (lbl N)).filter (Inside W))
    fun c hc => (Finset.mem_filter.1 hc).2.toIn).comp (measurable_id.prodMk (measurable_const (a := (0 : GridCode → ℕ → ℝ))))
  refine measurable_finset_iff.2 fun c => ?_
  simp only [Finset.mem_filter]
  exact (measurable_finset_iff.1 h1 c).and measurable_const

theorem SK_disk {K : Set ℂ} {W : Window} {δ : ℝ} (hW : Metric.thickening δ K ⊆ points W) (hWR : W ≤ Dk F.Rb) {N : ℕ}
    (hN : 49 * Real.exp (-(Real.log 2 / 9) * N) < δ) (E : ℤ → Set Pr) (s : Om F.Rb) :
    SK F K E N (readPair W s.1) = (F.selO (JJ N) (Real.exp (-(Real.log 2 / 9) * N)) (lbl N) E s).filter (Near K) := by
  refine sel_local hW hN (fun c hc => cnd_radius F hc) (fun c hc => cnd_radius F hc) (fun c _ => Iff.rfl) (fun c hc => ?_) (fun c hc => ?_) _ _ _
  · exact MoT.S03A2.qc_window (V := W) hWR s.1.1 hc.toIn.circ.1 hc.toIn.circ.2
  · rw [suc_iff, sucO_iff]
    have e : locW ringWindow ringGeometry (readPair W s.1) c = locO ringWindow ringGeometry s c := by
      refine Prod.ext ?_ ?_
      · change shift (MoT.S03F1.comp ringWindow _ (restrictField W s.1.1)) _ = shift (MoT.S03F1.comp ringWindow _ s.1.1) _
        rw [comp_rest hc.toIn.conf hWR]
      · change scalarPullback W ringWindow _ (reduceField commonPeriod (restrictField W s.1.2)) = reduceField commonPeriod _
        rw [pull_red ring_ne hc.toIn.conf, comp_rest hc.toIn.conf hWR]
    rw [← e]

theorem eventually_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, 49 * Real.exp (-(Real.log 2 / 9) * N) < δ := by
  have h := (tend_exp (a := Real.log 2 / 9) (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)).const_mul 49
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds hδ)

/-- **In the big disk the selection is good for all large N.** -/
theorem good_disk {K : Set ℂ} {W : Window} {δ : ℝ} (hδ : 0 < δ) (hW : Metric.thickening δ K ⊆ points W) (hWR : W ≤ Dk F.Rb)
    (hK : ∀ x ∈ K, ‖x‖ ≤ Rl) {E : ℤ → Set Pr} (hE : ∀ i, MeasurableSet (E i))
    (hp : ∀ i : ℕ, prototypePairLaw ringWindow 4 (E i)ᶜ ≤ ENNReal.ofReal F.q₀) :
    ∀ᵐ s ∂omLaw F.Rb, ∀ᶠ N : ℕ in atTop, GoodSet K (bb F.q) N (SK F K E N (readPair W s.1)) := by
  obtain ⟨N₁, href⟩ := F.ref one_pos (by change (1 / 100 : ℝ) ≤ 1 / 2 - 1 / 4; norm_num)
  obtain ⟨C, hC, hfew⟩ := few_acnt F rfl
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_small hδ)
  let A : ℕ → Set (Om F.Rb) := fun N => {s | max N₁ N₂ ≤ N ∧ ¬ GoodSet K (bb F.q) N (SK F K E N (readPair W s.1))}
  have hA : ∀ N, omLaw F.Rb (A N) ≤ ENNReal.ofReal (Real.exp (-(Real.log 2 / 4)) ^ N) * F.Cf + C * (1 / 2) ^ N := fun N => by
    by_cases hN : max N₁ N₂ ≤ N
    · have h1 := href N (le_of_max_le_left hN) E hE (lbl N) ⟨fun i hi => Finset.mem_Icc.1 hi, by
        rw [Int.card_Icc, show (2 * (N : ℤ) + 1 - N).toNat = N + 1 by omega]; push_cast; linarith⟩ (fun i hi => by
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by have := (Finset.mem_Icc.1 hi).1; omega⟩
          exact (failure_le E hE n).trans (hp n)) K hK
      have e : Real.exp (-(yy N / 4)) = Real.exp (-(Real.log 2 / 4)) ^ N := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [e] at h1
      refine le_trans (measure_mono fun s hs => ?_) ((measure_union_le _ _).trans (add_le_add h1 (hfew N)))
      by_contra hno
      rw [mem_union, not_or] at hno
      obtain ⟨n1, n2⟩ := hno
      have c1 := not_not.1 n1
      have c2 : (acnt F N (lbl N) s).card ≤ 2 ^ (24 * N) := not_lt.1 n2
      refine hs.2 ⟨fun x hx => ?_, ?_⟩
      · rw [SK_disk F hW hWR (hN₂ N (le_of_max_le_right hN))]
        refine (c1.2.1 x hx).trans (Nat.cast_le.2 (Finset.card_le_card fun c hc => ?_))
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, x, hx, h4.2⟩, h4⟩
      · rw [SK_disk F hW hWR (hN₂ N (le_of_max_le_right hN))]
        refine (Finset.card_le_card fun c hc => ?_).trans c2
        obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hc).1
        exact Finset.mem_filter.2 ⟨h3, h4⟩
    · have : A N = ∅ := by ext s; simp only [A, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => hN h.1
      rw [this, measure_empty]; exact zero_le
  have hsum : ∑' N, omLaw F.Rb (A N) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have s1 : Summable fun N : ℕ => Real.exp (-(Real.log 2 / 4)) ^ N :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)
    have s2 : ∑' N : ℕ, ((1 : ℝ≥0∞) / 2) ^ N ≠ ⊤ := by
      rw [one_div, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top s1.tsum_ofReal_ne_top F.Cf_fin, ENNReal.mul_ne_top hC s2⟩
  filter_upwards [ae_eventually_notMem hsum] with s hs
  filter_upwards [hs, eventually_ge_atTop (max N₁ N₂)] with N h1 h2
  by_contra h3
  exact h1 ⟨h2, h3⟩

theorem GoodSet_measurable {K : Set ℂ} {W : Window} {δ : ℝ} (hW : Metric.thickening δ K ⊆ points W) {N : ℕ}
    (hN : 49 * Real.exp (-(Real.log 2 / 9) * N) < δ) {E : ℤ → Set Pr} (hE : ∀ i, MeasurableSet (E i)) (T : Set (Finset GridCode)) :
    MeasurableSet {p : LocalPair W | SK F K E N p ∈ T} := measurable_fin (SK_measurable F hW hN hE) T

/-- **The same for every law without new null sets.** -/
theorem good_ae {K : Set ℂ} {W : Window} {δ R : ℝ} (hδ : 0 < δ) (hW : Metric.thickening δ K ⊆ points W) (hWR : closure (points W) ⊆ points (Dk F.Rb))
    (hWc : IsCompact (closure (points W))) (hne : (points W).Nonempty) (hR : closure (points W) ⊆ Metric.ball 0 R)
    (hK : ∀ x ∈ K, ‖x‖ ≤ Rl) {E : ℤ → Set Pr} (hE : ∀ i, MeasurableSet (E i))
    (hp : ∀ i : ℕ, prototypePairLaw ringWindow 4 (E i)ᶜ ≤ ENNReal.ofReal F.q₀) {μ : Measure (LocalPair W)} (hμ : μ ≪ prototypePairLaw W R) :
    ∀ᵐ p ∂μ, ∀ᶠ N : ℕ in atTop, GoodSet K (bb F.q) N (SK F K E N p) := by
  have hWR' : W ≤ Dk F.Rb := subset_closure.trans hWR
  refine hμ.ae_le ((pair_class F.hRb0 hWc hWR hR hne).1.ae_le ?_)
  have hP := P53.disk_probability 0 F.hRb0
  have mR : Measurable (restrictField (U := Dk F.Rb) W) := Lib.N2_3R.measurable_restrictField hWR'
  have m1 : Measurable (readPair W (D := Dk F.Rb)) := (mR.comp measurable_fst).prodMk ((Lib.N21_2Fin.measurable_reduce _).comp (mR.comp measurable_snd))
  have m2 : Measurable fun s : Om F.Rb => readPair W s.1 := m1.comp measurable_fst
  have e : ((S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb)).map (readPair W) = (omLaw F.Rb).map fun s => readPair W s.1 := by
    have h1 : (omLaw F.Rb).map Prod.fst = (S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb) := measurePreserving_fst.map_eq
    rw [← h1, Measure.map_map m1 measurable_fst]; rfl
  rw [e]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_small hδ)
  have hms : MeasurableSet {p : LocalPair W | ∀ᶠ N : ℕ in atTop, GoodSet K (bb F.q) N (SK F K E N p)} := by
    have h2 := MeasurableSet.iUnion fun n : ℕ => MeasurableSet.iInter fun N : ℕ => MeasurableSet.iInter fun h : max n N₂ ≤ N =>
      GoodSet_measurable F hW (hN₂ N (le_of_max_le_right h)) hE {S | GoodSet K (bb F.q) N S}
    convert h2 using 1
    ext p
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, fun N hN => hn N (le_of_max_le_left hN)⟩, fun ⟨n, hn⟩ => ⟨max n N₂, hn⟩⟩
  exact (ae_map_iff m2.aemeasurable hms).2 (good_disk F hδ hW hWR' hK hE hp)

end CriticalFK.P1601
