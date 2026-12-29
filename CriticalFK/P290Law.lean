import CriticalFK.P290Set

/-! P290, 43: `Q6_law`: the law of the two ordered chains of the cut critical disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)
open MoT.Anc (outerImage)

variable {M : NSet 2}

/-! ## The lists of a cut disk are good -/

/-- Different pieces of a list have different labels. -/
theorem LOf.labelled {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hc : Good p.2) (hd : LOf γ s p d) : S13C0.Labelled d.out := by
  intro m m' hm hm' e
  by_contra hne
  have h1 := hd.entry (m := m) hm
  have h2 := hd.entry (m := m') hm'
  have hU : (d.piece m).U ≠ (d.piece m').U := fun h => hne (hd.inj hm hm' h)
  obtain ⟨G, g1, g2, g3, g4, g5, g6⟩ := ray_fun h1.1
  obtain ⟨G', g1', g2', g3', g4', g5', g6'⟩ := ray_fun h2.1
  have v1 := g5 1 one_pos
  have v2 := g5' 1 one_pos
  have o1 := ord_out hc h1.1 h2.1 hU v1 v2
  have o2 := ord_out hc h2.1 h1.1 hU.symm v2 v1
  rw [← hd.ord hm hm'] at o1
  rw [← hd.ord hm' hm] at o2
  have e : lab d.out m = lab d.out m' := e
  have n1 := (not_congr o1).1 (by rw [e]; exact lt_irrefl _)
  have n2 := (not_congr o2).1 (by rw [e]; exact lt_irrefl _)
  have e3 : s.sign * (s.sign * G 1) = s.sign * (s.sign * G' 1) := le_antisymm (not_lt.1 n2) (not_lt.1 n1)
  rw [mul_left_cancel₀ (P291.sgn_ne s) e3] at v1
  exact disjoint_left.1 (S13P1.outer_disjoint hc h1.1 h2.1 hU) v1 v2

/-- The list of one side of a critical disk is good, with the outer length of the disk. -/
theorem Lc.gs {p : Cut} (H : Lc M p) (s : Side) (hp : 0 < (len 2 s p.1).toReal) :
    ∃ R, GS M R ∧ Cut.side 2 s p = plainBeads 2 R ∧ chainLen 2 s R = len 2 s p.1 := by
  obtain ⟨d, hd, -, e⟩ := exists_pl H.lv.out.good 2 s
  have e : Cut.side 2 s p = plainBeads 2 d.out := e
  have h1 : sumOf (badB M) (Cut.side 2 s p) = 0 := H.lv.good s
  have h2 := H.fin s
  rw [e] at h1 h2
  have HA := (allIn_iff _).2 h1
  have ht : chainLen 2 s d.out = len 2 s p.1 := outer_total H.lv.out hd
  refine ⟨d.out, ⟨HA, fun t => ?_, hd.labelled H.lv.out.good, ?_⟩, e, ht⟩
  · rw [sum_per HA] at h2
    refine lt_of_le_of_lt ?_ h2
    rw [chainLen_occ]
    refine ENNReal.tsum_le_tsum fun m => ?_
    split_ifs
    · exact per_ge 2 t _
    · exact le_rfl
  · by_contra hn
    push Not at hn
    have : chainLen 2 s d.out = 0 := ENNReal.tsum_eq_zero.2 fun m => by rw [Option.not_isSome_iff_eq_none.1 (hn m)]; rfl
    rw [← ht, this] at hp; simp at hp

/-! ## The windows -/

/-- The windows which grow to the half-line. -/
def wd (k : ℕ) : Window1 where
  fn x := max 0 (min 1 (min (((k : ℝ) + 1) * x - 1) ((k : ℝ) + 2 - x)))
  cont := by fun_prop
  compact := HasCompactSupport.intro (isCompact_Icc (a := 1 / ((k : ℝ) + 1)) (b := (k : ℝ) + 2)) fun x hx => by
    refine max_eq_left ?_
    by_contra h
    push Not at h
    have h1 := h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hx ⟨by rw [div_le_iff₀ (by positivity)]; linarith, by linarith⟩
  inside := by
    have : tsupport (fun x : ℝ => max 0 (min 1 (min (((k : ℝ) + 1) * x - 1) ((k : ℝ) + 2 - x)))) ⊆ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2) := closure_minimal (fun x hx => by
      by_contra hn
      refine hx (max_eq_left ?_)
      by_contra h
      push Not at h
      have h1 := h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact hn ⟨by rw [div_le_iff₀ (by positivity)]; linarith, by linarith⟩) isClosed_Icc
    exact this.trans fun x hx => lt_of_lt_of_le (by positivity) hx.1
  nonneg x := le_max_left _ _

theorem wd_le (k : ℕ) (x : ℝ) : (wd k).fn x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem wd_mono {x : ℝ} (hx : 0 ≤ x) : Monotone fun k => (wd k).fn x := fun k l h => by
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact max_le_max le_rfl (min_le_min le_rfl (min_le_min (by nlinarith) (by linarith)))

theorem wd_tendsto {x : ℝ} (hx : 0 < x) : Tendsto (fun k => (wd k).fn x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / x) x)
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hN
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have h3 := (div_lt_iff₀ hx).1 h1
  show 1 = max 0 (min 1 (min (((k : ℝ) + 1) * x - 1) ((k : ℝ) + 2 - x)))
  rw [min_eq_left (le_min (by nlinarith) (by linarith)), max_eq_right zero_le_one]

/-- The window of a pair. -/
def aw (M : NSet 2) (φ χ : Window1) (C : Pair) : ℝ≥0∞ := ENNReal.ofReal (φ.fn (sumOf (lenB M .left) C.1).toReal * χ.fn (sumOf (lenB M .right) C.2).toReal)

theorem measurable_aw (M : NSet 2) (φ χ : Window1) : Measurable (aw M φ χ) :=
  ((φ.cont.measurable.comp ((S13V.meas_sumOf (measurable_lenB M .left)).comp measurable_fst).ennreal_toReal).mul
    (χ.cont.measurable.comp ((S13V.meas_sumOf (measurable_lenB M .right)).comp measurable_snd).ennreal_toReal)).ennreal_ofReal

theorem aw_mono (C : Pair) : Monotone fun k => aw M (wd k) (wd k) C := fun k l h =>
  ENNReal.ofReal_le_ofReal (mul_le_mul (wd_mono ENNReal.toReal_nonneg h) (wd_mono ENNReal.toReal_nonneg h) ((wd k).nonneg _) ((wd l).nonneg _))

/-- The windows of a good pair grow to 1. -/
theorem aw_tendsto {C : Pair} (h : C ∈ SP M) : Tendsto (fun k => aw M (wd k) (wd k) C) atTop (𝓝 1) := by
  obtain ⟨R, R', H, H', rfl⟩ := h
  unfold aw
  rw [sum_len H.all, sum_len H'.all]
  have := ENNReal.tendsto_ofReal ((wd_tendsto (ENNReal.toReal_pos (H.pos .left).ne' (H.fin .left).ne)).mul (wd_tendsto (ENNReal.toReal_pos (H'.pos .right).ne' (H'.fin .right).ne)))
  simpa using this

/-! ## The two laws -/

/-- The pair of ordered chains of the welding. -/
def Cw (q : Wsp) : Pair := (plainBeads 2 (fits 2 q).1, plainBeads 2 (fits 2 q).2)

theorem measurable_Cw : Measurable Cw :=
  ((measurable_plainBeads 2).comp (measurable_fits 2).fst).prodMk ((measurable_plainBeads 2).comp (measurable_fits 2).snd)

theorem weld_Cw {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    weldInt (chainBy 2 (chainWeight 2) .right) (chainBy 2 (chainWeight 2) .left) (fun r r' => F (plainBeads 2 r, plainBeads 2 r')) = ∫⁻ q, F (Cw q) ∂Pw 2 :=
  weld_one P285.near_two (G := fun p => F (plainBeads 2 p.1, plainBeads 2 p.2))
    (hF.comp (((measurable_plainBeads 2).comp measurable_fst).prodMk ((measurable_plainBeads 2).comp measurable_snd)))

/-- Almost every chain with given trunk length is good. -/
theorem ae_gs (hL : Q3_lengths) (hC : Q3_chain) (hM : ∀ᵐ h ∂Bd 2, h ∈ M.N) (s : Side) :
    ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂chainBy 2 (chainWeight 2) s T, GS M r := by
  filter_upwards [ae_by hL hC P285.near_two hM s, ae_restrict_mem measurableSet_Ioi] with T h1 hT
  filter_upwards [h1, (((hC 2 P285.near_two).2.2.1 s T hT).2.2)] with r a b
  refine ⟨a, b.1.2.1, fun m n hm hn e => b.1.2.2 m n hm hn e, ?_⟩
  by_contra hn
  push Not at hn
  have : chainLen 2 s r = 0 := ENNReal.tsum_eq_zero.2 fun m => by rw [Option.not_isSome_iff_eq_none.1 (hn m)]; rfl
  rw [b.2] at this
  exact absurd (ENNReal.ofReal_eq_zero.1 this) (not_le.2 hT)

/-- Almost every pair of the welding is good. -/
theorem ae_Cw (hL : Q3_lengths) (hC : Q3_chain) (hM : ∀ᵐ h ∂Bd 2, h ∈ M.N) : ∀ᵐ q ∂Pw 2, Cw q ∈ SP M := by
  let B : Set (RawChain HField × RawChain HField) := ({r | GS M r} ×ˢ {r | GS M r})ᶜ
  have mB : MeasurableSet B := ((gs_meas M).prod (gs_meas M)).compl
  have h := weld_one P285.near_two (G := B.indicator (1 : RawChain HField × RawChain HField → ℝ≥0∞)) (measurable_one.indicator mB)
  have h0 : weldInt (chainBy 2 (chainWeight 2) .right) (chainBy 2 (chainWeight 2) .left) (fun r r' => B.indicator (1 : RawChain HField × RawChain HField → ℝ≥0∞) (r, r')) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_gs hL hC hM .right, ae_gs hL hC hM .left] with T a b
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [a] with r hr
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [b] with r' hr'
    exact indicator_of_notMem (show (r, r') ∉ B from fun k => k ⟨hr, hr'⟩) _
  rw [h0] at h
  have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator mB).comp (measurable_fits 2))).1 h.symm
  filter_upwards [h2] with q hq
  have h3 : fits 2 q ∉ B := fun k => by
    have : B.indicator (1 : RawChain HField × RawChain HField → ℝ≥0∞) (fits 2 q) = 0 := hq
    rw [indicator_of_mem k] at this; simp at this
  have h4 := not_not.1 h3
  exact ⟨_, _, h4.1, h4.2, rfl⟩

/-- The tests under the welding. -/
theorem weld_test (hL : Q3_lengths) (hC : Q3_chain) (hM : ∀ᵐ h ∂Bd 2, h ∈ M.N) (φ χ : Window1) (g g' : BeadTest) :
    ∫⁻ q, aw M φ χ (Cw q) * (lapB M .right g (Cw q).1 * lapB M .left g' (Cw q).2) ∂Pw 2 = Wd 2 φ.fn χ.fn g g' := by
  have ma := measurable_winB (M := M) φ.cont .left .right g
  have mb := measurable_winB (M := M) χ.cont .right .left g'
  have h := weld_Cw (F := fun C => winB M φ.fn .left .right g C.1 * winB M χ.fn .right .left g' C.2) ((ma.comp measurable_fst).mul (mb.comp measurable_snd))
  refine Eq.trans (lintegral_congr fun q => (win_prod φ.nonneg g g' _ _).symm) (h.symm.trans ?_)
  refine (weld_prod _ _ ma mb).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_by hL hC P285.near_two hM .right, ae_by hL hC P285.near_two hM .left] with T h1 h2
  congr 1
  · exact lintegral_congr_ae (h1.mono fun r hr => winB_eq φ.nonneg hr _ _ _)
  · exact lintegral_congr_ae (h2.mono fun r hr => winB_eq χ.nonneg hr _ _ _)

/-- The pair of ordered chains is measurable. -/
theorem aem_sides : AEMeasurable (Cut.sides 2) (D2.prod (trunkLaw 2)) :=
  (aem_side P285.near_two (f := fun C => C) measurable_id .left (beadLaw 2 2)).prodMk (aem_side P285.near_two (f := fun C => C) measurable_id .right (beadLaw 2 2))

/-- **`Q6_law`** from the steps of the first part. -/
theorem q6_law (I : Inp) (hc : Q5_curves) : Q6_law := by
  obtain ⟨M, K, HL, HM, Kf, K0, E⟩ := exists_const I hc
  have := trunk_prob P285.near_two
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have := P284.std_chain
  refine ⟨aem_sides, K, pos_iff_ne_zero.2 K0, lt_top_iff_ne_top.2 Kf, fun F hF => ?_⟩
  have s1 : ∀ᵐ p ∂D2.prod (trunkLaw 2), Cut.sides 2 p ∈ SP M := by
    filter_upwards [HL, ae_quadrant] with p h1 h2
    obtain ⟨R, a1, a2, -⟩ := h1.gs .left h2.1
    obtain ⟨R', b1, b2, -⟩ := h1.gs .right h2.2
    exact ⟨R, R', a1, b1, Prod.ext a2 b2⟩
  have s2 : ∀ᵐ q ∂K • Pw 2, Cw q ∈ SP M := Measure.ae_smul_measure (ae_Cw I.hL I.hC HM) K
  have e1 : ∀ (k : ℕ) (g g' : BeadTest), ∫⁻ p, aw M (wd k) (wd k) (Cut.sides 2 p) * (lapB M .right g (Cut.sides 2 p).1 * lapB M .left g' (Cut.sides 2 p).2) ∂D2.prod (trunkLaw 2) =
      J₂ M (wd k) (wd k) g g' := fun k g g' => lintegral_congr fun p => (win_prod (wd k).nonneg g g' _ _).symm
  have e2 : ∀ (k : ℕ) (g g' : BeadTest), ∫⁻ q, aw M (wd k) (wd k) (Cw q) * (lapB M .right g (Cw q).1 * lapB M .left g' (Cw q).2) ∂K • Pw 2 =
      J₂ M (wd k) (wd k) g g' := fun k g g' => by
    rw [lintegral_smul_measure, weld_test I.hL I.hC HM, smul_eq_mul, (E _ _ (fun x => ⟨wd_le k x, wd_le k x⟩) g g').1]
  have fz : ∀ k, J₂ M (wd k) (wd k) zeroT zeroT ≠ ⊤ := fun k => (E _ _ (fun x => ⟨wd_le k x, wd_le k x⟩) zeroT zeroT).2
  have key : ∀ k : ℕ, ∫⁻ p, aw M (wd k) (wd k) (Cut.sides 2 p) * F (Cut.sides 2 p) ∂D2.prod (trunkLaw 2) = ∫⁻ q, aw M (wd k) (wd k) (Cw q) * F (Cw q) ∂K • Pw 2 := fun k => by
    refine uniq (M := M) aem_sides measurable_Cw.aemeasurable s1 s2 (measurable_aw M (wd k) (wd k)) ?_ ?_ (fun g g' => (e1 k g g').trans (e2 k g g').symm) hF
    · have h := e1 k zeroT zeroT
      simp only [lapB_zero, mul_one] at h
      rw [h]; exact fz k
    · have h := e2 k zeroT zeroT
      simp only [lapB_zero, mul_one] at h
      rw [h]; exact fz k
  have lim : ∀ {X : Type} [MeasurableSpace X] {b : Measure X} {C : X → Pair}, AEMeasurable C b → (∀ᵐ x ∂b, C x ∈ SP M) →
      Tendsto (fun k => ∫⁻ x, aw M (wd k) (wd k) (C x) * F (C x) ∂b) atTop (𝓝 (∫⁻ x, F (C x) ∂b)) := fun {X} _ {b} {C} hC hs => by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ((measurable_aw M _ _).mul hF).comp_aemeasurable hC)
      (ae_of_all _ fun x k l h => mul_le_mul' (aw_mono _ h) le_rfl) (hs.mono fun x hx => ?_)
    have := ENNReal.Tendsto.mul_const (b := F (C x)) (aw_tendsto hx) (Or.inl one_ne_zero)
    rwa [one_mul] at this
  have t1 := lim aem_sides s1
  have t2 := lim measurable_Cw.aemeasurable s2
  simp only [key] at t1
  rw [tendsto_nhds_unique t1 t2, lintegral_smul_measure, smul_eq_mul, ← weld_Cw hF, P285.weight_two]

end CriticalFK.P290
