import CriticalFK.P465SignRound

/-! P465: **the signs of the cells of the two-valued layer are independent and fair, given the closed set** (`S44.Q13_signs`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord geometricMarks)

variable {c : ℝ} {x y : ℂ} {ς : ℝ≥0 → SignedRecord → ℝ≥0}

/-- The point `w` is not in a completed loop at the stage `T`. -/
def Out (c : ℝ) (x y : ℂ) (ς : ℝ≥0 → SignedRecord → ℝ≥0) (w : ℂ) (T : ℕ) : Set (Fld dWin) :=
  {J | Nc c (fun _ => w) {0} ((signedExploration c x y J).revealed (ς T (signedExploration c x y J)))}

/-- **Some point is in a completed loop at some stage, with positive probability.** -/
theorem some_loop (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (h5 : Q13_dense)
    (hd : GoodMarks x y) (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s)) (hs : ∀ᵐ J ∂levelLaw c, Smp c x y ς J)
    (hl : ∀ᵐ J ∂levelLaw c, Long ς (signedExploration c x y J)) :
    ∃ w ∈ points dWin, ∃ T : ℕ, (levelLaw c).real (Out c x y ς w T) < 1 := by
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  by_contra hn
  push Not at hn
  have tm0 : ∀ (F : SignedRecord) (T : ℕ), tm ς F 0 T = ς T F := fun F T => by unfold tm; congr 1; simp
  have key : ∀ w ∈ points dWin, ∀ T : ℕ, ∀ᵐ J ∂levelLaw c, J ∈ Out c x y ς w T := by
    intro w hw T
    obtain ⟨A, hA, eA⟩ := stage_was h1 hT h2 h3 h4 hd k1 hs (fun _ => w) {0} 0 T
    have e1 : (Out c x y ς w T : Set (Fld dWin)) =ᵐ[levelLaw c] (A ⁻¹' {a | Nc c (fun _ => w) {0} a} : Set (Fld dWin)) := by
      filter_upwards [eA] with J e
      refine propext ?_
      show Nc _ _ _ _ ↔ Nc _ _ _ (A J)
      rw [e, nc_store, tm0]
    have hN : NullMeasurableSet (Out c x y ς w T) (levelLaw c) :=
      ((hA.meas (nc_meas c _ _)).nullMeasurableSet).congr e1.symm
    have h6 : levelLaw c (Out c x y ς w T) = 1 := by
      refine le_antisymm prob_le_one ?_
      have h7 := hn w hw T
      rw [measureReal_def] at h7
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact mem_ae_iff.2 ((prob_compl_eq_zero_iff₀ hN).2 h6)
  have hdense : ∀ᵐ J ∂levelLaw c, ∃ n, Met (chordField c x y J) n := by
    obtain ⟨m1, m2⟩ := hT.2.1 c x y hd
    have h6 : ∀ᵐ h ∂(levelLaw c).map (chordField c x y), ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v := by rw [m2]; exact h5
    filter_upwards [ae_of_ae_map m1.aemeasurable h6] with J e
    obtain ⟨n, hn, -⟩ := e 0 1 one_pos
    exact ⟨n, hn⟩
  have hall : ∀ᵐ J ∂levelLaw c, ∀ i T : ℕ, rationalPoint i ∈ points dWin → J ∈ Out c x y ς (rationalPoint i) T :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun T => by
      by_cases hi : rationalPoint i ∈ points dWin
      · filter_upwards [key _ hi T] with J e _ using e
      · exact ae_of_all _ fun J h => absurd h hi
  obtain ⟨J, Q, hL, ⟨n, hmet⟩, hJ⟩ := (hs.and (hl.and (hdense.and hall))).exists
  obtain ⟨j, ⟨a, b, hj, -⟩, -⟩ := Q.good.tour.all n hmet
  obtain ⟨V, L⟩ := Q.good.lp hd hj
  obtain ⟨v, hv⟩ := L.ne
  obtain ⟨i, hi, -⟩ := P201.exists_idx (W := ⟨V, L.isOpen⟩) hv
  have hiV : rationalPoint i ∈ V := hi.1
  obtain ⟨T, hbT⟩ := hL b
  have h6 := hJ i T (by rw [pts]; exact L.inside (subset_closure hiV))
  have h7 := label_of_loop Q.good hd (Q.tr 0 T) (Q.lab 0 T) (b := b) ⟨j, a, V, hj, L, hiV⟩ (by rw [tm0]; exact hbT.le)
  obtain ⟨k, -, h8, h9⟩ := h6
  rw [tm0] at h7
  exact h7.2 h9

/-- **All means of products of signs are 0.** -/
theorem bd_zero (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (h5 : Q13_dense) (h6 : Q13_grid)
    (c : ℝ) (n : ℕ) (hn : 1 ≤ n) : Bd c n 0 := by
  have hd : GoodMarks (1 : ℂ) (-1) := by
    refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
    have := congrArg Complex.re h
    norm_num at this
  obtain ⟨ς, k1, k2⟩ := h6 c 1 (-1) hd
  have hs := ae_smp h1 hT h2 h3 h4 hd k1 k2
  have hl := ae_long (ae_disk (c := c) h1 hT h2 h3 h4 hd) k2
  obtain ⟨w, hw, T, hq⟩ := some_loop h1 hT h2 h3 h4 h5 hd k1 hs hl
  set q := (levelLaw c).real (Out c 1 (-1) ς w T) with hqd
  have hq0 : 0 ≤ q := measureReal_nonneg
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact bd_one h1 c
    · have step : ∀ m, 0 ≤ m → Bd c n m → Bd c n (m * q) := fun m hm0 hm => by
        refine reduce h1 hn (mul_nonneg hm0 hq0) hw fun z S hS ⟨s, hsS, hsw⟩ b hb => ?_
        have h7 := round h1 hT h2 h3 h4 hd k1 hs (z := z) (S := S) (by omega) hm0 (by rwa [hS])
          (fun j h8 h9 => ih j (by omega) h8) hb hsS T
        refine h7.trans (le_of_eq ?_)
        congr 2
        ext J
        show Nc c z {s} _ ↔ Nc c (fun _ => w) {0} _
        unfold Nc
        simp only [Finset.mem_singleton, exists_eq_left, hsw]
      have hpow : ∀ k : ℕ, Bd c n (q ^ k) := fun k => by
        induction k with
        | zero =>
          intro V hV z S hS b hb
          have hP := P201.gff_prob hV.2 c
          have h8 := norm_integral_le_of_norm_le_const (μ := gffLaw V fun _ => c) (f := fun k => val c V z S b (L2 c V k)) (C := 1)
            (ae_of_all _ fun k => val_abs (c := c) (V := V) (z := z) (S := S) hb.bd (L2 c V k))
          rwa [probReal_univ, mul_one] at h8
        | succ k hk => rw [pow_succ]; exact step _ (pow_nonneg hq0 k) hk
      intro V hV z S hS b hb
      exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq) fun k => hpow k V hV z S hS b hb

/-- The numbers `±1`. -/
def pm (e : Bool) : ℝ := if e then 1 else -1

/-- **`S44.Q13_signs`.** -/
theorem Q13_signs_of (h1 : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q13_grid) (h7 : CriticalFK.S43.U6_1a) :
    CriticalFK.S44.Q13_signs := by
  intro c n i hi B hB hBt hBc ε
  have hTV : P201.TV := ⟨h7.1, h7.2.1⟩
  have hg := P201.gap_pos
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  have hR := two_rev hTV dom_disk c
  set b : Layer → ℝ := B.indicator fun _ => 1 with hb
  have hAb : Adm dWin b := by
    refine ⟨measurable_const.indicator hB, fun A => ?_, fun A A' _ _ h => ?_⟩
    · by_cases h : A ∈ B
      · rw [hb, indicator_of_mem h]; simp
      · rw [hb, indicator_of_notMem h]; simp
    · by_cases h8 : A ∈ B
      · rw [hb, indicator_of_mem h8, indicator_of_mem ((hBt A A' h).1 h8)]
      · rw [hb, indicator_of_notMem h8, indicator_of_notMem fun k => h8 ((hBt A A' h).2 k)]
  let z : ℕ → ℂ := fun j => if h : j < n then rationalPoint (i ⟨j, h⟩) else 0
  let e : ℕ → ℝ := fun j => if h : j < n then pm (ε ⟨j, h⟩) else 1
  set E : Set Layer := {A | A ∈ B ∧ ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * heightGap} with hE
  have mE : MeasurableSet E := by
    have : E = B ∩ ⋂ k, {A : Layer | A.label (i k) = c + (if ε k then 2 else -2) * heightGap} := by ext A; simp [hE]
    rw [this]
    exact hB.inter (MeasurableSet.iInter fun k => (P201.meas_lab (i k)) (measurableSet_singleton _))
  -- the pointwise identity
  have hpt : ∀ᵐ J ∂levelLaw c, E.indicator (fun _ => (1 : ℝ)) (L2 c dWin J) =
      (1 / 2) ^ n * ∑ T ∈ (Finset.range n).powerset, (∏ j ∈ T, e j) * val c dWin z T b (L2 c dWin J) := by
    filter_upwards [hR.lab] with J hlab
    set A := L2 c dWin J
    by_cases hA : A ∈ B
    · have hz : ∀ j (hj : j < n), z j = rationalPoint (i ⟨j, hj⟩) := fun j hj => dite_eq_left hj
      have hidx : ∀ k, P201.idx (P201.off dWin A) (i k) := fun k => (P201.cellIndex_iff _ _ _).1 (hBc A hA k)
      have hix : ∀ j (hj : j < n), P201.ix (P201.off dWin A) (z j) = i ⟨j, hj⟩ := fun j hj => by rw [hz j hj]; exact P201.ix_rat (hidx _)
      have hoff : ∀ j, j < n → z j ∈ P201.off dWin A := fun j hj => by rw [hz j hj]; exact (hidx _).1
      have hap : ∀ T ⊆ Finset.range n, Apart dWin z T A := fun T hT => by
        refine ⟨fun k hk => hoff k (Finset.mem_range.1 (hT hk)), fun k hk l hl h => ?_⟩
        rw [hix k (Finset.mem_range.1 (hT hk)), hix l (Finset.mem_range.1 (hT hl))] at h
        exact congrArg Fin.val (hi h)
      have hv : ∀ T ∈ (Finset.range n).powerset, (∏ j ∈ T, e j) * val c dWin z T b A = ∏ j ∈ T, e j * sg c dWin A (z j) := fun T hT => by
        unfold val
        rw [ite_eq_left (hap T (Finset.mem_powerset.1 hT)), hb, indicator_of_mem hA, mul_one, Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl hv, ← Finset.prod_one_add]
      -- one factor
      have hfac : ∀ j (hj : j < n), (A.label (i ⟨j, hj⟩) = c + (if ε ⟨j, hj⟩ then 2 else -2) * heightGap → 1 + e j * sg c dWin A (z j) = 2) ∧
          (A.label (i ⟨j, hj⟩) ≠ c + (if ε ⟨j, hj⟩ then 2 else -2) * heightGap → 1 + e j * sg c dWin A (z j) = 0) := fun j hj => by
        have h8 : e j = pm (ε ⟨j, hj⟩) := dite_eq_left hj
        have h9 : layerMean dWin A (z j) = A.label (i ⟨j, hj⟩) := by rw [P201.layerMean_eq, ite_eq_left (hoff j hj), hix j hj]
        have h10 := hlab _ (hidx ⟨j, hj⟩)
        rw [h8]; unfold sg pm; rw [h9]
        rcases h10 with h10 | h10 <;> (rw [show A.label (i ⟨j, hj⟩) = _ from h10]) <;> cases ε ⟨j, hj⟩
        · refine ⟨fun _ => ?_, fun h => absurd (by simp; ring) h⟩
          rw [ite_eq_right (by linarith : ¬ c < c - 2 * heightGap)]; norm_num
        · refine ⟨fun h => ?_, fun _ => ?_⟩
          · simp only [ite_true] at h; linarith
          · rw [ite_eq_right (by linarith : ¬ c < c - 2 * heightGap)]; norm_num
        · refine ⟨fun h => ?_, fun _ => ?_⟩
          · simp only [Bool.false_eq_true, ite_false] at h; linarith
          · rw [ite_eq_left (by linarith : c < c + 2 * heightGap)]; norm_num
        · refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
          rw [ite_eq_left (by linarith : c < c + 2 * heightGap)]; norm_num
      by_cases hEA : A ∈ E
      · rw [indicator_of_mem hEA, Finset.prod_congr rfl fun j hj => (hfac j (Finset.mem_range.1 hj)).1 (hEA.2 _), Finset.prod_const,
          Finset.card_range, ← mul_pow]
        norm_num
      · rw [indicator_of_notMem hEA]
        have : ∃ k, A.label (i k) ≠ c + (if ε k then 2 else -2) * heightGap := by
          by_contra h; push Not at h; exact hEA ⟨hA, h⟩
        obtain ⟨k, hk⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_range.2 k.2) ((hfac k.1 k.2).2 hk), mul_zero]
    · have h8 : ∀ T, val c dWin z T b A = 0 := fun T => by
        unfold val; rw [hb, indicator_of_notMem hA, mul_zero, ite_self]
      rw [indicator_of_notMem fun h => hA h.1]
      simp only [h8, mul_zero, Finset.sum_const_zero]
  -- the integrals
  have hint : ∀ T, Integrable (fun J => (∏ j ∈ T, e j) * val c dWin z T b (L2 c dWin J)) (levelLaw c) := fun T =>
    (val_int hAb hR.meas).const_mul _
  have hreal : (levelLaw c).real (L2 c dWin ⁻¹' E) = (1 / 2) ^ n * (levelLaw c).real (L2 c dWin ⁻¹' B) := by
    have e1 : ∀ {X : Set Layer}, MeasurableSet X → ∫ J, X.indicator (fun _ => (1 : ℝ)) (L2 c dWin J) ∂levelLaw c = (levelLaw c).real (L2 c dWin ⁻¹' X) := fun {X} hX => by
      rw [← integral_indicator_one (hR.meas hX)]; rfl
    rw [← e1 mE, integral_congr_ae hpt, integral_const_mul, integral_finsetSum _ fun T _ => hint T,
      Finset.sum_eq_single (∅ : Finset ℕ)]
    · have e2 : ∀ J, val c dWin z ∅ b (L2 c dWin J) = b (L2 c dWin J) := fun J => by unfold val Apart; simp
      simp only [Finset.prod_empty, one_mul, e2]
      rw [hb, e1 hB]
    · intro T _ hT
      have h8 := bd_zero hTV h1 h2 h3 h4 h5 h6 c T.card (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)) dWin dom_disk z T rfl b hAb
      rw [integral_const_mul, abs_nonpos_iff.1 h8, mul_zero]
    · intro h; exact absurd (Finset.empty_mem_powerset _) h
  show S43.signedLayerLaw dWin c E = _
  unfold S43.signedLayerLaw
  rw [Measure.map_apply hR.meas mE, Measure.map_apply hR.meas hB]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  have h9 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  rw [h9]; exact hreal

end CriticalFK.P465
