import CriticalFK.P104Meas

/-! P104: the factorization at the dyadic times above a stopping time, with a weight of the lengths. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P104
open S05

variable {γ : ℝ} {n : ℕ}

/-- The payloads of the selected cuts, and their kernels. -/
def pay (G : Fin n → S05.D → ℝ≥0∞) (v : E → Fin n → ℝ≥0 × Bool) (e : E) : ℝ≥0∞ := ∏ i, jumpPayload e (v e i) (G i)
def ker (γ : ℝ) (G : Fin n → S05.D → ℝ≥0∞) (v : E → Fin n → ℝ≥0 × Bool) (e : E) : ℝ≥0∞ := ∏ i, jumpKernel γ e (v e i) (G i)

theorem pay_le {G : Fin n → S05.D → ℝ≥0∞} (h : ∀ i d, G i d ≤ 1) (v : E → Fin n → ℝ≥0 × Bool) (e : E) : pay G v e ≤ 1 :=
  Finset.prod_le_one' fun i _ => payload_le _ _ (h i)
theorem ker_le (hγ : S04.Subcritical γ) {G : Fin n → S05.D → ℝ≥0∞} (h : ∀ i d, G i d ≤ 1) (v : E → Fin n → ℝ≥0 × Bool) (e : E) : ker γ G v e ≤ 1 :=
  Finset.prod_le_one' fun i _ => jkernel_le hγ _ _ (h i)

theorem pay_ae {P : Measure E} {G : Fin n → S05.D → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) {v : E → Fin n → ℝ≥0 × Bool} (hv : AEMeasurable v P) :
    AEMeasurable (pay G v) P := by
  obtain ⟨v', h1, h2⟩ := hv
  refine ⟨pay G v', ?_, h2.mono fun e he => by unfold pay; rw [he]⟩
  exact Finset.measurable_prod _ fun i _ => measurable_payload ((measurable_pi_apply i).comp h1) (hG i)

theorem ker_ae (hγ : S04.Subcritical γ) {P : Measure E} {G : Fin n → S05.D → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) {v : E → Fin n → ℝ≥0 × Bool}
    (hv : AEMeasurable v P) : AEMeasurable (ker γ G v) P := by
  obtain ⟨v', h1, h2⟩ := hv
  refine ⟨ker γ G v', ?_, h2.mono fun e he => by unfold ker; rw [he]⟩
  exact Finset.measurable_prod _ fun i _ => measurable_kernel hγ ((measurable_pi_apply i).comp h1) (hG i)

/-- The integral of a test against the disk law, as a function of the split. -/
def jInt (γ : ℝ) (F : MarkedD → ℝ≥0∞) (z : Split) : ℝ≥0∞ := ∫⁻ d, F d ∂J γ z

theorem measurable_jInt (hγ : S04.Subcritical γ) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) : Measurable (jInt γ F) :=
  (Measure.measurable_lintegral hF).comp (P101.measurable_J (Or.inl hγ))

theorem measurable_len (t : ℝ≥0) : Measurable fun e : E => e.lengths.val t := measurable_eval P114.measurable_lengths measurable_const

theorem len_past (t : ℝ≥0) : Measurable[lengthPast t] fun e : E => e.lengths.val t := by
  have h := (measurable_pi_apply (X := fun _ : ℝ≥0 => Split) t).comp (comap_measurable (fun e : E => stoppedPath e.lengths t))
  have e : (fun e : E => e.lengths.val t) = (fun b : ℝ≥0 → Split => b t) ∘ fun e : E => stoppedPath e.lengths t := by
    funext e; simp [stoppedPath]
  rw [e]; exact h

/-- What is asked of the tests of the factorization. -/
structure Tests (γ : ℝ) (F : MarkedD → ℝ≥0∞) (G : Fin n → S05.D → ℝ≥0∞) : Prop where
  mF : Measurable F
  iF : MarkInvariant γ F
  bF : ∀ d, F d ≤ 1
  mG : ∀ i, Measurable (G i)
  iG : ∀ i, RootInvariant γ (G i)
  bG : ∀ i d, G i d ≤ 1

/-- The data at a stopping time. -/
structure Stopped (P : Measure E) (τ : E → ℝ≥0) (A : Set E) (pick : E → Fin n → ℝ≥0 × Bool) : Prop where
  stop : IsCompletedLengthStop P τ
  event : MeasurableSet[completedStopPast P τ] A
  mpick : Measurable[completedStopPast P τ] pick
  inj : ∀ e, Function.Injective (pick e)
  sel : ∀ᵐ e ∂P, e ∈ A → Selected e (τ e) (pick e)

variable {P : Measure E} {τ : E → ℝ≥0} {A : Set E} {pick : E → Fin n → ℝ≥0 × Bool} {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

theorem slice_eq (H : Stopped P τ A pick) (T : Tests γ F G) {N k : ℕ}
    (hfac : MarkedFactorization γ P (fun _ => tk N k) (lengthPast (tk N k)))
    (hpos : ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {B : Set Split} (hB : MeasurableSet B) (hBp : B ⊆ positiveSplits) :
    (∫⁻ e in (A ∩ slice τ N k) ∩ {e : E | e.lengths.val (tk N k) ∈ B}, postValue e (tk N k) F * pay G pick e ∂P) =
      ∫⁻ e in (A ∩ slice τ N k) ∩ {e : E | e.lengths.val (tk N k) ∈ B}, jInt γ F (e.lengths.val (tk N k)) * ker γ G pick e ∂P := by
  set t := tk N k with ht
  obtain ⟨v, h1, h2, h3⟩ := slice_pick H.stop H.mpick H.inj N k
  have a1 : MeasurableSet[nullCompletion P (lengthPast t)] ((A ∩ slice τ N k) ∩ {e : E | e.lengths.val t ∈ B}) :=
    @MeasurableSet.inter _ (nullCompletion P (lengthPast t)) _ _ (slice_past H.stop H.event N k)
      ((le_sup_left : lengthPast t ≤ nullCompletion P (lengthPast t)) _ (len_past t hB))
  obtain ⟨S, b1, b2⟩ := null_version a1
  have b3 := lengthPast_le t _ b1
  have key := hfac n v h1 h2 F T.mF T.iF T.bF G T.mG T.iG T.bG S b1 (by
    filter_upwards [h3, b2, H.sel, hpos] with e c1 c2 c3 c4 he
    obtain ⟨⟨d1, d2⟩, d3⟩ := c2.2 he
    refine ⟨c4 (hBp d3), fun i => ?_⟩
    obtain ⟨-, k2⟩ := c3 d1
    obtain ⟨k3, k4, k5⟩ := k2 i
    rw [← c1 d2]
    exact ⟨k3, k4.trans ((lt_dyadic N _).le.trans (le_of_eq d2)), k5⟩)
  have e1 : (A ∩ slice τ N k) ∩ {e : E | e.lengths.val t ∈ B} =ᵐ[P] S := Filter.eventuallyEqSet_iff.2 b2
  rw [setLIntegral_congr e1, setLIntegral_congr e1]
  have e2 : ∀ᵐ e ∂P.restrict S, pick e = v e := by
    refine (ae_restrict_iff' b3).2 ?_
    filter_upwards [h3, b2] with e c1 c2 he
    exact c1 (c2.2 he).1.2
  refine (lintegral_congr_ae (e2.mono fun e he => ?_)).trans (key.trans (lintegral_congr_ae (e2.mono fun e he => ?_)))
  · simp only [pay]; rw [he]
  · simp only [ker]; rw [he]; rfl

theorem slice_test (hγ : S04.Subcritical γ) (H : Stopped P τ A pick) (T : Tests γ F G) {N k : ℕ}
    (hfac : MarkedFactorization γ P (fun _ => tk N k) (lengthPast (tk N k)))
    (hpos : ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ e in {e : E | e.lengths.val (tk N k) ∈ positiveSplits} ∩ (A ∩ slice τ N k),
        postValue e (tk N k) F * pay G pick e * ψ (e.lengths.val (tk N k)) ∂P) =
      ∫⁻ e in {e : E | e.lengths.val (tk N k) ∈ positiveSplits} ∩ (A ∩ slice τ N k),
        jInt γ F (e.lengths.val (tk N k)) * ker γ G pick e * ψ (e.lengths.val (tk N k)) ∂P := by
  set t := tk N k
  have hZ := measurable_len t
  have hpo : MeasurableSet positiveSplits :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  have hv := past_ae H.stop H.mpick
  have f1 : AEMeasurable (fun e : E => postValue e t F * pay G pick e) P := (measurable_post t T.mF).aemeasurable.mul (pay_ae T.mG hv)
  have f2 : AEMeasurable (fun e : E => jInt γ F (e.lengths.val t) * ker γ G pick e) P :=
    ((measurable_jInt hγ T.mF).comp hZ).aemeasurable.mul (ker_ae hγ T.mG hv)
  set R := {e : E | e.lengths.val t ∈ positiveSplits} ∩ (A ∩ slice τ N k)
  have key : ((P.restrict R).withDensity fun e => postValue e t F * pay G pick e).map (fun e : E => e.lengths.val t) =
      ((P.restrict R).withDensity fun e => jInt γ F (e.lengths.val t) * ker γ G pick e).map (fun e : E => e.lengths.val t) := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hZ hB, Measure.map_apply hZ hB, withDensity_apply _ (hZ hB), withDensity_apply _ (hZ hB), Measure.restrict_restrict (hZ hB)]
    have e : (fun e : E => e.lengths.val t) ⁻¹' B ∩ R = (A ∩ slice τ N k) ∩ {e : E | e.lengths.val t ∈ B ∩ positiveSplits} := by
      ext e; simp only [R, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    rw [e]; exact slice_eq H T hfac hpos (hB.inter hpo) inter_subset_right
  have h2 := congrArg (fun ν : Measure Split => ∫⁻ z, ψ z ∂ν) key
  rw [lintegral_map hψ hZ, lintegral_map hψ hZ, lintegral_withDensity_eq_lintegral_mul₀ f1.restrict (g := fun e : E => ψ (e.lengths.val t)) (hψ.comp hZ).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ f2.restrict (g := fun e : E => ψ (e.lengths.val t)) (hψ.comp hZ).aemeasurable] at h2
  exact h2

open Classical in
/-- The two integrands at the dyadic time. -/
def lhsN (F : MarkedD → ℝ≥0∞) (w : E → ℝ≥0∞) (ψ : Split → ℝ≥0∞) (τ : E → ℝ≥0) (N : ℕ) (e : E) : ℝ≥0∞ :=
  if e.lengths.val (dyadicAbove N (τ e)) ∈ positiveSplits then postValue e (dyadicAbove N (τ e)) F * w e * ψ (e.lengths.val (dyadicAbove N (τ e))) else 0
open Classical in
def rhsN (γ : ℝ) (F : MarkedD → ℝ≥0∞) (w : E → ℝ≥0∞) (ψ : Split → ℝ≥0∞) (τ : E → ℝ≥0) (N : ℕ) (e : E) : ℝ≥0∞ :=
  if e.lengths.val (dyadicAbove N (τ e)) ∈ positiveSplits then jInt γ F (e.lengths.val (dyadicAbove N (τ e))) * w e * ψ (e.lengths.val (dyadicAbove N (τ e))) else 0

theorem slice_null (hτ : IsCompletedLengthStop P τ) (N k : ℕ) : NullMeasurableSet (slice τ N k) P := by
  have := nullCompletion_ae (slice_past hτ (@MeasurableSet.univ _ (completedStopPast P τ)) N k)
  rwa [univ_inter] at this

/-- A function with a measurable formula on each slice. -/
theorem slice_glue {Y : Type*} [MeasurableSpace Y] (hτ : IsCompletedLengthStop P τ) (N : ℕ) {f : E → Y} {g : ℕ → E → Y} (hg : ∀ k, AEMeasurable (g k) P)
    (h : ∀ k, ∀ e ∈ slice τ N k, f e = g k e) : AEMeasurable f P := by
  rw [← Measure.restrict_univ (μ := P), ← iUnion_slice (τ := τ) N, aemeasurable_iUnion_iff]
  exact fun k => (hg k).restrict.congr ((ae_restrict_iff'₀ (slice_null hτ N k)).2 (.of_forall fun e he => (h k e he).symm))

theorem lhsN_slice {w : E → ℝ≥0∞} {ψ : Split → ℝ≥0∞} {N k : ℕ} {e : E} (h : e ∈ slice τ N k) : lhsN F w ψ τ N e =
    {e : E | e.lengths.val (tk N k) ∈ positiveSplits}.indicator (fun e => postValue e (tk N k) F * w e * ψ (e.lengths.val (tk N k))) e := by
  have : dyadicAbove N (τ e) = tk N k := h
  unfold lhsN; rw [this]; rfl
theorem rhsN_slice {w : E → ℝ≥0∞} {ψ : Split → ℝ≥0∞} {N k : ℕ} {e : E} (h : e ∈ slice τ N k) : rhsN γ F w ψ τ N e =
    {e : E | e.lengths.val (tk N k) ∈ positiveSplits}.indicator (fun e => jInt γ F (e.lengths.val (tk N k)) * w e * ψ (e.lengths.val (tk N k))) e := by
  have : dyadicAbove N (τ e) = tk N k := h
  unfold rhsN; rw [this]; rfl

theorem posSet (t : ℝ≥0) : MeasurableSet {e : E | e.lengths.val t ∈ positiveSplits} :=
  measurable_len t ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))

theorem lhsN_ae (hτ : IsCompletedLengthStop P τ) (N : ℕ) (hF : Measurable F) {w : E → ℝ≥0∞} (hw : AEMeasurable w P) {ψ : Split → ℝ≥0∞}
    (hψ : Measurable ψ) : AEMeasurable (lhsN F w ψ τ N) P :=
  slice_glue hτ N (fun k => (((measurable_post (tk N k) hF).aemeasurable.mul hw).mul (hψ.comp (measurable_len _)).aemeasurable).indicator (posSet _))
    fun _ _ he => lhsN_slice he
theorem rhsN_ae (hγ : S04.Subcritical γ) (hτ : IsCompletedLengthStop P τ) (N : ℕ) (hF : Measurable F) {w : E → ℝ≥0∞} (hw : AEMeasurable w P)
    {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) : AEMeasurable (rhsN γ F w ψ τ N) P :=
  slice_glue hτ N (fun k => ((((measurable_jInt hγ hF).comp (measurable_len (tk N k))).aemeasurable.mul hw).mul
    (hψ.comp (measurable_len _)).aemeasurable).indicator (posSet _)) fun _ _ he => rhsN_slice he

/-- **The factorization at the dyadic time above the stopping time.** -/
theorem dyadic_test (hγ : S04.Subcritical γ) (H : Stopped P τ A pick) (T : Tests γ F G) (N : ℕ)
    (hfac : ∀ k, MarkedFactorization γ P (fun _ => tk N k) (lengthPast (tk N k)))
    (hpos : ∀ k, ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ e in A, lhsN F (pay G pick) ψ τ N e ∂P) = ∫⁻ e in A, rhsN γ F (ker γ G pick) ψ τ N e ∂P := by
  have hA := past_null H.stop H.event
  have h1 := fun k => hA.inter (slice_null H.stop N k)
  have h2 : Pairwise (Function.onFun (AEDisjoint P) fun k => A ∩ slice τ N k) := fun j k h =>
    ((disjoint_slice (τ := τ) N h).mono inter_subset_right inter_subset_right).aedisjoint
  have h3 : A = ⋃ k, A ∩ slice τ N k := by rw [← inter_iUnion, iUnion_slice, inter_univ]
  rw [h3, lintegral_iUnion₀ h1 h2, lintegral_iUnion₀ h1 h2]
  refine tsum_congr fun k => ?_
  have e1 := fun (f g : E → ℝ≥0∞) (h : ∀ e ∈ slice τ N k, f e = g e) =>
    lintegral_congr_ae (μ := P.restrict (A ∩ slice τ N k)) ((ae_restrict_iff'₀ (h1 k)).2 (.of_forall fun e he => h e he.2))
  rw [e1 _ _ fun _ he => lhsN_slice he, e1 _ _ fun _ he => rhsN_slice he, setLIntegral_indicator (posSet _), setLIntegral_indicator (posSet _)]
  exact slice_test hγ H T (hfac k) (hpos k) hψ

end CriticalFK.P104
