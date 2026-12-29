import CriticalFK.P104Limit
import CriticalFK.P471Stops
import CriticalFK.P470Kern
import CriticalFK.P475Past
import CriticalFK.P471PostRegular

/-! P757: the factorization at `γ = 2` at the dyadic times above a stopping time of the lengths (after `P104Slice`), for one pair of tests `F`, `G`,
from the factorization of these tests at the deterministic times. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P757
open S05
open P104 (pay ker jInt Selected Tests tk slice slice_iff lt_dyadic measurable_len len_past lhsN rhsN lhsN_slice rhsN_slice posSet
  iUnion_slice disjoint_slice pay_ae pay_le)
open P470 (Agree)
open P471 (eOf)

/-- The record which knows only the lengths up to `t`. -/
def loc (t : ℝ≥0) (e : E) : E := eOf ⟨stoppedPath e.lengths t, P471.stoppedLengths_cadlag e.lengths t⟩

theorem agree_loc (t : ℝ≥0) (e : E) : Agree t e.lengths (loc t e).lengths := fun s hs => by
  show e.lengths.val s = e.lengths.val (min s t)
  rw [min_eq_left hs]

theorem loc_lt {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {t : ℝ≥0} {e : E} (h : τ e < t) : τ (loc t e) = τ e :=
  P471.stop_local hτ h (agree_loc t e)

theorem loc_iff {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {t : ℝ≥0} {e : E} : τ (loc t e) < t ↔ τ e < t :=
  ⟨fun h => by rw [← P471.stop_local hτ h (agree_loc t e).symm] at h; exact h, fun h => by rw [loc_lt hτ h]; exact h⟩

theorem measurable_loc {τ : E → ℝ≥0} (hτ : IsLengthStop τ) (t : ℝ≥0) : @Measurable E E (lengthPast t) (lengthStopPast τ) (loc t) := by
  have h1 : Measurable[lengthPast t] fun e : E => (⟨stoppedPath e.lengths t, P471.stoppedLengths_cadlag e.lengths t⟩ : LengthPath) :=
    Measurable.subtype_mk (comap_measurable _)
  have h2 : Measurable fun v : LengthPath => (τ (eOf v), stoppedPath v (τ (eOf v))) :=
    (P471.stop_meas hτ).prodMk (measurable_pi_iff.2 fun _ => P104.measurable_eval measurable_id (measurable_const.min (P471.stop_meas hτ)))
  exact measurable_comap_iff.2 (h2.comp h1)

/-- What the stopped past sees at a time before `t` is seen by the lengths up to `t`. -/
theorem loc_mem {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {t : ℝ≥0} {e : E} (h : τ e < t) {A : Set E} (hA : MeasurableSet[lengthStopPast τ] A) :
    loc t e ∈ A ↔ e ∈ A := by
  refine P475.comap_event hA ?_
  rw [loc_lt hτ h]
  exact congrArg _ (P471.stopped_agree ((agree_loc t e).mono h.le)).symm

theorem loc_eq {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {t : ℝ≥0} {e : E} (h : τ e < t) {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : E → Y} (hf : Measurable[lengthStopPast τ] f) : f (loc t e) = f e :=
  (loc_mem hτ h (hf (measurableSet_singleton (f e)))).2 rfl

theorem stop_past (τ : E → ℝ≥0) : Measurable[lengthStopPast τ] τ := (comap_measurable (fun e : E => (τ e, stoppedPath e.lengths (τ e)))).fst

theorem slice_stop (τ : E → ℝ≥0) (N k : ℕ) : MeasurableSet[lengthStopPast τ] (slice τ N k) := by
  have h : Measurable fun t : ℝ≥0 => dyadicAbove N t := by
    have : (fun t : ℝ≥0 => dyadicAbove N t) = fun t : ℝ≥0 => (((⌈(2 : ℝ) ^ N * (t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ N) := rfl
    rw [this]
    exact (measurable_from_nat (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ N)).comp
      (Nat.measurable_ceil.comp (measurable_const.mul measurable_coe_nnreal_real))
  exact (h.comp (stop_past τ)) (measurableSet_singleton _)

theorem slice_lt {τ : E → ℝ≥0} {N k : ℕ} {e : E} (h : e ∈ slice τ N k) : τ e < tk N k := (lt_dyadic N _).trans_le (le_of_eq h)

theorem slice_past {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {A : Set E} (hA : MeasurableSet[lengthStopPast τ] A) (N k : ℕ) :
    MeasurableSet[lengthPast (tk N k)] (A ∩ slice τ N k) := by
  have h1 : MeasurableSet[lengthStopPast τ] (A ∩ slice τ N k) := @MeasurableSet.inter _ (lengthStopPast τ) _ _ hA (slice_stop τ N k)
  have e : A ∩ slice τ N k = loc (tk N k) ⁻¹' (A ∩ slice τ N k) := by
    ext e
    constructor
    · intro h; exact (loc_mem hτ (slice_lt h.2) h1).2 h
    · intro h; exact (loc_mem hτ ((loc_iff hτ).1 (slice_lt h.2)) h1).1 h
  rw [e]
  exact measurable_loc hτ _ h1

/-- **The factorization of the tests `F`, `G` at the time `t`**, on the records. -/
def DetFac {n : ℕ} (P : Measure E) (t : ℝ≥0) (F : MarkedD → ℝ≥0∞) (G : Fin n → S05.D → ℝ≥0∞) : Prop :=
  ∀ pick : E → Fin n → ℝ≥0 × Bool, Measurable[lengthPast t] pick → (∀ e, Function.Injective (pick e)) →
  ∀ A : Set E, MeasurableSet[lengthPast t] A → (∀ᵐ e ∂P, e ∈ A → Selected e t (pick e)) →
  ∫⁻ e in A, postValue e t F * pay G pick e ∂P = ∫⁻ e in A, jInt 2 F (e.lengths.val t) * ker 2 G pick e ∂P

/-- The data at a stopping time. -/
structure Stopd {n : ℕ} (P : Measure E) (τ : E → ℝ≥0) (A : Set E) (pick : E → Fin n → ℝ≥0 × Bool) : Prop where
  stop : IsLengthStop τ
  event : MeasurableSet[lengthStopPast τ] A
  mpick : Measurable[lengthStopPast τ] pick
  inj : ∀ e, Function.Injective (pick e)
  sel : ∀ᵐ e ∂P, e ∈ A → Selected e (τ e) (pick e)

variable {n : ℕ} {P : Measure E} {τ : E → ℝ≥0} {A : Set E} {pick : E → Fin n → ℝ≥0 × Bool} {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

theorem stopPast_le (hτ : IsLengthStop τ) : lengthStopPast τ ≤ (instMeasurableSpaceExploration : MeasurableSpace E) := (P475.pst_stop hτ).le
theorem Stopd.mA (H : Stopd P τ A pick) : MeasurableSet A := stopPast_le H.stop _ H.event
theorem Stopd.mp (H : Stopd P τ A pick) : Measurable pick := H.mpick.mono (stopPast_le H.stop) le_rfl
theorem Stopd.ms (H : Stopd P τ A pick) (N k : ℕ) : MeasurableSet (slice τ N k) := stopPast_le H.stop _ (slice_stop τ N k)

theorem jInt_meas (hF : Measurable F) : Measurable (jInt 2 F) := (Measure.measurable_lintegral hF).comp (P101.measurable_J (Or.inr rfl))

theorem measurable_ker (hG : ∀ i, Measurable (G i)) {v : E → Fin n → ℝ≥0 × Bool} (hv : Measurable v) : Measurable (ker 2 G v) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  have h1 : Measurable fun e : E => |sideValue (jump e.lengths (v e i).1) (v e i).2| :=
    (P104.measurable_sideJump P114.measurable_lengths ((measurable_pi_apply i).comp hv)).abs
  exact (Measure.measurable_lintegral (hG i)).comp ((P101.measurable_K (Or.inr rfl)).comp h1)

theorem ker_le {G : Fin n → S05.D → ℝ≥0∞} (h : ∀ i d, G i d ≤ 1) (v : E → Fin n → ℝ≥0 × Bool) (e : E) : ker 2 G v e ≤ 1 :=
  Finset.prod_le_one fun i _ => by
    unfold jumpKernel
    refine (lintegral_mono (h i)).trans ?_
    rw [lintegral_one]; exact P101.K_le (Or.inr rfl) _

theorem jInt_le (h : ∀ d, F d ≤ 1) (z : Split) : jInt 2 F z ≤ 1 := by
  refine (lintegral_mono h).trans ?_
  rw [lintegral_one]; exact P470.J_le z

theorem slice_eq (H : Stopd P τ A pick) {N k : ℕ} (hfac : DetFac P (tk N k) F G)
    (hpos : ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {B : Set Split} (hB : MeasurableSet B) (hBp : B ⊆ positiveSplits) :
    (∫⁻ e in (A ∩ slice τ N k) ∩ {e : E | e.lengths.val (tk N k) ∈ B}, postValue e (tk N k) F * pay G pick e ∂P) =
      ∫⁻ e in (A ∩ slice τ N k) ∩ {e : E | e.lengths.val (tk N k) ∈ B}, jInt 2 F (e.lengths.val (tk N k)) * ker 2 G pick e ∂P := by
  set t := tk N k with ht
  have a1 : MeasurableSet[lengthPast t] ((A ∩ slice τ N k) ∩ {e : E | e.lengths.val t ∈ B}) :=
    @MeasurableSet.inter _ (lengthPast t) _ _ (slice_past H.stop H.event N k) (len_past t hB)
  have hv : ∀ e ∈ slice τ N k, pick (loc t e) = pick e := fun e he => loc_eq H.stop (slice_lt he) H.mpick
  have key := hfac (pick ∘ loc t) (H.mpick.comp (measurable_loc H.stop t)) (fun e => H.inj _) _ a1 (by
    filter_upwards [H.sel, hpos] with e c3 c4 he
    obtain ⟨⟨d1, d2⟩, d3⟩ := he
    refine ⟨c4 (hBp d3), fun i => ?_⟩
    obtain ⟨-, k2⟩ := c3 d1
    obtain ⟨k3, k4, k5⟩ := k2 i
    show 0 < (pick (loc t e) i).1 ∧ (pick (loc t e) i).1 ≤ t ∧ sideValue (jump e.lengths (pick (loc t e) i).1) (pick (loc t e) i).2 ≠ 0
    rw [hv e d2]
    exact ⟨k3, k4.trans (slice_lt d2).le, k5⟩)
  have b3 := P104.lengthPast_le t _ a1
  refine (setLIntegral_congr_fun b3 fun e he => ?_).trans (key.trans (setLIntegral_congr_fun b3 fun e he => ?_))
  · simp only [pay, Function.comp_apply]; rw [hv e he.1.2]
  · simp only [P104.ker, Function.comp_apply]; rw [hv e he.1.2]

theorem slice_test (H : Stopd P τ A pick) (T : Tests 2 F G) {N k : ℕ} (hfac : DetFac P (tk N k) F G)
    (hpos : ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ e in {e : E | e.lengths.val (tk N k) ∈ positiveSplits} ∩ (A ∩ slice τ N k),
        postValue e (tk N k) F * pay G pick e * ψ (e.lengths.val (tk N k)) ∂P) =
      ∫⁻ e in {e : E | e.lengths.val (tk N k) ∈ positiveSplits} ∩ (A ∩ slice τ N k),
        jInt 2 F (e.lengths.val (tk N k)) * ker 2 G pick e * ψ (e.lengths.val (tk N k)) ∂P := by
  set t := tk N k
  have hZ := measurable_len t
  have hpo : MeasurableSet positiveSplits := P104.isOpen_positive.measurableSet
  have f1 : AEMeasurable (fun e : E => postValue e t F * pay G pick e) P := (P104.measurable_post t T.mF).aemeasurable.mul (pay_ae T.mG H.mp.aemeasurable)
  have f2 : AEMeasurable (fun e : E => jInt 2 F (e.lengths.val t) * ker 2 G pick e) P :=
    (((jInt_meas T.mF).comp hZ).mul (measurable_ker T.mG H.mp)).aemeasurable
  set R := {e : E | e.lengths.val t ∈ positiveSplits} ∩ (A ∩ slice τ N k)
  have key : ((P.restrict R).withDensity fun e => postValue e t F * pay G pick e).map (fun e : E => e.lengths.val t) =
      ((P.restrict R).withDensity fun e => jInt 2 F (e.lengths.val t) * ker 2 G pick e).map (fun e : E => e.lengths.val t) := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hZ hB, Measure.map_apply hZ hB, withDensity_apply _ (hZ hB), withDensity_apply _ (hZ hB), Measure.restrict_restrict (hZ hB)]
    have e : (fun e : E => e.lengths.val t) ⁻¹' B ∩ R = (A ∩ slice τ N k) ∩ {e : E | e.lengths.val t ∈ B ∩ positiveSplits} := by
      ext e; simp only [R, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    rw [e]; exact slice_eq H hfac hpos (hB.inter hpo) inter_subset_right
  have h2 := congrArg (fun ν : Measure Split => ∫⁻ z, ψ z ∂ν) key
  rw [lintegral_map hψ hZ, lintegral_map hψ hZ, lintegral_withDensity_eq_lintegral_mul₀ f1.restrict (g := fun e : E => ψ (e.lengths.val t)) (hψ.comp hZ).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ f2.restrict (g := fun e : E => ψ (e.lengths.val t)) (hψ.comp hZ).aemeasurable] at h2
  exact h2

/-- A function with a measurable formula on each slice. -/
theorem slice_glue {Y : Type*} [MeasurableSpace Y] (hτ : IsLengthStop τ) (N : ℕ) {f : E → Y} {g : ℕ → E → Y} (hg : ∀ k, AEMeasurable (g k) P)
    (h : ∀ k, ∀ e ∈ slice τ N k, f e = g k e) : AEMeasurable f P := by
  rw [← Measure.restrict_univ (μ := P), ← iUnion_slice (τ := τ) N, aemeasurable_iUnion_iff]
  exact fun k => (hg k).restrict.congr ((ae_restrict_iff' (stopPast_le hτ _ (slice_stop τ N k))).2 (.of_forall fun e he => (h k e he).symm))

theorem lhsN_ae (hτ : IsLengthStop τ) (N : ℕ) (hF : Measurable F) {w : E → ℝ≥0∞} (hw : AEMeasurable w P) {ψ : Split → ℝ≥0∞}
    (hψ : Measurable ψ) : AEMeasurable (lhsN F w ψ τ N) P :=
  slice_glue hτ N (fun k => (((P104.measurable_post (tk N k) hF).aemeasurable.mul hw).mul (hψ.comp (measurable_len _)).aemeasurable).indicator (posSet _))
    fun _ _ he => lhsN_slice he
theorem rhsN_ae (hτ : IsLengthStop τ) (N : ℕ) (hF : Measurable F) {w : E → ℝ≥0∞} (hw : AEMeasurable w P)
    {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) : AEMeasurable (rhsN 2 F w ψ τ N) P :=
  slice_glue hτ N (fun k => ((((jInt_meas hF).comp (measurable_len (tk N k))).aemeasurable.mul hw).mul
    (hψ.comp (measurable_len _)).aemeasurable).indicator (posSet _)) fun _ _ he => rhsN_slice he

/-- **The factorization at the dyadic time above the stopping time.** -/
theorem dyadic_test (H : Stopd P τ A pick) (T : Tests 2 F G) (N : ℕ) (hfac : ∀ k, DetFac P (tk N k) F G)
    (hpos : ∀ k, ∀ᵐ e ∂P, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)) {ψ : Split → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ e in A, lhsN F (pay G pick) ψ τ N e ∂P) = ∫⁻ e in A, rhsN 2 F (ker 2 G pick) ψ τ N e ∂P := by
  have h1 := fun k => H.mA.inter (H.ms N k)
  have h2 : Pairwise (Function.onFun Disjoint fun k => A ∩ slice τ N k) := fun j k h =>
    (disjoint_slice (τ := τ) N h).mono inter_subset_right inter_subset_right
  have h3 : A = ⋃ k, A ∩ slice τ N k := by rw [← inter_iUnion, iUnion_slice, inter_univ]
  rw [h3, lintegral_iUnion h1 h2, lintegral_iUnion h1 h2]
  refine tsum_congr fun k => ?_
  have e1 := fun (f g : E → ℝ≥0∞) (h : ∀ e ∈ slice τ N k, f e = g e) =>
    setLIntegral_congr_fun (μ := P) (h1 k) fun e he => h e he.2
  rw [e1 _ _ fun _ he => lhsN_slice he, e1 _ _ fun _ he => rhsN_slice he, setLIntegral_indicator (posSet _), setLIntegral_indicator (posSet _)]
  exact slice_test H T (hfac k) (hpos k) hψ

end CriticalFK.P757
