import CriticalFK.P757Corner
import CriticalFK.P757Stop
import CriticalFK.P757Payload

/-! P757: the factorization at a deterministic time passes from near branches `Xn n` to the branch `X`, when on one sample space the lengths differ
by a constant `δ n → 0` up to the time, the payloads agree, the test of the remaining disk converges, and no mass is lost above each level `η` of the
total length. The past is transferred exactly: subtract `δ n` from the lengths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P757
open S05
open P104 (pay ker jInt Selected Tests measurable_len len_past posSet pay_ae pay_le)

/-- Subtract a constant from the lengths. -/
def sft (q : Split) (e : E) : E := { e with lengths := ⟨fun t => e.lengths.val t - q, e.lengths.2.sub IsCadlag.const⟩ }

theorem sft_val (q : Split) (e : E) (s : ℝ≥0) : (sft q e).lengths.val s = e.lengths.val s - q := rfl

theorem measurable_sft (q : Split) (t : ℝ≥0) : @Measurable E E (lengthPast t) (lengthPast t) (sft q) := by
  refine measurable_comap_iff.2 ?_
  have h0 : Measurable fun x : Split => x - q := (continuous_id.sub continuous_const).measurable
  have h : Measurable fun z : ℝ≥0 → Split => fun s => z s - q := measurable_pi_iff.2 fun s => h0.comp (measurable_pi_apply s)
  exact h.comp (comap_measurable fun e : E => stoppedPath e.lengths t)

theorem sft_stopped {q : Split} {t : ℝ≥0} {e e' : E} (h : ∀ s ≤ t, e'.lengths.val s = e.lengths.val s + q) :
    stoppedPath (sft q e').lengths t = stoppedPath e.lengths t := by
  funext s
  show e'.lengths.val (min s t) - q = e.lengths.val (min s t)
  rw [h _ (min_le_right _ _), add_sub_cancel_right]

theorem sft_mem {q : Split} {t : ℝ≥0} {e e' : E} (h : ∀ s ≤ t, e'.lengths.val s = e.lengths.val s + q) {A : Set E}
    (hA : MeasurableSet[lengthPast t] A) : sft q e' ∈ A ↔ e ∈ A := P475.comap_event hA (sft_stopped h)

theorem sft_eq {q : Split} {t : ℝ≥0} {e e' : E} (h : ∀ s ≤ t, e'.lengths.val s = e.lengths.val s + q) {Y : Type} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : E → Y} (hf : Measurable[lengthPast t] f) : f (sft q e') = f e :=
  (sft_mem h (hf (measurableSet_singleton (f e)))).2 rfl

variable {n : ℕ}

/-- The selection is a selection of jumps up to `t`; the length past up to `t` sees this. -/
def SelSet (t : ℝ≥0) (pick : E → Fin n → ℝ≥0 × Bool) : Set E :=
  {e | ∀ i, 0 < (pick e i).1 ∧ (pick e i).1 ≤ t ∧ sideValue (jump (loc t e).lengths (pick e i).1) (pick e i).2 ≠ 0}

theorem measurable_sel (t : ℝ≥0) {pick : E → Fin n → ℝ≥0 × Bool} (hp : Measurable[lengthPast t] pick) :
    MeasurableSet[lengthPast t] (SelSet t pick) := by
  let _ : MeasurableSpace E := lengthPast t
  have h1 : Measurable fun e : E => (loc t e).lengths := Measurable.subtype_mk (comap_measurable fun e : E => stoppedPath e.lengths t)
  have h2 : ∀ i, Measurable fun e => pick e i := fun i => (measurable_pi_apply i).comp hp
  have e : SelSet t pick = ⋂ i, ({e | 0 < (pick e i).1} ∩ ({e | (pick e i).1 ≤ t} ∩
      {e : E | sideValue (jump (loc t e).lengths (pick e i).1) (pick e i).2 = 0}ᶜ)) := by
    ext e; simp [SelSet]
  rw [e]
  exact .iInter fun i => (measurableSet_lt measurable_const (h2 i).fst).inter ((measurableSet_le (h2 i).fst measurable_const).inter
    (measurableSet_eq_fun (P104.measurable_sideJump h1 (h2 i)) measurable_const).compl)

theorem loc_jump (t : ℝ≥0) (e : E) {r : ℝ≥0} (h : r ≤ t) : jump (loc t e).lengths r = jump e.lengths r := ((agree_loc t e).jump h).symm

/-- The length at `t` is positive, with total more than `η`. -/
def Lev (t : ℝ≥0) (η : ℝ) : Set E := {e | e.lengths.val t ∈ positiveSplits} ∩ {e | η < total (e.lengths.val t)}

theorem lev_past (t : ℝ≥0) (η : ℝ) : MeasurableSet[lengthPast t] (Lev t η) :=
  @MeasurableSet.inter _ (lengthPast t) _ _ (len_past t P104.isOpen_positive.measurableSet)
    ((len_past t) (measurableSet_lt measurable_const (measurable_fst.add measurable_snd) : MeasurableSet {z : Split | η < total z}))

/-- Alive at `t`, with total more than `η`. -/
def Alive (t : ℝ≥0) (η : ℝ) : Set E := {e | Survives e t ∧ η < total (e.lengths.val t)}

theorem measurable_alive (t : ℝ≥0) (η : ℝ) : MeasurableSet (Alive t η) :=
  (P114.measurableSet_survives t).inter ((measurable_len t) (measurableSet_lt measurable_const (measurable_fst.add measurable_snd) :
    MeasurableSet {z : Split | η < total z}))

/-- The factorization of the tests at `t` on a sample space. -/
def DetOn {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → E) (t : ℝ≥0) (F : MarkedD → ℝ≥0∞) (G : Fin n → S05.D → ℝ≥0∞) : Prop :=
  ∀ pick : E → Fin n → ℝ≥0 × Bool, Measurable[lengthPast t] pick → (∀ e, Function.Injective (pick e)) →
  ∀ A : Set E, MeasurableSet[lengthPast t] A → (∀ᵐ w ∂ν, X w ∈ A → Selected (X w) t (pick (X w))) →
  ∫⁻ w in X ⁻¹' A, postValue (X w) t F * pay G pick (X w) ∂ν = ∫⁻ w in X ⁻¹' A, jInt 2 F ((X w).lengths.val t) * ker 2 G pick (X w) ∂ν

/-- The near branches. -/
structure Near {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → E) (Xn : ℕ → Ω → E) (δ : ℕ → Split) (t : ℝ≥0) : Prop where
  mX : AEMeasurable X ν
  mXn : ∀ k, AEMeasurable (Xn k) ν
  lim : Tendsto δ atTop (𝓝 0)
  pos : ∀ᵐ w ∂ν, Survives (X w) t → (X w).lengths.val t ∈ positiveSplits
  dead : ∀ᵐ w ∂ν, (X w).lengths.val t ∈ positiveSplits → Survives (X w) t
  deadn : ∀ᵐ w ∂ν, ∀ k, (Xn k w).lengths.val t ∈ positiveSplits → Survives (Xn k w) t
  shift : ∀ᵐ w ∂ν, Survives (X w) t → ∀ᶠ k in atTop, ∀ s ≤ t, (Xn k w).lengths.val s = (X w).lengths.val s + δ k
  payl : ∀ᵐ w ∂ν, Survives (X w) t → ∀ᶠ k in atTop, ∀ (r : ℝ≥0) (i : Bool), 0 < r → r ≤ t → sideValue (jump (X w).lengths r) i ≠ 0 →
    ∀ G : S05.D → ℝ≥0∞, jumpPayload (Xn k w) (r, i) G = jumpPayload (X w) (r, i) G
  mass : ∀ η : ℝ, 0 < η → Tendsto (fun k => ν (Xn k ⁻¹' Alive t η)) atTop (𝓝 (ν (X ⁻¹' Alive t η)))

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → E} {Xn : ℕ → Ω → E} {δ : ℕ → Split} {t : ℝ≥0}

/-- Above the level `η` the integrals converge. -/
theorem cut_limit (H : Near ν X Xn δ t) {A : Set E} (hA : MeasurableSet[lengthPast t] A) {η : ℝ} (hη : 0 < η) {u : ℕ → Ω → ℝ≥0∞} {u₀ : Ω → ℝ≥0∞}
    (hu : ∀ k, AEMeasurable (u k) ν) (h1 : ∀ k w, u k w ≤ 1)
    (hl : ∀ᵐ w ∂ν, Survives (X w) t → X w ∈ A → Tendsto (fun k => u k w) atTop (𝓝 (u₀ w))) :
    Tendsto (fun k => ∫⁻ w in Xn k ⁻¹' (sft (δ k) ⁻¹' A ∩ Lev t η), u k w ∂ν) atTop (𝓝 (∫⁻ w in X ⁻¹' (A ∩ Lev t η), u₀ w ∂ν)) := by
  have hle := P104.lengthPast_le t
  have mB : MeasurableSet (A ∩ Lev t η) := (hle _ hA).inter (hle _ (lev_past t η))
  have mBn : ∀ k, MeasurableSet (sft (δ k) ⁻¹' A ∩ Lev t η) := fun k => (hle _ (measurable_sft (δ k) t hA)).inter (hle _ (lev_past t η))
  have nB : NullMeasurableSet (X ⁻¹' (A ∩ Lev t η)) ν := H.mX.nullMeasurableSet_preimage mB
  have nBn := fun k => (H.mXn k).nullMeasurableSet_preimage (mBn k)
  simp only [← lintegral_indicator₀ nB, ← fun k => lintegral_indicator₀ (nBn k)]
  refine lint_limit (S := fun k => Xn k ⁻¹' Alive t η) (S₀ := X ⁻¹' Alive t η) (fun k => (hu k).indicator₀ (nBn k))
    (fun k => (H.mXn k).nullMeasurableSet_preimage (measurable_alive t η)) (H.mX.nullMeasurableSet_preimage (measurable_alive t η)) ?_ ?_ ?_ (H.mass η hη)
  · intro k
    filter_upwards [H.deadn] with w hw
    by_cases h : w ∈ Xn k ⁻¹' (sft (δ k) ⁻¹' A ∩ Lev t η)
    · rw [indicator_of_mem h, indicator_of_mem (show w ∈ Xn k ⁻¹' Alive t η from ⟨hw k h.2.1, h.2.2⟩)]
      exact h1 k w
    · rw [indicator_of_notMem h]; exact zero_le
  · filter_upwards [H.dead] with w hw hn
    exact indicator_of_notMem (fun h : w ∈ X ⁻¹' (A ∩ Lev t η) => hn ⟨hw h.2.1, h.2.2⟩) _
  · filter_upwards [H.pos, H.deadn, H.shift, hl] with w a1 a2 a3 a4 hw
    obtain ⟨hs, hη'⟩ : Survives (X w) t ∧ η < total ((X w).lengths.val t) := hw
    have b1 : Tendsto (fun k => (X w).lengths.val t + δ k) atTop (𝓝 ((X w).lengths.val t)) := by
      simpa using H.lim.const_add ((X w).lengths.val t)
    have ho : IsOpen (positiveSplits ∩ {z : Split | η < total z}) :=
      P104.isOpen_positive.inter (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
    have b2 : ∀ᶠ k in atTop, Xn k w ∈ Lev t η := by
      filter_upwards [b1.eventually (ho.mem_nhds ⟨a1 hs, hη'⟩), a3 hs] with k c1 c2
      rw [← c2 t le_rfl] at c1; exact c1
    refine ⟨b2.mono fun k hk => ⟨a2 k hk.1, hk.2⟩, ?_⟩
    by_cases hAw : X w ∈ A
    · rw [indicator_of_mem (show w ∈ X ⁻¹' (A ∩ Lev t η) from ⟨hAw, a1 hs, hη'⟩)]
      refine (a4 hs hAw).congr' ?_
      filter_upwards [b2, a3 hs] with k c1 c2
      exact (indicator_of_mem (show w ∈ Xn k ⁻¹' (sft (δ k) ⁻¹' A ∩ Lev t η) from ⟨(sft_mem c2 hA).2 hAw, c1⟩) _).symm
    · rw [indicator_of_notMem (fun h : w ∈ X ⁻¹' (A ∩ Lev t η) => hAw h.1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [a3 hs] with k c2
      exact (indicator_of_notMem (fun h : w ∈ Xn k ⁻¹' (sft (δ k) ⁻¹' A ∩ Lev t η) => hAw ((sft_mem c2 hA).1 h.1)) _).symm

variable {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

/-- **The factorization at `t` passes to the limit.** -/
theorem det_limit (H : Near ν X Xn δ t) (T : Tests 2 F G) (hF : ∀ᵐ w ∂ν, Survives (X w) t →
      Tendsto (fun k => postValue (Xn k w) t F) atTop (𝓝 (postValue (X w) t F))) (hJ : ContinuousOn (jInt 2 F) positiveSplits)
    (hfac : ∀ k, DetOn ν (Xn k) t F G) : DetOn ν X t F G := by
  intro pick hp hinj A hA hsel
  have hle := P104.lengthPast_le t
  have mp : Measurable pick := hp.mono hle le_rfl
  set A' : Set E := A ∩ SelSet t pick
  have hA' : MeasurableSet[lengthPast t] A' := @MeasurableSet.inter _ (lengthPast t) _ _ hA (measurable_sel t hp)
  let pk : ℕ → E → Fin n → ℝ≥0 × Bool := fun k => pick ∘ sft (δ k)
  have hpk : ∀ k, Measurable[lengthPast t] (pk k) := fun k => hp.comp (measurable_sft (δ k) t)
  have mpk : ∀ k, Measurable (pk k) := fun k => (hpk k).mono hle le_rfl
  -- the payloads and the kernels agree for `k` large
  have hpay : ∀ᵐ w ∂ν, Survives (X w) t → X w ∈ A' → ∀ᶠ k in atTop, pay G (pk k) (Xn k w) = pay G pick (X w) := by
    filter_upwards [H.shift, H.payl] with w a1 a2 hs hw
    filter_upwards [a1 hs, a2 hs] with k b1 b2
    unfold pay
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show pk k (Xn k w) = pick (X w) from sft_eq b1 hp]
    obtain ⟨c1, c2, c3⟩ := hw.2 i
    rw [loc_jump t _ c2] at c3
    exact b2 _ _ c1 c2 c3 _
  have hker : ∀ᵐ w ∂ν, Survives (X w) t → X w ∈ A' → ∀ᶠ k in atTop, ker 2 G (pk k) (Xn k w) = ker 2 G pick (X w) := by
    filter_upwards [H.shift] with w a1 hs hw
    filter_upwards [a1 hs] with k b1
    unfold P104.ker
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show pk k (Xn k w) = pick (X w) from sft_eq b1 hp]
    obtain ⟨c1, c2, -⟩ := hw.2 i
    exact kernel_eq b1 c1 c2 _
  have top1 : ∀ {x : ℝ≥0∞}, x ≤ 1 → x ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  -- above the level `η`
  have key : ∀ η : ℝ, 0 < η → ∫⁻ w in X ⁻¹' (A' ∩ Lev t η), postValue (X w) t F * pay G pick (X w) ∂ν =
      ∫⁻ w in X ⁻¹' (A' ∩ Lev t η), jInt 2 F ((X w).lengths.val t) * ker 2 G pick (X w) ∂ν := by
    intro η hη
    have l1 := cut_limit H hA' hη (u := fun k w => postValue (Xn k w) t F * pay G (pk k) (Xn k w)) (u₀ := fun w => postValue (X w) t F * pay G pick (X w))
      (fun k => ((P104.measurable_post t T.mF).comp_aemeasurable (H.mXn k)).mul ((pay_ae T.mG (mpk k).aemeasurable).comp_aemeasurable (H.mXn k)))
      (fun k w => mul_le_one' (P104.post_le T.bF _ _) (pay_le T.bG _ _)) (by
        filter_upwards [hF, hpay] with w a1 a2 hs hw
        refine (ENNReal.Tendsto.mul_const (b := pay G pick (X w)) (a1 hs) (Or.inr (top1 (pay_le T.bG _ _)))).congr' ?_
        filter_upwards [a2 hs hw] with k hk
        rw [hk])
    have l2 := cut_limit H hA' hη (u := fun k w => jInt 2 F ((Xn k w).lengths.val t) * ker 2 G (pk k) (Xn k w))
      (u₀ := fun w => jInt 2 F ((X w).lengths.val t) * ker 2 G pick (X w))
      (fun k => (((jInt_meas T.mF).comp (measurable_len t)).comp_aemeasurable (H.mXn k)).mul ((measurable_ker T.mG (mpk k)).comp_aemeasurable (H.mXn k)))
      (fun k w => mul_le_one' (jInt_le T.bF _) (ker_le T.bG _ _)) (by
        filter_upwards [H.pos, H.shift, hker] with w a0 a1 a2 hs hw
        have b1 : Tendsto (fun k => (X w).lengths.val t + δ k) atTop (𝓝 ((X w).lengths.val t)) := by
          simpa using H.lim.const_add ((X w).lengths.val t)
        have b2 := (hJ.continuousAt (P104.isOpen_positive.mem_nhds (a0 hs))).tendsto.comp b1
        refine (ENNReal.Tendsto.mul_const (b := ker 2 G pick (X w)) b2 (Or.inr (top1 (ker_le T.bG _ _)))).congr' ?_
        filter_upwards [a1 hs, a2 hs hw] with k h1 h2
        simp only [Function.comp_apply]
        rw [h2, h1 t le_rfl])
    refine tendsto_nhds_unique l1 (l2.congr fun k => (hfac k (pk k) (hpk k) (fun e => hinj _) _
      (@MeasurableSet.inter _ (lengthPast t) _ _ (measurable_sft (δ k) t hA') (lev_past t η)) ?_).symm)
    filter_upwards [H.deadn] with w hw hm
    refine ⟨hw k hm.2.1, fun i => ?_⟩
    obtain ⟨c1, c2, c3⟩ := hm.1.2 i
    refine ⟨c1, c2, ?_⟩
    rw [loc_jump t _ c2] at c3
    rwa [jump_shift (v := (Xn k w).lengths) (v' := (sft (δ k) (Xn k w)).lengths) (T := t) (q := -δ k)
      (fun s _ => by rw [sft_val, sub_eq_add_neg]) c1 c2] at c3
  -- the levels exhaust the event
  have hN : NullMeasurableSet (X ⁻¹' A) ν := H.mX.nullMeasurableSet_preimage (hle _ hA)
  have mL : ∀ m : ℕ, NullMeasurableSet (X ⁻¹' (A' ∩ Lev t (1 / ((m : ℝ) + 1)))) ν := fun m =>
    H.mX.nullMeasurableSet_preimage ((hle _ hA').inter (hle _ (lev_past t _)))
  have ex : ∀ v : Ω → ℝ≥0∞, AEMeasurable v ν → (∀ w, v w ≤ 1) →
      Tendsto (fun m : ℕ => ∫⁻ w in X ⁻¹' (A' ∩ Lev t (1 / ((m : ℝ) + 1))), v w ∂ν) atTop (𝓝 (∫⁻ w in X ⁻¹' A, v w ∂ν)) := by
    intro v hv hv1
    have := P104.one_limit (μ := ν) hN 1 (a := fun m => (X ⁻¹' (A' ∩ Lev t (1 / ((m : ℝ) + 1)))).indicator v) (b := v)
      (fun m => hv.indicator₀ (mL m)) (fun m w => (indicator_le_self' (fun _ _ => zero_le) w).trans (by simpa using hv1 w)) (by
        filter_upwards [hsel, H.pos] with w a1 a2 hw
        obtain ⟨b1, b2⟩ := a1 hw
        have b3 := a2 b1
        have b4 : 0 < total ((X w).lengths.val t) := add_pos b3.1 b3.2
        have b5 : X w ∈ A' := ⟨hw, fun i => by rw [loc_jump t _ (b2 i).2.1]; exact b2 i⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds b4)] with m hm
        exact (indicator_of_mem (show w ∈ X ⁻¹' (A' ∩ Lev t (1 / ((m : ℝ) + 1))) from ⟨b5, b3, hm⟩) v).symm)
    refine this.congr fun m => ?_
    have hsub : X ⁻¹' (A' ∩ Lev t (1 / ((m : ℝ) + 1))) ⊆ X ⁻¹' A := fun w hw => hw.1.1
    rw [← lintegral_indicator₀ hN, ← lintegral_indicator₀ (mL m), indicator_indicator, inter_eq_right.2 hsub]
  have e1 := ex (fun w => postValue (X w) t F * pay G pick (X w))
    (((P104.measurable_post t T.mF).comp_aemeasurable H.mX).mul ((pay_ae T.mG mp.aemeasurable).comp_aemeasurable H.mX))
    fun w => mul_le_one' (P104.post_le T.bF _ _) (pay_le T.bG _ _)
  have e2 := ex (fun w => jInt 2 F ((X w).lengths.val t) * ker 2 G pick (X w))
    ((((jInt_meas T.mF).comp (measurable_len t)).comp_aemeasurable H.mX).mul ((measurable_ker T.mG mp).comp_aemeasurable H.mX))
    fun w => mul_le_one' (jInt_le T.bF _) (ker_le T.bG _ _)
  exact tendsto_nhds_unique e1 (e2.congr fun m => (key _ (by positivity)).symm)

end CriticalFK.P757
