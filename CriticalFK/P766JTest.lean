import CriticalFK.P766JSep
import CriticalFK.P470Full
import CriticalFK.P470An

/-! Copy of `P470Test` for the path `jumpReadout` (P766).
P470: the tests, and the law of the remaining disk at a time which is read from the path of the lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

/-- The exploration and the lengths of a sample. -/
abbrev ex (w : MarkedD × Fld dWin) : E := (bR w).exploration
abbrev Ln (w : MarkedD × Fld dWin) : LengthPath := (ex w).lengths

/-! ### The remaining disk as a function of the time -/

section Right
variable {h : HField} {d : MarkedD} {g : Geometry}

/-- The canonical field of the remaining disk is continuous from the right. -/
theorem post_right (R : RawOK h d g) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {t : ℝ≥0} {tn : ℕ → ℝ≥0} (ht : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n) :
    Tendsto (fun n => postValue (pinchRun 2 d g) (tn n) (ctest 2 Φ)) atTop (𝓝 (postValue (pinchRun 2 d g) t (ctest 2 Φ))) := by
  by_cases h0 : (t : ℝ≥0∞) < duration 2 d g
  · have h1 : ∀ᶠ n in atTop, (tn n : ℝ≥0∞) < duration 2 d g := ((ENNReal.continuous_coe.tendsto t).comp ht).eventually (gt_mem_nhds h0)
    rw [post_ctest R h0]
    let sn : ℕ → ℝ≥0 := fun n => if (tn n : ℝ≥0∞) < duration 2 d g then tn n else t
    have e1 : ∀ᶠ n in atTop, tn n = sn n := h1.mono fun n hn => (ite_eq_left hn).symm
    have l1 : ∀ n, t ≤ sn n := fun n => by simp only [sn]; split_ifs; exacts [hle n, le_rfl]
    have l2 : ∀ n, (sn n : ℝ≥0∞) < duration 2 d g := fun n => by simp only [sn]; split_ifs with hn; exacts [hn, h0]
    have h2 := P104.completeAt_tendsto (ht.congr' e1) l1 h0 l2
    have h5 := P104.pairJ_tendsto fun φ => cn_tendsto R.marks R.fin R.fine h2 (fun n => P103.completeAt_mono 2 d g (l1 n) (l2 n)) φ
    refine (ENNReal.tendsto_coe.2 ((Φ.continuous.tendsto _).comp h5)).congr' ?_
    filter_upwards [e1] with n hn
    rw [hn, post_ctest R (l2 n)]; rfl
  · rw [post_dead h0]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [post_dead]
    exact fun hc => h0 ((ENNReal.coe_le_coe.2 (hle n)).trans_lt hc)

end Right

theorem post_countable {T : Type*} [MeasurableSpace T] {e : T → E} {r : T → ℝ≥0} (he : Measurable e) (hr : Measurable r) (hc : (range r).Countable)
    {F : MarkedD → ℝ≥0∞} (hF : Measurable F) : Measurable fun x => postValue (e x) (r x) F := by
  intro B hB
  have e1 : (fun x => postValue (e x) (r x) F) ⁻¹' B = ⋃ v ∈ range r, (r ⁻¹' {v} ∩ (fun x => postValue (e x) v F) ⁻¹' B) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨r x, ⟨x, rfl⟩, rfl, h⟩, fun ⟨v, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e1]
  refine MeasurableSet.biUnion hc fun v _ => (hr (measurableSet_singleton _)).inter ?_
  exact ((P104.measurable_post v hF).comp he) hB

theorem Hyp.aem_ex (_ : Hyp) {z : ℝ × ℝ} (hz : Typ z) : AEMeasurable ex (sL z) := P231.measurable_explore.comp_aemeasurable hz.meas
theorem Hyp.aem_ln (_ : Hyp) {z : ℝ × ℝ} (hz : Typ z) : AEMeasurable Ln (sL z) := aem_len hz.meas

/-- The remaining disk at a time read from the path is measurable. -/
theorem Hyp.aem_post (H : Hyp) {z : ℝ × ℝ} (T : Typ z) {τ : LengthPath → ℝ≥0} (hτ : Measurable τ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    AEMeasurable (fun w => postValue (ex w) (τ (Ln w)) (ctest 2 Φ)) (sL z) := by
  have hE := H.aem_ex T
  have hL := H.aem_ln T
  let g : ℕ → MarkedD × Fld dWin → ℝ≥0∞ := fun n w => postValue (ex w) (P114.up n (τ (Ln w))) (ctest 2 Φ)
  have hg : ∀ n, AEMeasurable (g n) (sL z) := fun n => by
    have m : Measurable fun q : E × LengthPath => postValue q.1 (P114.up n (τ q.2)) (ctest 2 Φ) :=
      post_countable measurable_fst ((P114.measurable_up n).comp (hτ.comp measurable_snd))
        ((P114.countable_up n).mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)) (P104.measurable_ctest 2 Φ)
    exact m.comp_aemeasurable (hE.prodMk hL)
  refine aemeasurable_of_tendsto_metrizable_ae atTop hg ?_
  filter_upwards [H.ae_smp T] with w S
  exact post_right S.raw Φ (P114.tendsto_up _) fun n => (P114.lt_up n _).le

/-! ### Tests -/

/-- A weight of the path, finitely many picks, and tests of the disks at the picks. -/
structure Tst (n : ℕ) where
  θ : LengthPath → ℝ≥0∞
  p : LengthPath → Fin n → ℝ≥0 × Bool
  G : Fin n → S05.D → ℝ≥0∞
  mθ : Measurable θ
  mp : Measurable p
  mG : ∀ i, Measurable (G i)
  iG : ∀ i, RootInvariant 2 (G i)
  lθ : ∀ v, θ v ≤ 1
  lG : ∀ i d, G i d ≤ 1

namespace Tst
variable {n : ℕ} (τ : Tst n)

def W (E : S05.E) : ℝ≥0∞ := τ.θ E.lengths * ∏ i, jumpPayload E (τ.p E.lengths i) (τ.G i)
def M (v : LengthPath) : ℝ≥0∞ := τ.θ v * ∏ i, jumpMean v (τ.p v i) (τ.G i)

/-- The test is seen by the path up to the time `σ`. -/
def Closed (σ : LengthPath → ℝ≥0∞) : Prop := ∀ (v v' : LengthPath) (s : ℝ≥0), σ v = s → Agree s v v' → τ.θ v' = τ.θ v ∧ τ.p v' = τ.p v
/-- The test is seen by the path up to any later time. -/
def Open (σ : LengthPath → ℝ≥0∞) : Prop :=
  ∀ (v v' : LengthPath) (s r : ℝ≥0), σ v = s → s < r → Agree r v v' → τ.θ v' = τ.θ v ∧ τ.p v' = τ.p v
/-- The picks are jumps up to the time `σ`, at which the exploration lives. -/
def Ok (σ : LengthPath → ℝ≥0∞) : Prop := ∀ v, τ.θ v ≠ 0 → ∃ s : ℝ≥0, σ v = s ∧ v.val s ∈ positiveSplits ∧ Function.Injective (τ.p v) ∧ ∀ i, Jmp v s (τ.p v i)
def Before (σ : LengthPath → ℝ≥0∞) : Prop := ∀ v, τ.θ v ≠ 0 → ∀ i, ((τ.p v i).1 : ℝ≥0∞) < σ v

theorem Closed.open {σ : LengthPath → ℝ≥0∞} (h : τ.Closed σ) : τ.Open σ := fun v v' s _ h1 h2 h3 => h v v' s h1 (h3.mono h2.le)

theorem W_le (E : S05.E) : τ.W E ≤ 1 :=
  mul_le_one' (τ.lθ _) (Finset.prod_le_one fun i _ => P104.payload_le _ _ (τ.lG i))

theorem aemW {μ : Measure (MarkedD × Fld dWin)} (h : AEMeasurable bR μ) : AEMeasurable (fun w => τ.W (ex w)) μ :=
  (τ.mθ.comp_aemeasurable (aem_len h)).mul (Finset.aemeasurable_fun_prod _ fun i _ => aem_payload h ((measurable_pi_apply i).comp τ.mp) (τ.mG i))

/-- **The disks of the jumps are integrated out**, under any weight of the path. -/
theorem swap (H : Hyp) {z : ℝ × ℝ} (T : Typ z) {σ : LengthPath → ℝ≥0∞} (hO : τ.Ok σ) {u : LengthPath → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ w, τ.W (ex w) * u (Ln w) ∂sL z = ∫⁻ w, τ.M (Ln w) * u (Ln w) ∂sL z := by
  have h := full_weight T.meas T.full ((H.ae_smp T).mono fun w S => S.pok.reg) τ.mp (τ.mθ.mul hu) (fun v hv => by
    obtain ⟨s, -, h2, h3, h4⟩ := hO v (left_ne_zero_of_mul hv)
    exact ⟨h3, s, h2, h4⟩) τ.mG τ.iG τ.lG
  refine (lintegral_congr fun w => ?_).trans (h.trans (lintegral_congr fun w => ?_))
  · show τ.θ _ * _ * _ = τ.θ _ * u _ * _; ring
  · show τ.θ _ * u _ * _ = τ.θ _ * _ * _; ring

end Tst

/-- The law of the remaining disk at the time `σ`, for one test. -/
def LawAt (z : ℝ × ℝ) (σ : LengthPath → ℝ≥0∞) {n : ℕ} (τ : Tst n) : Prop := ∀ Φ : (CoordJ → ℝ) →ᵇ ℝ≥0,
  ∫⁻ w, τ.W (ex w) * postValue (ex w) (σ (Ln w)).toNNReal (ctest 2 Φ) ∂sL z =
    ∫⁻ w, τ.W (ex w) * jInt 2 (ctest 2 Φ) ((Ln w).val (σ (Ln w)).toNNReal) ∂sL z

/-- The law of the remaining disk, given the path up to `σ` and the disks before `σ`. -/
def StrictLaw (z : ℝ × ℝ) (σ : LengthPath → ℝ≥0∞) : Prop := ∀ (n : ℕ) (τ : Tst n), τ.Closed σ → τ.Ok σ → τ.Before σ → LawAt z σ τ
/-- The same, given also the disks at `σ`. -/
def UptoLaw (z : ℝ × ℝ) (σ : LengthPath → ℝ≥0∞) : Prop := ∀ (n : ℕ) (τ : Tst n), τ.Open σ → τ.Ok σ → LawAt z σ τ

theorem jInt_bd (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (z : Split) : jInt 2 (ctest 2 Φ) z ≤ nndist Φ 0 := by
  calc jInt 2 (ctest 2 Φ) z ≤ ∫⁻ _, (nndist Φ 0 : ℝ≥0∞) ∂J 2 z := lintegral_mono fun d => P104.ctest_le 2 Φ d
    _ = nndist Φ 0 * J 2 z univ := by rw [lintegral_const]
    _ ≤ nndist Φ 0 * 1 := by gcongr; exact J_le z
    _ = _ := mul_one _

theorem post_bd (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (e : E) (t : ℝ≥0) : postValue e t (ctest 2 Φ) ≤ nndist Φ 0 := by
  unfold postValue
  cases e.remaining t with
  | none => exact zero_le
  | some c => exact P104.ctest_le 2 Φ _

theorem measurable_jInt (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : Measurable (jInt 2 (ctest 2 Φ)) :=
  (Measure.measurable_lintegral (P104.measurable_ctest 2 Φ)).comp (P101.measurable_J (Or.inr rfl))

end CriticalFK.P766.J
