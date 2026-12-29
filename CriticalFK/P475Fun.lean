import CriticalFK.P475NearGp

/-! P475: **the functionals in the laws at the nodes** are allowed: payloads of selected cuts, kernels, tests of the remaining disk at a time which is
read from the length path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath)
open S44 (levelLaw critLaw signedSample cutLaw cutMix SplitLaw)
open P231 (mv gm)
open P463 (Smp clE clP)

/-- A function of life time and length path. -/
structure Vis {Y : Type} [MeasurableSpace Y] (f : E → Y) : Prop where
  meas : Measurable f
  eq : ∀ e e' : E, e.lifetime = e'.lifetime → e.lengths = e'.lengths → f e = f e'

/-- An event of life time and length path. -/
structure VisS (A : Set E) : Prop where
  meas : MeasurableSet A
  iff : ∀ e e' : E, e.lifetime = e'.lifetime → e.lengths = e'.lengths → (e ∈ A ↔ e' ∈ A)

/-- Life time and length path. -/
def ePath (e : E) : CornerPath := (e.lifetime, e.lengths)

theorem meas_ePath : Measurable ePath := P114.measurable_lifetime.prodMk P114.measurable_lengths

theorem vis_path {Y : Type} [MeasurableSpace Y] {f : CornerPath → Y} (hf : Measurable f) : Vis fun e => f (ePath e) :=
  ⟨hf.comp meas_ePath, fun e e' h1 h2 => by unfold ePath; rw [h1, h2]⟩

theorem visS_path {A : Set CornerPath} (hA : MeasurableSet A) : VisS (ePath ⁻¹' A) :=
  ⟨meas_ePath hA, fun e e' h1 h2 => by unfold ePath; rw [mem_preimage, mem_preimage, h1, h2]⟩

theorem Pst.visS {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {A : Set E} (hA : MeasurableSet[past] A) : VisS A :=
  @VisS.mk A (H.le _ hA) fun e e' _ h => H.event _ hA e e' h

theorem VisS.compl {A : Set E} (h : VisS A) : VisS Aᶜ := ⟨h.meas.compl, fun e e' h1 h2 => not_congr (h.iff e e' h1 h2)⟩

theorem VisS.ind {A : Set E} (h : VisS A) {f : E → ℝ≥0∞} (hf : Vis f) : Vis (A.indicator f) := by
  refine ⟨hf.meas.indicator h.meas, fun e e' h1 h2 => ?_⟩
  by_cases hA : e ∈ A
  · rw [indicator_of_mem hA, indicator_of_mem ((h.iff e e' h1 h2).1 hA), hf.eq e e' h1 h2]
  · rw [indicator_of_notMem hA, indicator_of_notMem fun h' => hA ((h.iff e e' h1 h2).2 h')]

/-- Payloads do not see the charts. -/
theorem payload_clip (e : E) (p : ℝ≥0 × Bool) (G : S05.D → ℝ≥0∞) : jumpPayload (clE e) p G = jumpPayload e p G := by
  rw [P104.payload_eq, P104.payload_eq]
  have h : ∀ m, P104.IsCut (clE e) p m ↔ P104.IsCut e p m := fun m => by
    unfold P104.IsCut
    show (∃ c, (e.offspring m).map clP = some c ∧ _) ↔ _
    cases e.offspring m with
    | none => simp
    | some ch => simp [clP]
  have h2 : ∀ m, ((clE e).offspring m).elim (0 : ℝ≥0∞) (fun c => G c.disk) = (e.offspring m).elim 0 fun c => G c.disk := fun m => by
    show ((e.offspring m).map clP).elim _ _ = _
    cases e.offspring m <;> rfl
  simp only [h, h2]

variable {n : ℕ} {pick : E → Fin n → ℝ≥0 × Bool} {f : Fin n → S05.D → ℝ≥0∞} {A : Set E}

theorem prod_le (e : E) (h : ∀ i d, f i d ≤ 1) : ∏ i, jumpPayload e (pick e i) (f i) ≤ 1 :=
  Finset.prod_le_one fun i _ => P104.payload_le e _ (h i)

theorem ker_le (e : E) (h : ∀ i d, f i d ≤ 1) : ∏ i, jumpKernel 2 e (pick e i) (f i) ≤ 1 := by
  refine Finset.prod_le_one fun i _ => ?_
  unfold jumpKernel
  refine (lintegral_mono (h i)).trans ?_
  rw [lintegral_one]; exact P101.K_le (Or.inr rfl) _

theorem ind_le {g : E → ℝ≥0∞} (h : ∀ e, g e ≤ 1) (e : E) : A.indicator g e ≤ 1 := by
  by_cases hA : e ∈ A
  · rw [indicator_of_mem hA]; exact h e
  · rw [indicator_of_notMem hA]; exact zero_le_one

/-- The kernels of the selected jumps. -/
theorem vis_ker (hp : Vis pick) (mf : ∀ i, Measurable (f i)) : Vis fun e => ∏ i, jumpKernel 2 e (pick e i) (f i) := by
  refine ⟨Finset.measurable_prod _ fun i _ => ?_, fun e e' h1 h2 => ?_⟩
  · have h1 : Measurable fun e : E => |sideValue (jump e.lengths (pick e i).1) (pick e i).2| :=
      (P104.measurable_sideJump P114.measurable_lengths ((measurable_pi_apply i).comp hp.meas)).abs
    exact (Measure.measurable_lintegral (mf i)).comp ((P101.measurable_K (Or.inr rfl)).comp h1)
  · unfold jumpKernel; rw [hp.eq e e' h1 h2, h2]

/-- The kernel of the remaining disk. -/
theorem vis_J {τ : E → ℝ≥0} (hτ : Vis τ) {F : MarkedD → ℝ≥0∞} (mF : Measurable F) : Vis fun e => ∫⁻ d, F d ∂J 2 (e.lengths.val (τ e)) := by
  refine ⟨?_, fun e e' h1 h2 => ?_⟩
  · have h1 := P104.measurable_eval P114.measurable_lengths hτ.meas
    exact (Measure.measurable_lintegral mF).comp ((P101.measurable_J (Or.inr rfl)).comp h1)
  · rw [hτ.eq e e' h1 h2, h2]

theorem J_le {F : MarkedD → ℝ≥0∞} (h : ∀ d, F d ≤ 1) (z : Split) : ∫⁻ d, F d ∂J 2 z ≤ 1 := by
  refine (lintegral_mono h).trans ?_
  rw [J_first (T := fun _ => 1) measurable_const, lintegral_one]
  exact P101.K_le (Or.inr rfl) _

variable {G : S05.D → ℝ → Fld dWin → Prop} {Φ : E → ℝ≥0∞}

theorem Nice.mono {G' : S05.D → ℝ → Fld dWin → Prop} (h : Nice G Φ) (hG : ∀ d u J, G' d u J → G d u J) : Nice G' Φ :=
  ⟨h.le, h.meas, fun d d' θ u J r g1 g2 => h.inv d d' θ u J r (hG _ _ _ g1) (hG _ _ _ g2)⟩

theorem nice_vis (hL : LengthReadoutTwo) (h : Vis Φ) (h1 : ∀ e, Φ e ≤ 1) : Nice (Gp 0) Φ := by
  refine ⟨h1, fun Y _ R hR => ?_, fun d d' θ u J r g1 g2 => ?_⟩
  · have e : (fun y => Φ (pinchRun 2 (R.D y) (R.G y))) = fun y => Φ (clE (pinchRun 2 (R.D y) (R.G y))) := funext fun y => h.eq _ _ rfl rfl
    rw [e]; exact h.meas.comp hR.run
  · obtain ⟨e1, e2⟩ := g1.gg.same_path hL g2.gg r
    exact h.eq _ _ e1 e2

theorem nice_pay (hL : LengthReadoutTwo) (hA : VisS A) (hp : Vis pick) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, RootInvariant 2 (f i))
    (h1 : ∀ i d, f i d ≤ 1) : Nice (Gp 0) (A.indicator fun e => ∏ i, jumpPayload e (pick e i) (f i)) := by
  refine ⟨ind_le fun e => prod_le e h1, fun Y _ R hR => ?_, fun d d' θ u J r g1 g2 => ?_⟩
  · have m : Measurable (A.indicator fun e => ∏ i, jumpPayload e (pick e i) (f i)) :=
      (Finset.measurable_prod _ fun i _ => P104.measurable_payload ((measurable_pi_apply i).comp hp.meas) (mf i)).indicator hA.meas
    have e : (fun y => A.indicator (fun e => ∏ i, jumpPayload e (pick e i) (f i)) (pinchRun 2 (R.D y) (R.G y))) =
        fun y => A.indicator (fun e => ∏ i, jumpPayload e (pick e i) (f i)) (clE (pinchRun 2 (R.D y) (R.G y))) := funext fun y => by
      have hi := hA.iff (pinchRun 2 (R.D y) (R.G y)) (clE (pinchRun 2 (R.D y) (R.G y))) rfl rfl
      by_cases h : pinchRun 2 (R.D y) (R.G y) ∈ A
      · rw [indicator_of_mem h, indicator_of_mem (hi.1 h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [payload_clip, hp.eq (clE (pinchRun 2 (R.D y) (R.G y))) (pinchRun 2 (R.D y) (R.G y)) rfl rfl]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hi.2 h')]
    rw [e]; exact m.comp hR.run
  · obtain ⟨e1, e2⟩ := g1.gg.same_path hL g2.gg r
    have hi := hA.iff _ _ e1 e2
    by_cases h : (br 0 d u J).exploration ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (hi.1 h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hp.eq _ _ e1 e2]
      exact g1.payload g2 r _ (hf i)
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hi.2 h')]

theorem nice_post (hL : LengthReadoutTwo) {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) (hA : @VisS A) (hp : @Vis _ _ pick)
    (mf : ∀ i, Measurable (f i)) (hf : ∀ i, RootInvariant 2 (f i)) (h1 : ∀ i d, f i d ≤ 1) {F : MarkedD → ℝ≥0∞} (mF : Measurable F)
    (hF : MarkInvariant 2 F) (F1 : ∀ d, F d ≤ 1) :
    Nice (fun d u J => Gp 0 d u J ∧ Pok 0 τ d u J) (A.indicator fun e => postValue e (τ e) F * ∏ i, jumpPayload e (pick e i) (f i)) := by
  have post_le : ∀ e : E, postValue e (τ e) F ≤ 1 := fun e => by
    unfold postValue; split
    · exact zero_le_one
    · exact F1 _
  have hB := nice_pay hL hA hp mf hf h1
  have sp : ∀ e : E, A.indicator (fun e => postValue e (τ e) F * ∏ i, jumpPayload e (pick e i) (f i)) e =
      postValue e (τ e) F * A.indicator (fun e => ∏ i, jumpPayload e (pick e i) (f i)) e := fun e => by
    by_cases h : e ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  refine ⟨ind_le fun e => (mul_le_mul' (post_le e) (prod_le e h1)).trans (by rw [one_mul]), fun Y _ R hR => ?_, fun d d' θ u J r g1 g2 => ?_⟩
  · simp only [sp]
    refine Measurable.mul ?_ (hB.meas Y R hR)
    have e : (fun y => postValue (pinchRun 2 (R.D y) (R.G y)) (τ (pinchRun 2 (R.D y) (R.G y))) F) =
        fun y => postV F (R.D y) (R.G y) (τ (pinchRun 2 (R.D y) (R.G y))) := funext fun y => postV_eq _ _ _ _
    rw [e]
    exact (post_joint R hR.cmp hR.dur mF).comp (measurable_id.prodMk (H.time_meas R hR))
  · obtain ⟨e1, e2⟩ := g1.1.gg.same_path hL g2.1.gg r
    rw [sp, sp, hB.inv d d' θ u J r g1.1 g2.1]
    congr 1
    have et := H.time _ _ e2
    have q := g2.2
    unfold Pok at q
    rw [← et] at q ⊢
    exact g1.1.gg.post g2.1.gg r hF g1.2 q

end CriticalFK.P475
