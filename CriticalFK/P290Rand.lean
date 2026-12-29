import CriticalFK.P290Path
import CriticalFK.P290Near
import CriticalFK.P290Event
import CriticalFK.P290Samp
import CriticalFK.P290Weak

/-! P290, 28: rare events on the sample space, for the three kinds of bad pieces; extraction for countably many kinds. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

/-- **Extraction**, for countably many kinds of exceptional events with free parameters. -/
theorem exists_freq {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Countable ι] {Q : Measure Ω} [IsFiniteMeasure Q] {Bad : ℕ → Set Ω} {Z : Set Ω} (hZ : Q Z = 0)
    (hB : ∀ n, NullMeasurableSet (Bad n) Q) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) (h1 : ∃ᶠ n in atTop, δ ≤ Q (Bad n))
    {E : ι → (ℕ → Set Ω) → Prop} (h : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ V, E i V ∧ ∀ᶠ n in atTop, Q (V n) ≤ ε) :
    ∃ ω ∉ Z, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ m, ω ∈ Bad (ψ m)) ∧ ∀ i, ∃ V, E i V ∧ ∀ᶠ m in atTop, ω ∉ V (ψ m) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have e0 : ∀ i, 0 < δ * 4⁻¹ ^ (f i + 1) := fun i => ENNReal.mul_pos hδ (pow_ne_zero _ (by simp))
  have e1 : ∀ i, δ * 4⁻¹ ^ (f i + 1) ≠ ⊤ := fun i => ENNReal.mul_ne_top hδ' (ENNReal.pow_ne_top (by simp))
  choose V hV hV' using fun i => h i _ (e0 i) (e1 i)
  let U : ℕ → ℕ → Set Ω := fun k n => if H : ∃ i, f i = k then V H.choose n else ∅
  have hU : ∀ i, U (f i) = V i := fun i => by
    funext n
    have H : ∃ j, f j = f i := ⟨i, rfl⟩
    show (if H : ∃ j, f j = f i then V H.choose n else ∅) = _
    rw [dite_eq_left H, hf H.choose_spec]
  obtain ⟨ω, h2, ψ, h3, h4, h5⟩ := exists_frequently (U := U) hZ hB hδ hδ' h1 fun k => by
    by_cases H : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := H
      rw [hU]; exact hV' i
    · refine Eventually.of_forall fun n => ?_
      show Q (if H : ∃ i, f i = k then V H.choose n else ∅) ≤ _
      rw [dite_eq_right H, measure_empty]; exact zero_le
  exact ⟨ω, h2, ψ, h3, h4, fun i => ⟨V i, hV i, by have := h5 (f i); rwa [hU] at this⟩⟩

/-- The sequence on one space, with all almost sure facts. -/
structure Fam {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (θ : ℕ → ℝ) (X : ℕ → Ω → Curve) (Y : Ω → Curve) (M : ∀ n, NSet (θ n)) (M₂ : NSet 2) : Prop where
  prob : IsProbabilityMeasure P
  below : ∀ n, NearBelow (θ n)
  lim : Tendsto θ atTop (𝓝 2)
  lawX : ∀ n, HasLawOn P (X n) (trunkLaw (θ n))
  lawY : HasLawOn P Y (trunkLaw 2)
  disks : ∀ᵐ ω ∂noise, Tr θ (fun n => beadShape (θ n) 2 ω) (beadShape 2 2 ω)
  curves : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, 0 < q.2 → ∃ s F, MarkedAt (Y ω) ⟨q.1, q.2⟩ s F ∧
      ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, MarkedAt (X n ω) ⟨q.1, q.2⟩ s (G n)) ∧
        TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H
  full : ∀ n, ∀ᵐ h ∂Bd (θ n), h ∈ (M n).N
  full₂ : ∀ᵐ h ∂Bd 2, h ∈ M₂.N
  nice : ∀ h ∈ M₂.N, P291.Nice h

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}

/-- The samples with lengths in the square and a weight which is not small. -/
def An (θ : ℕ → ℝ) (X : ℕ → Ω → Curve) (α β : ℝ) (w : ℝ≥0∞) (n : ℕ) : Set (Smp Ω) := {x | smp (θ n) (X n) x ∈ SqD (θ n) α β ∧ w ≤ wgt (θ n) x}

theorem Fam.to_lim2 (F : Fam P θ X Y M M₂) : Tendsto θ atTop lim2 := P290.to_lim2 (fun n => below_near (F.below n)) F.lim

/-- **Rare events for the samples.** -/
theorem Fam.rare (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ᶠ n in atTop, ∀ (s : Side) (G : Bead (θ n) → ℝ≥0∞), Measurable G → ∫⁻ h, ne1 (G (Bead.of (θ n) h)) ∂Bd (θ n) ≤ e →
      Qm α β P ({x | 1 ≤ sumOf G (Cut.side (θ n) s (smp (θ n) (X n) x))} ∩ An θ X α β w n) ≤ ε := by
  have := F.prob
  obtain ⟨e, he, ev⟩ := rare_event I hα hαβ (ENNReal.mul_pos hw hε.ne') (ENNReal.mul_ne_top hw' hε')
  refine ⟨e, he, ?_⟩
  filter_upwards [F.to_lim2.eventually ev] with n hn s G hG h
  have h1 := hn (F.below n) s G hG h
  have h2 := smp_event (P := P) I.hL (below_near (F.below n)) hα (β := β) (F.lawX n) {p | 1 ≤ sumOf G (Cut.side (θ n) s p)} hw hw'
  refine (ENNReal.mul_le_mul_iff_right hw hw').1 (le_trans (mul_le_mul' le_rfl (measure_mono fun x hx => ?_)) (h2.trans h1))
  exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩

/-- The value `⊤` on an invariant set. -/
def topB {γ : ℝ} (M : NSet γ) (A : Set HField) (hA : Inv γ A) : Bead γ → ℝ≥0∞ :=
  bfun γ (onN A (fun _ => ⊤) 0) (onN_inv hA (fun _ _ _ _ => rfl) 0)

theorem topB_meas {γ : ℝ} (M : NSet γ) {A : Set HField} (hA : Inv γ A) (mA : MeasurableSet A) : Measurable (topB M A hA) := measurable_bfun _ (measurable_onN mA measurable_const 0)

theorem topB_int {γ : ℝ} (M : NSet γ) {A : Set HField} (hA : Inv γ A) (mA : MeasurableSet A) : ∫⁻ h, ne1 (topB M A hA (Bead.of γ h)) ∂Bd γ = Bd γ A := by
  rw [← lintegral_indicator_one mA]
  refine lintegral_congr fun h => ?_
  unfold topB; rw [bfun_of]; unfold onN
  by_cases hh : h ∈ A
  · rw [ite_eq_left hh, indicator_of_mem hh]
    show 1 - POIA.nexp ⊤ = 1
    rw [show POIA.nexp ⊤ = 0 by simp [POIA.nexp]]; simp
  · rw [ite_eq_right hh, indicator_of_notMem hh]
    show 1 - POIA.nexp 0 = 0
    simp [POIA.nexp]

/-- A piece in the invariant set makes the event. -/
theorem topB_piece {γ : ℝ} (M : NSet γ) {A : Set HField} (hA : Inv γ A) {c : Curve} (hc : Good c) {h : HField} {s : Side} {q : Piece} (hq : PieceOn c s q)
    (hh : fd γ h q ∈ A) : 1 ≤ sumOf (topB M A hA) (Cut.side γ s (h, c)) := by
  refine le_trans ?_ (piece_le hc (topB M A hA) hq)
  unfold topB; rw [bfun_of]; unfold onN
  rw [ite_eq_left hh]; exact le_top

/-- **Rare pieces**: a sequence of invariant sets of small intensity is met by the pieces with small probability. -/
theorem Fam.rare_set (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (s : Side) (A : ∀ n, Set HField), (∀ n, Inv (θ n) (A n)) → (∀ n, MeasurableSet (A n)) → (∀ᶠ n in atTop, Bd (θ n) (A n) ≤ e) →
      ∀ᶠ n in atTop, Qm α β P ({x | Good (X n x.2) ∧ ∃ q, PieceOn (X n x.2) s q ∧ fd (θ n) (smp (θ n) (X n) x).1 q ∈ A n} ∩ An θ X α β w n) ≤ ε := by
  obtain ⟨e, he, ev⟩ := F.rare I hα hαβ hw hw' hε hε'
  refine ⟨e, he, fun s A hA mA h => ?_⟩
  filter_upwards [ev, h] with n h1 h2
  refine le_trans (measure_mono ?_) (h1 s (topB (M n) (A n) (hA n)) (topB_meas _ _ (mA n)) (by rw [topB_int _ _ (mA n)]; exact h2))
  rintro x ⟨⟨hc, q, hq, hh⟩, hx⟩
  exact ⟨topB_piece (M n) (hA n) hc hq hh, hx⟩

/-! ## The kinds -/

/-- Not all pieces are good beads. -/
theorem Fam.k_bad (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) (s : Side) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∀ᶠ n in atTop, Qm α β P ({x | Good (X n x.2) ∧ ∃ q, PieceOn (X n x.2) s q ∧ fd (θ n) (smp (θ n) (X n) x).1 q ∈ (M n).Nᶜ} ∩ An θ X α β w n) ≤ ε := by
  obtain ⟨e, he, H⟩ := F.rare_set I hα hαβ hw hw' hε hε'
  refine H s (fun n => (M n).Nᶜ) (fun n a ha h => not_congr ((M n).inv a ha h)) (fun n => (M n).meas.compl) (Eventually.of_forall fun n => ?_)
  rw [show Bd (θ n) (M n).Nᶜ = 0 from F.full n]; exact zero_le

/-- The sum of `wt` is large. -/
theorem Fam.k_sum (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) (s : Side) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ᶠ n in atTop, Qm α β P ({x | ¬ sumOf (wtB (M n)) (Cut.side (θ n) s (smp (θ n) (X n) x)) ≤ R} ∩ An θ X α β w n) ≤ ε := by
  obtain ⟨e, he, ev⟩ := F.rare I hα hαβ hw hw' hε hε'
  obtain ⟨b, b0, b1, hb⟩ := wt_small I.hL I.hQ he
  refine ⟨b⁻¹, ENNReal.inv_lt_top.2 b0, ?_⟩
  filter_upwards [ev, F.to_lim2.eventually hb] with n h1 h2
  refine le_trans (measure_mono ?_) (h1 s (fun x => b * wtB (M n) x) (measurable_const.mul (measurable_wtB _)) (le_trans (lintegral_mono_ae ?_) h2))
  · rintro x ⟨hx, hx'⟩
    refine ⟨?_, hx'⟩
    show 1 ≤ sumOf (fun x => b * wtB (M n) x) _
    have e1 : ∀ C : Chain (Bead (θ n)), sumOf (fun x => b * wtB (M n) x) C = b * sumOf (wtB (M n)) C := fun C => by
      induction C using Quotient.inductionOn with
      | h r =>
        show ∑' n, Sk15.entry _ r n = b * ∑' n, Sk15.entry _ r n
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        unfold Sk15.entry
        cases r m <;> simp
    rw [e1]
    have h3 := (not_le.1 hx).le
    calc (1 : ℝ≥0∞) = b * b⁻¹ := (ENNReal.mul_inv_cancel b0.ne' (b1.trans_lt ENNReal.one_lt_top).ne).symm
      _ ≤ _ := mul_le_mul' le_rfl h3
  · filter_upwards [F.full n] with h hh
    show ne1 (b * wtB (M n) (Bead.of (θ n) h)) ≤ _
    unfold wtB; rw [lenB_of _ _ hh, lenB_of _ _ hh]; exact le_rfl
end

end CriticalFK.P290
