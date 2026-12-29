import CriticalFK.P465Null
import CriticalFK.P465Soft
import CriticalFK.P465Past
import CriticalFK.P465Read
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! P465: **the past at a stopping time as a revealed layer.** The record of the past (any Borel function of it, with values in a standard space)
is stored as a real number in the label of a name which no cell can have; then `past_layer` applies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord signedStopPast signedPast CompletedPositive)

/-- A name of a point outside the disk. -/
theorem exists_out : ∃ n, rationalPoint n ∉ points dWin := by
  refine ⟨Encodable.encode ((2, 0) : ℚ × ℚ), ?_⟩
  rw [pts]
  intro h
  have h1 := mem_ball_zero_iff.1 h
  simp [rationalPoint] at h1

def out : ℕ := exists_out.choose

theorem out_idx (A : Layer) {n : ℕ} (h : P201.idx (P201.off dWin A) n) : n ≠ out := by
  rintro rfl
  exact exists_out.choose_spec h.1.1

/-- Store a number. -/
def store (p : Layer × ℝ) : Layer := ⟨p.1.closed, Function.update p.1.label out p.2⟩

theorem store_meas : Measurable store := by
  refine P201.meas_layer (fun n => measurable_fst (P201.meas_hit (P201.bl n).isOpen)) fun n => ?_
  by_cases h : n = out
  · subst h
    have : (fun p : Layer × ℝ => (store p).label out) = Prod.snd := funext fun p => Function.update_self ..
    rw [this]; exact measurable_snd
  · have : (fun p : Layer × ℝ => (store p).label n) = fun p => p.1.label n := funext fun p => Function.update_of_ne h _ _
    rw [this]; exact (P201.meas_lab n).comp measurable_fst

/-- The layer at the stopping time is an observable of the past. -/
theorem revealed_past (τ : SignedRecord → ℝ≥0) : Measurable[signedStopPast τ] fun e : SignedRecord => e.revealed (τ e) := by
  have h0 : Measurable[signedStopPast τ] (fun e : SignedRecord =>
      (τ e, fun s : ℝ≥0 => (e.geometry.full (min s (τ e)), e.revealed (min s (τ e))))) := comap_measurable _
  intro C hC
  have e : (fun e : SignedRecord => e.revealed (τ e)) ⁻¹' C =
      ⋃ n : ℕ, {e | τ e ≤ n} ∩ {e | e.revealed (min (n : ℝ≥0) (τ e)) ∈ C} := by
    ext e
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_ge (τ e)
      exact ⟨n, hn, by rwa [min_eq_right hn]⟩
    · rintro ⟨n, hn, h⟩; rwa [min_eq_right hn] at h
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp h0) measurableSet_Iic
  · exact ((measurable_snd.comp ((measurable_pi_apply (n : ℝ≥0)).comp (measurable_snd.comp h0)))) hC

variable {c : ℝ} {x y : ℂ}

theorem meas_sig (hT : Q13_transport) (c : ℝ) (x y : ℂ) : Measurable (signedExploration c x y) :=
  hT.1.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

theorem ae_disk (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    (hd : GoodMarks x y) : ∀ᵐ J ∂levelLaw c, Good (chordField c x y J) (signedExploration c x y J).geometry := by
  have h := ae_good h1 h2 h3 h4
  rw [show zeroLaw = _ from (hT.2.1 c x y hd).2.symm] at h
  filter_upwards [ae_of_ae_map (hT.2.1 c x y hd).1.aemeasurable h] with J hJ
  rw [geometry_eq c x y J hd]; exact hJ

theorem revealed_eq (hd : GoodMarks x y) (J : Fld dWin) :
    (signedExploration c x y J).revealed = revealedLayer c x y (signedExploration c x y J).geometry := by
  simp only [signedExploration, signedExplorationFamily, hd, ite_true]; rfl

instance level_prob : IsProbabilityMeasure (levelLaw c) := P201.gff_prob round_isJordanWindow.2 c

/-- Which labels a revealed layer has. -/
theorem label_mem {g : S05.Geometry} {t : ℝ≥0} {A : Layer} {n : ℕ} (h : LabelRule c x y g t A n) :
    A.label n ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ) := by
  by_cases hc : CompletedPositive x y g t (cell dWin A n)
  · obtain ⟨j, a, b, h1, h2, h3⟩ := hc
    rw [h.1 _ ⟨j, a, b, h1, h2, h3, rfl⟩]
    split_ifs <;> simp
  · rw [h.2 hc]; simp

/-- **The past as a revealed layer.** The stored number may be read from any Borel version `ρ'` of the record. -/
theorem stage' (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    (hd : GoodMarks x y) {τ : SignedRecord → ℝ≥0} (hτ : AEStop c x y τ) (hL : LocalAt c x y τ)
    {ρ : SignedRecord → ℝ} (hρ : Measurable[signedStopPast τ] ρ) {ρ' : Fld dWin → ℝ} (hρ' : Measurable ρ')
    (hr : ∀ᵐ J ∂levelLaw c, ρ (signedExploration c x y J) = ρ' J) :
    ∃ A : Fld dWin → Layer, P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A ∧
      ∀ᵐ J ∂levelLaw c, A J = store ((signedExploration c x y J).revealed (τ (signedExploration c x y J)),
        ρ (signedExploration c x y J)) := by
  have mF := meas_sig hT c x y
  obtain ⟨G, mG, aG, hG⟩ := exists_core (ae_disk (c := c) h1 hT h2 h3 h4 hd)
  let g : Fld dWin → S05.Geometry := fun J => if J ∈ G then (signedExploration c x y J).geometry else S05.emptyGeometry
  have mg : Measurable g := by
    have : Measurable fun e : SignedRecord => e.geometry := measurable_fst.comp (comap_measurable _)
    exact Measurable.ite mG (this.comp mF) measurable_const
  have tg : ∀ J, P103.Tame (g J) := fun J => by
    by_cases hJ : J ∈ G
    · simp only [g, hJ, ite_true]; exact (hG J hJ).tame
    · simp only [g, hJ, ite_false]; exact ⟨continuous_const, fun t => le_rfl⟩
  have dg : ∀ J, Continuous (g J).driver ∧ Continuous (g J).force := fun J => by
    by_cases hJ : J ∈ G
    · simp only [g, hJ, ite_true]; exact (hG J hJ).steady.2.2
    · simp only [g, hJ, ite_false]; exact ⟨continuous_const, continuous_const⟩
  let A : Fld dWin → Layer := fun J => store (revealedLayer c x y (g J) (τ (signedExploration c x y J)), ρ' J)
  have mA : Measurable A := store_meas.comp ((revealed_meas c mg tg dg (hτ.1.comp mF)).prodMk hρ')
  have eA : ∀ᵐ J ∂levelLaw c, A J = store ((signedExploration c x y J).revealed (τ (signedExploration c x y J)),
        ρ (signedExploration c x y J)) := by
    filter_upwards [aG, hr] with J hJ hr
    simp only [A, g, hJ, ite_true]
    rw [revealed_eq hd, hr]
  have tr : ∀ p : Layer × ℝ, (store p).trace = p.1.trace := fun p => rfl
  have mc : ∀ p : Layer × ℝ, P201.off dWin (store p) = P201.off dWin p.1 ∧ ∀ z, layerMean dWin (store p) z = layerMean dWin p.1 z :=
    fun p => mean_congr (tr p) fun n hn => Function.update_of_ne (out_idx _ hn) _ _
  refine ⟨A, ⟨mA, ?_, ?_, ?_⟩, eA⟩
  · filter_upwards [eA, hL.1, aG] with J e1 e2 e3
    rw [e1]
    exact (hG J e3).reg hd _ ((tr _).trans e2.2.1)
  · filter_upwards [eA, hL.1] with J e1 e2 n hn
    rw [e1] at hn ⊢
    rw [(mc _).1] at hn
    rw [show (store _).label n = _ from Function.update_of_ne (out_idx _ hn) _ _]
    exact label_mem (e2.2.2 n ((P201.cellIndex_iff _ _ _).2 hn))
  · intro C hC φ
    let B : Set SignedRecord := {e | store (e.revealed (τ e), ρ e) ∈ C}
    have mB : MeasurableSet[signedStopPast τ] B :=
      (store_meas.comp (Measurable.prodMk (revealed_past τ) hρ)) hC
    have eB : A ⁻¹' C =ᵐ[levelLaw c] signedExploration c x y ⁻¹' B := by
      filter_upwards [eA] with J e1
      refine propext ?_
      show A J ∈ C ↔ _
      rw [e1]; rfl
    rw [setIntegral_congr_set eB, hL.2 B mB φ, setIntegral_congr_set eB]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [eA] with J e1
    rw [e1, (mc _).1]
    simp only [(mc _).2]
    show _ = charGaussian _ (greenCov (points dWin \ _) φ φ)
    rw [pts]

theorem stage (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    (hd : GoodMarks x y) {τ : SignedRecord → ℝ≥0} (hτ : AEStop c x y τ) (hL : LocalAt c x y τ)
    {ρ : SignedRecord → ℝ} (hρ : Measurable[signedStopPast τ] ρ) (hρ' : Measurable fun J => ρ (signedExploration c x y J)) :
    ∃ A : Fld dWin → Layer, P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A ∧
      ∀ᵐ J ∂levelLaw c, A J = store ((signedExploration c x y J).revealed (τ (signedExploration c x y J)),
        ρ (signedExploration c x y J)) := stage' h1 hT h2 h3 h4 hd hτ hL hρ hρ' (ae_of_all _ fun _ => rfl)

/-- **Events of the past are events of the two-valued layer.** -/
theorem past_event (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    (hd : GoodMarks x y) {τ : SignedRecord → ℝ≥0} (hτ : AEStop c x y τ) (hL : LocalAt c x y τ)
    {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {Y : SignedRecord → E}
    (hY : Measurable[signedStopPast τ] Y) (hY' : Measurable fun J => Y (signedExploration c x y J)) {B : Set E}
    (hB : MeasurableSet B) : ∃ C, MeasurableSet C ∧ ∀ᵐ J ∂levelLaw c, Y (signedExploration c x y J) ∈ B ↔
      twoValued dWin c (2 * heightGap) (2 * heightGap) J ∈ C := by
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real E
  obtain ⟨A, hA, eA⟩ := stage h1 hT h2 h3 h4 hd hτ hL (hf.measurable.comp hY) (hf.measurable.comp hY')
  have mC : MeasurableSet {a : Layer | a.label out ∈ f '' B} := (P201.meas_lab out) (hf.measurableSet_image' hB)
  obtain ⟨C', mC', h⟩ := past_layer h1 round_isJordanWindow hA mC
  refine ⟨C', mC', ?_⟩
  filter_upwards [h, eA] with J e1 e2
  rw [← e1, e2]
  show _ ↔ (store _).label out ∈ _
  rw [show (store _).label out = _ from Function.update_self ..]
  exact (hf.injective.mem_set_image).symm

end CriticalFK.P465
