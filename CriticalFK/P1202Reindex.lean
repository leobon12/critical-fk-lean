import CriticalFK.P208Campbell

/-! P1202: change of the counted wall. The Campbell measure of the walls in `A` is the sum over the
names `j` of the images of the Campbell measure of the walls in `D j`, as soon as in almost every
sample the renaming is a bijection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P1202
open S10

/-- The slots of the sample which hold a wall counted by `C`. -/
def slots (C : Set PalmSample) (ω : WallSample) : Set ℕ :=
  {n | (ω.2 n).isSome ∧ (ω, selectedWall ω.2 n) ∈ C}

theorem measurable_sel (n : ℕ) :
    Measurable fun ω : WallSample => ((ω, selectedWall ω.2 n) : PalmSample) :=
  measurable_id.prodMk ((P208.measurable_selectedWall n).comp measurable_snd)

theorem measurableSet_slot {C : Set PalmSample} (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet {ω | n ∈ slots C ω} :=
  (P208.measurable_wallSelected n).inter (measurable_sel n hC)

theorem measurable_ind {C : Set PalmSample} (hC : MeasurableSet C) (n : ℕ) :
    Measurable fun ω => (slots C ω).indicator (fun _ => (1 : ℝ≥0∞)) n := by
  have e : (fun ω => (slots C ω).indicator (fun _ => (1 : ℝ≥0∞)) n) =
      {ω | n ∈ slots C ω}.indicator fun _ => 1 := by
    funext ω; simp only [indicator, mem_ofPred_eq]
  rw [e]
  exact measurable_const.indicator (measurableSet_slot hC n)

theorem campbell_apply (Q : Measure WallSample) {C : Set PalmSample} (hC : MeasurableSet C) :
    wallCampbell Q C = ∫⁻ ω, ∑' n, (slots C ω).indicator (fun _ => (1 : ℝ≥0∞)) n ∂Q := by
  rw [lintegral_tsum fun n => (measurable_ind hC n).aemeasurable]
  unfold wallCampbell
  rw [Measure.sum_apply _ hC]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (measurable_sel n) hC,
    Measure.restrict_apply (measurable_sel n hC)]
  have e : (fun ω => (slots C ω).indicator (fun _ => (1 : ℝ≥0∞)) n) =
      {ω | n ∈ slots C ω}.indicator fun _ => 1 := by
    funext ω; simp only [indicator, mem_ofPred_eq]
  rw [e, lintegral_indicator_const (measurableSet_slot hC n), one_mul, inter_comm]
  rfl

theorem occurs_slot {ω : WallSample} {n : ℕ} (h : (ω.2 n).isSome) :
    ω.2 n = some (selectedWall ω.2 n) := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h
  simp [selectedWall, hV]

theorem sel_of_eq {ω : WallSample} {n : ℕ} {W : S10.Wall} (h : ω.2 n = some W) :
    selectedWall ω.2 n = W := by simp [selectedWall, h]

/-- In one sample the names `(j, P)` of the walls in `A` are unique and exhaust them. -/
structure Names {J : Type} (A : Set PalmSample) (D : J → Set PalmSample)
    (g : J → PalmSample → S10.Wall) (ω : WallSample) : Prop where
  inj : ∀ n m W, ω.2 n = some W → ω.2 m = some W → n = m
  maps : ∀ P j, Occurs ω.2 P → (ω, P) ∈ D j → Occurs ω.2 (g j (ω, P)) ∧ (ω, g j (ω, P)) ∈ A
  surj : ∀ W, Occurs ω.2 W → (ω, W) ∈ A → ∃ P j, Occurs ω.2 P ∧ (ω, P) ∈ D j ∧ g j (ω, P) = W
  uniq : ∀ P j P' j', Occurs ω.2 P → Occurs ω.2 P' → (ω, P) ∈ D j → (ω, P') ∈ D j' →
    g j (ω, P) = g j' (ω, P') → P = P' ∧ j = j'

theorem count_eq {J : Type} {A : Set PalmSample} {D : J → Set PalmSample}
    {g : J → PalmSample → S10.Wall} {ω : WallSample} (h : Names A D g ω) (B : Set PalmSample) :
    ∑' n, (slots (B ∩ A) ω).indicator (fun _ => (1 : ℝ≥0∞)) n =
      ∑' j, ∑' m, (slots ((fun x : PalmSample => (x.1, g j x)) ⁻¹' B ∩ D j) ω).indicator
        (fun _ => (1 : ℝ≥0∞)) m := by
  let T : Set (J × ℕ) := {q | q.2 ∈ slots ((fun x : PalmSample => (x.1, g q.1 x)) ⁻¹' B ∩ D q.1) ω}
  have e : ∀ j m, (slots ((fun x : PalmSample => (x.1, g j x)) ⁻¹' B ∩ D j) ω).indicator
      (fun _ => (1 : ℝ≥0∞)) m = T.indicator (fun _ => 1) (j, m) := by
    intro j m; simp only [indicator]; rfl
  simp only [e]
  rw [← ENNReal.tsum_prod (f := fun j m => T.indicator (fun _ => (1 : ℝ≥0∞)) (j, m))]
  change _ = ∑' q : J × ℕ, T.indicator (fun _ => (1 : ℝ≥0∞)) q
  rw [← tsum_subtype, ← tsum_subtype]
  have hT : ∀ q : T, ∃ n, ω.2 n = some (g q.1.1 (ω, selectedWall ω.2 q.1.2)) ∧
      n ∈ slots (B ∩ A) ω := by
    rintro ⟨⟨j, m⟩, h1, h2, h3⟩
    obtain ⟨⟨n, hn⟩, h4⟩ := h.maps _ j ⟨m, occurs_slot h1⟩ h3
    refine ⟨n, hn, by rw [hn]; rfl, ?_⟩
    rw [sel_of_eq hn]
    exact ⟨h2, h4⟩
  choose F hF hF' using hT
  have hb : Function.Bijective fun q : T => (⟨F q, hF' q⟩ : slots (B ∩ A) ω) := by
    constructor
    · rintro ⟨⟨j, m⟩, h1, h2, h3⟩ ⟨⟨j', m'⟩, h1', h2', h3'⟩ he
      have he' := congrArg Subtype.val he
      have k1 := hF ⟨(j, m), h1, h2, h3⟩
      have k2 := hF ⟨(j', m'), h1', h2', h3'⟩
      simp only at he' k1 k2
      rw [he', k2] at k1
      obtain ⟨h5, h6⟩ := h.uniq _ j _ j' ⟨m, occurs_slot h1⟩ ⟨m', occurs_slot h1'⟩ h3 h3'
        (Option.some.inj k1).symm
      have h7 := h.inj m m' _ (occurs_slot h1) (by rw [h5]; exact occurs_slot h1')
      simp only [h6, h7]
    · rintro ⟨n, h1, h2, h3⟩
      obtain ⟨P, j, ⟨m, hm⟩, hD, hg⟩ := h.surj _ ⟨n, occurs_slot h1⟩ h3
      have hs := sel_of_eq hm
      have hq : (j, m) ∈ T := by
        refine ⟨by show (ω.2 m).isSome; rw [hm]; rfl, ?_, ?_⟩
        · show (ω, g j (ω, selectedWall ω.2 m)) ∈ B
          rw [hs, hg]; exact h2
        · show (ω, selectedWall ω.2 m) ∈ D j
          rw [hs]; exact hD
      refine ⟨⟨(j, m), hq⟩, Subtype.ext ?_⟩
      have k1 := hF ⟨(j, m), hq⟩
      simp only [hs, hg] at k1
      exact h.inj _ _ _ k1 (occurs_slot h1)
  exact ((Equiv.ofBijective _ hb).tsum_eq fun _ => (1 : ℝ≥0∞)).symm

/-- **Change of the counted wall.** -/
theorem reindex {J : Type} [Countable J] {Q : Measure WallSample} {A : Set PalmSample}
    (hA : MeasurableSet A) {D : J → Set PalmSample} (hD : ∀ j, MeasurableSet (D j))
    {g : J → PalmSample → S10.Wall} (hg : ∀ j, Measurable (g j))
    (h : ∀ᵐ ω ∂Q, Names A D g ω) :
    (wallCampbell Q).restrict A =
      Measure.sum fun j => ((wallCampbell Q).restrict (D j)).map fun x => (x.1, g j x) := by
  have hG : ∀ j, Measurable fun x : PalmSample => (x.1, g j x) := fun j =>
    measurable_fst.prodMk (hg j)
  ext B hB
  rw [Measure.restrict_apply hB, Measure.sum_apply _ hB, campbell_apply Q (hB.inter hA)]
  have e : ∀ j, ((wallCampbell Q).restrict (D j)).map (fun x => (x.1, g j x)) B =
      ∫⁻ ω, ∑' m, (slots ((fun x : PalmSample => (x.1, g j x)) ⁻¹' B ∩ D j) ω).indicator
        (fun _ => (1 : ℝ≥0∞)) m ∂Q := fun j => by
    rw [Measure.map_apply (hG j) hB, Measure.restrict_apply (hG j hB),
      campbell_apply Q ((hG j hB).inter (hD j))]
  simp only [e]
  rw [← lintegral_tsum fun j => (Measurable.tsum fun m =>
    measurable_ind ((hG j hB).inter (hD j)) m).aemeasurable]
  exact lintegral_congr_ae (h.mono fun ω hω => count_eq hω B)

end CriticalFK.P1202
