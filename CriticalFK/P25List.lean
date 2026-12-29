import IGBlueprint.Lib.N34_4PocketChoice
import IGBlueprint.Lib.N14_2Null
import MoT.S13S2C

/-! P25, existence: a Borel list of the pockets of a level line at `κ = 4`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open MoT.S13S2 (spot slot dom_eq_of_mem)
namespace CriticalFK.P25

theorem ord4 : ordinary 4 := ⟨by norm_num, le_rfl⟩

/-- The law of the level line with the weights `l` and `r`. -/
abbrev ln (l r : ℝ) : Measure Curve := chordal 4 (Word.adjacent l r)

theorem ln_prob {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : IsProbabilityMeasure (ln l r) :=
  StageLaw.isProbabilityMeasure_chordal (by norm_num) (N7_1.legal_adj hl hr).1

theorem ln_good {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : ∀ᵐ c ∂ln l r, N4_5I.Good c :=
  N4_5I.C3a 4 _ ord4 (N5_2.ready_of_legal (N7_1.legal_adj hl hr)) (N7_1.legal_adj hl hr)

theorem ln_null {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : ∀ᵐ c ∂ln l r, volume c.realTrace = 0 :=
  N14_2.ordinary_null ord4 (N7_1.legal_adj hl hr)

/-- Every component of the complement of a good chord is a pocket. -/
theorem good_pocket {c : Curve} (hG : N4_5I.Good c) {A : Set ℂ} (hA : IsComp (H \ c.finiteTrace) A) :
    ∃ p : Pocket, p.ofChord c ∧ A = points p.dom :=
  N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hA

theorem good_chord {c : Curve} (hG : N4_5I.Good c) : halfChord c := ⟨hG.2.1, hG.2.2.1, hG.2.2.2.1⟩

/-- Both sides have a pocket. -/
theorem exists_side {c : Curve} (hG : N4_5I.Good c) (h0 : volume c.realTrace = 0) (s : Side) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s := by
  have h1 : 0 < volume s.ray := by
    rcases s with _ | _
    · have : Side.left.ray = Iio (0 : ℝ) := by ext x; simp [Side.ray, Side.sign]
      rw [this, Real.volume_Iio]; exact ENNReal.zero_lt_top
    · have : Side.right.ray = Ioi (0 : ℝ) := by ext x; simp [Side.ray, Side.sign]
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ s.ray, x ∉ c.realTrace := by
    by_contra! h
    exact h1.ne' (measure_mono_null h h0)
  obtain ⟨p, hp, hs, -⟩ := MoT.S12G.exists_base (s := s) hG hx hn
  exact ⟨p, hp, hs⟩

/-- **The list** of the pockets on one side: Borel, and complete for almost every chord. -/
theorem exists_list (s : Side) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ∃ q : ℕ → Curve → Pocket, (∀ i, Measurable (q i)) ∧
      ∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → p.side = s →
        ∃ i, c ∈ slot s q i ∧ (q i c).dom = p.dom := by
  have := ln_prob hl hr
  have hm : ∀ i : ℕ, Measurable fun c : Curve => ((fun _ : ℕ => spot i), c) := fun i =>
    measurable_const.prodMk measurable_id
  have hsel : ∀ i : ℕ, ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧
      ∀ᵐ y ∂(ln l r).map (fun c => ((fun _ : ℕ => spot i), c)), N34_4.PocketAt s (q y) y.1 y.2 := by
    intro i
    refine N34_4.pocket_choice s _ ?_
    have hinj : MeasurableEmbedding fun c : Curve => ((fun _ : ℕ => spot i), c) :=
      measurableEmbedding_prodMk_left _
    refine hinj.ae_map_iff.2 ?_
    filter_upwards [ln_good hl hr, ln_null hl hr] with c hc h0
    exact ⟨hc.1, good_chord hc, exists_side hc h0 s⟩
  choose Q hQ hQ' using hsel
  refine ⟨fun i c => Q i ((fun _ => spot i), c), fun i => (hQ i).comp (hm i), ?_⟩
  have h1 : ∀ᵐ c ∂ln l r, ∀ i, N34_4.PocketAt s (Q i ((fun _ => spot i), c)) (fun _ => spot i) c :=
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hQ' i)
  filter_upwards [h1] with c hc p hp hs
  have hne : ∃ i, spot i ∈ points p.dom := by
    have h2 : (points p.dom).Nonempty := by
      obtain ⟨z, hz, e⟩ := hp.2.2.2.1
      exact ⟨z, e ▸ mem_connectedComponentIn hz⟩
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open p.dom.isOpen h2
  classical
  set i := Nat.find hne with hi
  have h2 : spot i ∈ points p.dom := Nat.find_spec hne
  have h3 := hc i
  have h4 := h3.2.2.1 ⟨p, hp, hs, h2⟩
  have h5 := dom_eq_of_mem h3.1 hp h4 h2
  exact ⟨i, ⟨h3.1, h3.2.1, h4, fun j hj => by rw [h5]; exact Nat.find_min hne hj⟩, h5⟩

end CriticalFK.P25
