import CriticalFK.P1055Hole
import CriticalFK.P1055Loops
import CriticalFK.P615Even
import CriticalFK.P469Gauge

/-! P1055, part 11: the good marks; first half of `OddStep`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P615 P889

/-- The first loops can be cut at all their points. -/
def Cuttable (y : Core) : Prop := ∀ L u, (∃ i : Occurrence y.2, occurrenceLoop i = L) → (y.2, L) ∈ aroundAt 0 → u ∈ flat L.trace → ∃ O I, Hole 0 y L u O I

theorem cuttable_ae (hh : HoleAll) {R : Reader} (hL : RoundLaw R) : ∀ᵐ p ∂markedLaw, Cuttable (P615.view R p) := by
  have h1 : ∀ᵐ y ∂coreLaw 1, Cuttable y := by
    filter_upwards [hh 1 one_pos] with y hy
    rintro _ z ⟨i, rfl⟩ ha hp
    obtain ⟨O, I, h⟩ := hy i ha.1 z hp
    exact ⟨O, I, ⟨i, rfl⟩, ha, h⟩
  obtain ⟨E, hE, hP⟩ := full_of h1 fun c y h L z hi ha hz => by
    obtain ⟨O, I, h1⟩ := h L z hi ha hz
    exact ⟨_, _, hole_shift h1 c⟩
  filter_upwards [hL.view_ae hE] with p hp using hP _ hp

/-- Everything used about a mark. -/
structure Good (R : Reader) (𝒞 : Set (Set ℂ)) (p : MDuo) : Prop where
  sample : Sample R p
  cut : Cuttable (P615.view R p)
  fit : P467.Fit p.1.1
  fits : ∀ s σ v, S44.cell s p.1 σ = some v → P467.Fit v.duo.1 ∧ P468.CriticalBoundaryFull2 v.duo.1
  path : ∀ s σ v, S44.cell s p.1 σ = some v → GoodPath R 𝒞 s σ p.1

theorem good_ae (hh : HoleAll) {R : Reader} {𝒞 : Set (Set ℂ)} (hR : Reads R) (hP : PathsGood R 𝒞) (hL : RoundLaw R) : ∀ᵐ p ∂markedLaw, Good R 𝒞 p := by
  have c1 := P467.c1_holds
  have c2 := P769.c2_holds
  have h0 : ∀ᵐ x ∂S44.duoLaw, P467.Fit x.1 := by
    unfold S44.duoLaw
    exact Measure.quasiMeasurePreserving_fst.ae (P467.ae_G2.mono fun h hh => P467.fit hh)
  filter_upwards [sample_ae hR, cuttable_ae hh hL, P607.ae_mark h0, P607.ae_mark (P626.cells_G0 c1 c2), P607.ae_mark (P626.cells_fullBoundary c1 c2),
    P607.ae_mark hP] with p h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, fun s σ v hv => ⟨P467.fit (h4 s σ v hv), h5 s σ v hv⟩, h6⟩

variable {R : Reader} {𝒞 : Set (Set ℂ)} {p : MDuo} {s : Side} {σ : List ℕ}

theorem label_lt {L : Loop} {z z₁ : ℂ} {O : S49.Rim} {I : Core} {y : Core} {t : ℝ} (H : Hole 0 y L z O I) (h : AtLabel L z I t z₁) : ‖z₁‖ < 1 := by
  obtain ⟨b, hb, rfl⟩ := h
  have h1 : b (label 2 I.1 t) ∈ flat L.trace := hb.edge ▸ mem_image_of_mem b (label_circle I.1 t)
  obtain ⟨u, hu, he⟩ := H.2.2.sub h1
  rw [OnePoint.coe_injective he, points_ringWin] at hu
  exact hu.2

/-- **First half.** -/
theorem first_half (G : Good R 𝒞 p) (ho : ¬ Even σ.length) (hAt : p ∈ At s σ) {L : Loop} {z : ℂ} {O : S49.Rim} {I : Core}
    (H : Hole 0 (P615.view R (content s σ p)) L z O I) :
    ∃ L₁ O₁, Hole 0 (P615.view R p) L₁ (incl s σ p z) O₁ I ∧ rimArea O ≤ rimArea O₁ ∧
      ∀ t z₁, AtLabel L z I t z₁ → AtLabel L₁ (incl s σ p z) I t (incl s σ p z₁) := by
  obtain ⟨e, P⟩ := part_odd G.sample hAt ho
  obtain ⟨j, -, O₁, h1, h2, h3⟩ := P.lift G.cut H
  rw [← incl_eq hAt H.norm_lt] at h1 h3
  refine ⟨_, O₁, h1, h2, fun t z₁ h => ?_⟩
  rw [incl_eq hAt (label_lt H h)]
  exact h3 t z₁ h

/-- Two loops of a collection through one point are the same. -/
theorem same_loop {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint) {i j : Occurrence Γ} {u : ℂ} (h1 : u ∈ flat (occurrenceLoop i).trace)
    (h2 : u ∈ flat (occurrenceLoop j).trace) : i = j := by
  by_contra hne
  exact disjoint_left.1 (hs.2 _ _ hne) h1 h2

theorem same_off (u : Option (ℝ × Option S44.Duo)) : SameOff u u := by
  rcases u with _ | ⟨l, z⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨l, z, z, rfl, rfl, ?_⟩
    rcases z with _ | y
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨y, y, rfl, rfl, 1, one_pos, ((P469.dilDuo_eq 1 y).symm.trans (P469.dilDuo_one y)).symm⟩

end CriticalFK.P1055
#print axioms CriticalFK.P1055.good_ae
#print axioms CriticalFK.P1055.first_half
