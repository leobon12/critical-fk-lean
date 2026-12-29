import CriticalFK.P701Gaps
import CriticalFK.P571Codes
import CriticalFK.I01StatementsActualSpatial

/-! P1625: `P701.MovedKernels` with one more clause on the reading. `I01.IsProfileReading` fixes the map R of Lemma 7.20
only at the signatures which surfaces have; nothing in it says that R reads moved places as the profiles of moved
tests. This is the new clause. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1625
open I01

/-- `I01.L7_20_readout_actual` with the new clause. -/
def L7_20_readout_repaired : Prop := P701.MovingReadout

theorem L7_20_readout_of (h : L7_20_readout_repaired) : L7_20_readout_actual := h.imp fun _ h => h.1

def MovedKernels_repaired : Prop := P701.MovedKernels

/-! Places under a similarity. -/

theorem affine_homeo (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    ∃ B : ST1.Sphere ≃ₜ ST1.Sphere, ⇑B = P701.affineSphere z a := by
  let h : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft z)
  exact ⟨h.onePointCongr, rfl⟩

theorem ballUnion_open (i : ℕ) : IsOpen (ballUnion i) := P571.region_open _ _

/-- Rational unions of balls are a basis. -/
theorem ballUnion_basis {p : ST1.Sphere} {U : Set ST1.Sphere} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ i, p ∈ ballUnion i ∧ ballUnion i ⊆ U := by
  obtain ⟨c, k, h1, h2⟩ := P571.exists_code isCompact_singleton hU (singleton_subset_iff.2 hp)
  have e : ballUnion (Encodable.encode c) = region c 0 := by simp [ballUnion]
  refine ⟨Encodable.encode c, by rw [e]; exact h1 rfl, ?_⟩
  rw [e]
  exact (P571.region_mono c (by positivity)).trans (h2 k le_rfl)

theorem meets_moved (z : ℂ) {a : ℂ} (ha : a ≠ 0) (P : Set ST1.Sphere) (i : ℕ) :
    (P701.affineSphere z a ⁻¹' P ∩ ballUnion i).Nonempty ↔
      ∃ i', ballUnion i' ⊆ P701.affineSphere z a '' ballUnion i ∧ (P ∩ ballUnion i').Nonempty := by
  obtain ⟨B, hB⟩ := affine_homeo z ha
  rw [← hB]
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨i', h3, h4⟩ := ballUnion_basis (B.isOpenMap _ (ballUnion_open i)) (mem_image_of_mem B h2)
    exact ⟨i', h4, B p, h1, h3⟩
  · rintro ⟨i', h1, p, h2, h3⟩
    obtain ⟨w, hw, rfl⟩ := h1 h3
    exact ⟨w, h2, hw⟩

/-- The places of y are the moved places of x, if the pieces are preimages. -/
theorem places_of_pieces {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {z a : ℂ} (ha : a ≠ 0) {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks}
    {s' : Ω' × MosaicMarks}
    (h : ∀ r, P701.pieceSet y c b s' r = P701.affineSphere z a ⁻¹' P701.pieceSet x c b s r) :
    blockPlaces .marks y c b s' = movedPlaces z a (blockPlaces .marks x c b s) := by
  rw [P701.blockPlaces_eq, P701.blockPlaces_eq]
  funext r i
  unfold movedPlaces
  rw [h r]
  simp only [meets_moved z ha, decide_eq_true_eq]

theorem movedPlaces_measurable (z a : ℂ) : Measurable (movedPlaces z a) := by
  refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : (fun w : ℕ → ℕ → Bool => movedPlaces z a w r i) ⁻¹' {true} =
      ⋃ i', {w | ballUnion i' ⊆ P701.affineSphere z a '' ballUnion i} ∩ (fun w : ℕ → ℕ → Bool => w r i') ⁻¹' {true} := by
    ext w; simp [movedPlaces]
  rw [h]
  exact .iUnion fun i' => (MeasurableSet.const _).inter
    (((measurable_pi_apply i').comp (measurable_pi_apply r)) (measurableSet_singleton true))

theorem movedSignature_measurable (z a : ℂ) : Measurable (movedSignature z a) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((movedPlaces_measurable z a).comp measurable_snd.snd))

end CriticalFK.P1625
