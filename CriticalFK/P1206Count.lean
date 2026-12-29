import CriticalFK.P1207Half

/-! P1206, 6: the region of a record is a countable union of recorded events of
finite Campbell mass. The windows are those of P1207. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1206
open S10 P1018 P1065 P1207

/-- Almost sure statements on the region are tested on recorded events of finite mass. -/
theorem ae_region {a : ST3.Sphere} {ρ : Measure WallSample} [IsProbabilityMeasure ρ] {s : Side}
    {R : Set PalmSample} {outer : PalmSample → Measure S10.Wall}
    (hv : ∀ᵐ x ∂ρ, ValidSystem false x.2)
    (hR : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s}))
    {𝓑 : MeasurableSpace PalmSample} (hle : 𝓑 ≤ Prod.instMeasurableSpace)
    (hRm : MeasurableSet[𝓑] R) (hW : Measurable[𝓑] (Prod.snd : PalmSample → S10.Wall))
    (ho : Measurable[𝓑] outer) {Q : PalmSample → Prop}
    (h : ∀ E : Set PalmSample, MeasurableSet[𝓑] E → E ⊆ R → wallCampbell ρ E < ∞ →
      ∀ᵐ x ∂(wallCampbell ρ).restrict E, Q x) :
    ∀ᵐ x ∂wallCampbell ρ, x ∈ R → Q x := by
  have hm := fun i => measurableSet_win hRm hW ho s i
  have h1 : ∀ i, ∀ᵐ x ∂wallCampbell ρ, x ∈ Win R outer s i → Q x := fun i =>
    (ae_restrict_iff' (hle _ (hm i))).1
      (h _ (hm i) (fun _ hx => hx.1) (mass_le (hle _ (hm i)) (win_unique hv hR i)))
  have h2 : ∀ᵐ x ∂wallCampbell ρ, a ∉ x.2.side s → ∃ i, x ∈ Win R outer s i := by
    refine (P208.ae_wallCampbell_iff ρ _).2 ?_
    filter_upwards [win_cover hv hR] with x hx W hWx ha
    obtain ⟨i, hi, he⟩ := hx W hWx ha
    refine ⟨i, ?_⟩
    have h3 := (mem_mark (win_default R outer s i) x).2 hi
    rwa [mark, he] at h3
  filter_upwards [ae_all_iff.2 h1, h2, hR] with x hx hc hr hxR
  obtain ⟨i, hi⟩ := hc (hr.1.1 hxR)
  exact hx i hi

end CriticalFK.P1206
