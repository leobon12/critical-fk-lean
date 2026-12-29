import CriticalFK.P1741Cap
import CriticalFK.P1741Trace

/-! P1741: `I01.U10_10_intersections_real` for both colours of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1741
open ST1 I01

/-- A point of the real trace lies on a step of a valid separator (both colours). -/
theorem trace_step {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (red : Bool) (ell : ℝ)
    {coins : ℕ → Bool} {j : ℕ}
    (hv : S19.ValidSeparator (Coloured.geometryOf J red ell coins) (separatorCandidate J.sample j))
    {z : Sphere} (hz : z ∈ (separatorCandidate J.sample j).realTrace) :
    ∃ u ∈ (separatorCandidate J.sample j).vertices, ∃ v ∈ (separatorCandidate J.sample j).vertices,
      siteAdjacent J.sample u v ∧ z ∈ siteEdgeTrace J.sample u v := by
  have hch : (separatorCode j).1.IsChain (siteAdjacent J.sample) := hv.2.1
  obtain ⟨i, u, v, hu, hw, hz⟩ := (mem_trace J.sample).1 hz
  refine ⟨u, List.mem_of_getElem? hu, v, List.mem_of_getElem? hw, ?_, hz⟩
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hw
  have := (List.isChain_iff_getElem.1 hch) i h2
  rwa [h1', h2'] at this

/-- **Contact for both colours**, from the encoding of disks and the drawing of the segment. -/
theorem U10_10_intersections_real_of (hd : CriticalFK.I01.DiskEncoding)
    (hg : CriticalFK.I01.SegmentGeometryRealization) :
    CriticalFK.I01.U10_10_intersections_real := by
  intro red ell ξ p x e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂
  change S19.GoodWitness (Coloured.drawing red ell p x) e c scale T k N t₁ j₁ →
    S19.GoodWitness (Coloured.drawing red ell p x) e c scale T k N t₂ j₂ →
    S19.ComponentInterval (Coloured.drawing red ell p x) j₁ t₁ l₁ r₁ →
    S19.ComponentInterval (Coloured.drawing red ell p x) j₂ t₂ l₂ r₂ →
    l₁ < l₂ → l₂ < r₁ → r₁ < r₂ →
    ∃ u ∈ ((Coloured.drawing red ell p x).candidates j₁).vertices,
    ∃ v ∈ ((Coloured.drawing red ell p x).candidates j₂).vertices,
      (Coloured.drawing red ell p x).distance u v ≤ 1
  have hin := tip_inside hd hg red ell p x
  intro h₁ h₂ hi₁ hi₂ hl hm hr
  cases hJ : Coloured.joinedAt red x.1 with
  | none =>
    have h := h₁.1.1
    simp [Coloured.drawing, hJ, emptySegmentGeometry, emptySeparator] at h
  | some J =>
    have hE : Coloured.ExactAt red J := by
      unfold Coloured.joinedAt at hJ
      split_ifs at hJ with h
      exact Option.some.inj hJ ▸ h.choose_spec
    have hgeo : Coloured.drawing red ell p x = Coloured.geometryOf J red ell x.2 := by
      simp only [Coloured.drawing, hJ]
    rw [hgeo] at hin h₁ h₂ hi₁ hi₂ ⊢
    have hmeet := P507.witness_real_contact hin
      (trace_connected J.sample _ h₁.1.2.1) (trace_connected J.sample _ h₂.1.2.1)
      h₁ h₂ hi₁ hi₂ hl hm hr
    cases red with
    | true => exact P1257.Red.red_contact ell x.2 (cap_not_physical hE ell x.2) h₁.1 h₂.1 hmeet
    | false =>
      obtain ⟨z, hz, hz'⟩ := hmeet
      obtain ⟨u, hu, v, hv, ha, hzu⟩ := trace_step false ell h₁.1 hz
      obtain ⟨u', hu', v', hv', ha', hzu'⟩ := trace_step false ell h₂.1 hz'
      obtain ⟨w, hw, w', hw', hle⟩ := P507.edge_contact J.sample ha ha' hzu hzu'
      refine ⟨w, ?_, w', ?_, hle⟩
      · rcases hw with rfl | rfl <;> assumption
      · rcases hw' with rfl | rfl <;> assumption

end CriticalFK.P1741
#print axioms CriticalFK.P1741.U10_10_intersections_real_of
