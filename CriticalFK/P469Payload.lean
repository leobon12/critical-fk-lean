import CriticalFK.P469Unique

/-! The probe enumeration does not affect the disk read at an identified jump. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

lemma sideNo_injective : Function.Injective S44.sideNo := by
  rintro (_ | _) (_ | _) h <;> simp_all [S44.sideNo, IGBlueprint.Side.select]

lemma child_side {d : S05.MarkedD} {b : CriticalBranch} {s : IGBlueprint.Side}
    {x : S44.Duo} {σ : List ℕ} {j : ℕ} {ch : S05.PinchDisk S05.D}
    (h : S44.IsChildOf d b s x σ j) (hc : b.exploration.offspring j = some ch) :
    ch.side = S44.sideNo s := by
  obtain ⟨v, ch', -, hc', -, hs, -⟩ := h
  have he : ch' = ch := Option.some.inj (hc'.symm.trans hc)
  exact he ▸ hs

/-- A samplewise consequence of the two Q15 identifications. No regularity
or law of the length path is needed for this uniqueness. -/
theorem child_time_side_injective {d : S05.MarkedD} {b : CriticalBranch} {x : S44.Duo}
    (hC : (∀ s σ, (S44.cell s x σ).isSome → ∃! j, S44.IsChildOf d b s x σ j) ∧
      ∀ j, (b.exploration.offspring j).isSome →
        ∃! p : IGBlueprint.Side × List ℕ, S44.IsChildOf d b p.1 x p.2 j)
    (hF : ∀ s, S42.Fills (S44.nestLens s x))
    (hT : ∀ s, S42.Traces (S44.nestLens s x)
      (S42.trunkPath (branchPath b) (S44.side7 s)))
    (hL : ∀ s σ j ch, S44.IsChildOf d b s x σ j → b.exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) σ)
    {j k : ℕ} {ch ch' : S05.PinchDisk S05.D}
    (hj : b.exploration.offspring j = some ch)
    (hk : b.exploration.offspring k = some ch')
    (ht : ch.time = ch'.time) (hs : ch.side = ch'.side) : j = k := by
  obtain ⟨⟨s, σ⟩, hj', -⟩ := hC.2 j (by simp [hj])
  obtain ⟨⟨s', τ⟩, hk', -⟩ := hC.2 k (by simp [hk])
  have he : s = s' := sideNo_injective
    ((child_side hj' hj).symm.trans (hs.trans (child_side hk' hk)))
  subst s'
  have hv : (S44.cell s x σ).isSome := by
    obtain ⟨v, _, hv, -⟩ := hj'
    simp [hv]
  exact identified_children_unique hj' hk' (hF s) (hT s)
    (hL s σ j ch hj' hj) (hL s τ k ch' hk' hk) (hC.1 s σ hv) ht

theorem children_unique_of (h1 : CriticalFK.S44.Q15_children)
    (h2 : CriticalFK.S44.Q15_lengths) :
    ∀ c : ℝ, S44.ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c,
      let b := S44.branchInField w.1 c w.2
      ∀ j k ch ch', b.exploration.offspring j = some ch →
        b.exploration.offspring k = some ch' → ch.time = ch'.time →
        ch.side = ch'.side → j = k := by
  intro c r hr
  filter_upwards [h1 c r hr, h2 c r hr] with u hc hl
  filter_upwards [hc, hl] with w hc hl
  dsimp only
  exact fun _ _ _ _ hj hk ht hs => child_time_side_injective hc
    (fun s => (hl.2.1 s).1) (fun s => (hl.2.1 s).2.2)
    (fun s σ j ch h hj => (hl.2.2 s σ j ch h hj).1) hj hk ht hs

lemma cutAt_of_unique {e : S05.E} {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hj : e.offspring j = some ch)
    (hu : ∀ k ch', e.offspring k = some ch' → ch'.time = ch.time →
      ch'.side = ch.side → k = j) :
    S05.cutAt e ch.time ch.side = some ch := by
  have h : ∃ k ch', e.offspring k = some ch' ∧ ch'.time = ch.time ∧ ch'.side = ch.side :=
    ⟨j, ch, hj, rfl, rfl⟩
  rw [S05.cutAt, dite_eq_left h]
  obtain ⟨ch', hk, ht, hs⟩ := Nat.find_spec h
  rw [hu _ ch' hk ht hs]
  exact hj

lemma payload_of_unique {b : CriticalBranch} {j : ℕ} {ch : S05.PinchDisk S05.D}
    {a : Side} (hj : b.exploration.offspring j = some ch) (ha : toBool a = ch.side)
    (hu : ∀ k ch', b.exploration.offspring k = some ch' → ch'.time = ch.time →
      ch'.side = ch.side → k = j) (f : S05.D → ℝ≥0∞) :
    branchJumpPayload b (ch.time, a) f = f ch.disk := by
  simp only [branchJumpPayload, S05.jumpPayload, ha, cutAt_of_unique hj hu]

/-- The root identification applies to the disk selected by time and side,
not only to the original probe slot. -/
theorem rooted_payload_of (h1 : CriticalFK.S44.Q15_children)
    (h2 : CriticalFK.S44.Q15_lengths) (h3 : CriticalFK.S44.Q15_roots) :
    ∀ c : ℝ, S44.ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c,
      let b := S44.branchInField w.1 c w.2
      ∀ s σ j v ch, S44.IsChildOf w.1 b s (S44.duoOf c w) σ j →
        S44.cell s (S44.duoOf c w) σ = some v → b.exploration.offspring j = some ch →
        ∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f →
          branchJumpPayload b (ch.time, S44.side7 s) f =
            f (S44.rootedDisk v.duo.1 (decide (Even σ.length))) := by
  intro c r hr
  filter_upwards [children_unique_of h1 h2 c r hr, h3.1 c r hr] with u hu hroot
  filter_upwards [hu, hroot] with w hu hroot
  dsimp only
  intro s σ j v ch hc hv hj f hf
  rw [payload_of_unique hj ((S44.toBool_side7 s).trans (child_side hc hj).symm)
    (fun k ch' hk ht hs => hu k j ch' ch hk hj ht hs) f]
  exact hroot s σ j v ch hc hv hj f hf

end CriticalFK.P469

#print axioms CriticalFK.P469.children_unique_of
#print axioms CriticalFK.P469.payload_of_unique
#print axioms CriticalFK.P469.rooted_payload_of
