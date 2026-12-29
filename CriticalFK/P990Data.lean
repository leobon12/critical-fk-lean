import CriticalFK.P990Basic

/-! A compact-domain code for the charts of the disks below one bead.
Only values on the closed half-plane are recorded. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P990
open ST3 (LoopCollection Occurrence occurrenceLoop)
open S44 (Duo Node bead cell duoLaw)
open P609 (Seen Sm L Lc)

abbrev K := (closure half : Set Sph)
abbrev Chart := C(K, K)
abbrev DiskCode := Chart × Duo
abbrev DiskFamily := List ℕ → Option DiskCode

/-- Total extension; values outside `K` have no geometric role. -/
def chartMap (F : Chart) : SphereMap := fun z =>
  if hz : z ∈ K then (F ⟨z, hz⟩ : Sph) else z

theorem chartMap_coe (F : Chart) (z : K) : chartMap F z = F z := by
  simp [chartMap, z.property]

theorem chartMap_cont (F : Chart) : ContinuousOn (chartMap F) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : K => chartMap F z)
  exact (continuous_subtype_val.comp F.continuous).congr
    fun z => (chartMap_coe F z).symm

theorem chartMap_maps (F : Chart) : MapsTo (chartMap F) K K := by
  intro z hz
  simpa only [chartMap, dite_eq_left hz] using (F ⟨z, hz⟩).property

theorem region_congr {f g : SphereMap} (he : EqOn f g K) :
    closure (f '' half) = closure (g '' half) :=
  congrArg closure (image_congr fun _z hz => he (subset_closure hz))

theorem seen_congr {f g : SphereMap} {Γ Δ : LoopCollection}
    (he : EqOn f g K) (h : Seen f Γ Δ) : Seen g Γ Δ := by
  have hu := region_congr he
  unfold Seen at h ⊢
  rw [← hu]
  exact P612.loopsBy_congr he h

/-- Agreement between one actual descendant disk and its local code. -/
def Matches (f : SphereMap) (v : Option Node) (p : Option DiskCode) : Prop :=
  match v, p with
  | none, none => True
  | some w, some (F, y) => w.duo = y ∧
      EqOn w.chart (f ∘ chartMap F) K ∧ InjOn (chartMap F) K
  | _, _ => False

theorem Matches.forward {f : SphereMap} {v : Option Node} {p : Option DiskCode}
    (h : Matches f v p) {F : Chart} {y : Duo} (hp : p = some (F, y)) :
    ∃ w, v = some w ∧ w.duo = y ∧
      EqOn w.chart (f ∘ chartMap F) K ∧ InjOn (chartMap F) K := by
  subst p
  cases v with
  | none => exact h.elim
  | some w => exact ⟨w, rfl, h⟩

theorem Matches.backward {f : SphereMap} {v : Option Node} {p : Option DiskCode}
    (h : Matches f v p) {w : Node} (hv : v = some w) :
    ∃ F, p = some (F, w.duo) ∧
      EqOn w.chart (f ∘ chartMap F) K ∧ InjOn (chartMap F) K := by
  subst v
  cases p with
  | none => exact h.elim
  | some p =>
    obtain ⟨he, hc, hi⟩ := h
    exact ⟨p.1, by rw [he], hc, hi⟩

/-- The measurable local recursion agrees with all descendant disks. -/
def Models (d : Side → ℕ → Duo → DiskFamily) : Prop :=
  ∀ᵐ x ∂duoLaw, ∀ s σ v, σ ≠ [] → bead s x σ = some v → ∀ τ,
    Matches v.chart (cell s x (τ ++ σ)) (d s σ.length v.duo τ)

/-- A loop in a bead belongs to exactly one of its descendant disks. -/
def DescendantPartition : Prop := ∀ᵐ x ∂duoLaw, ∀ s σ v,
  σ ≠ [] → bead s x σ = some v → ∀ i : Occurrence (L x.2),
    (occurrenceLoop i).trace ⊆ closure (v.chart '' half) →
    ∃! τ : List ℕ, ∃ w, cell s x (τ ++ σ) = some w ∧
      (occurrenceLoop i).trace ⊆ closure (w.chart '' half)

/-- The geometric information needed by a countable loop assembler. -/
def Fits (s : Side) (n : ℕ) (f : SphereMap) (Γ : LoopCollection)
    (d : DiskFamily) : Prop :=
  (∀ τ F y, d τ = some (F, y) → InjOn (chartMap F) K ∧
    Seen (f ∘ chartMap F) Γ (Lc s (decide (Even (τ.length + n))) y.2)) ∧
  ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ closure (f '' half) →
    ∃! τ : List ℕ, ∃ F y, d τ = some (F, y) ∧
      (occurrenceLoop i).trace ⊆ closure ((f ∘ chartMap F) '' half)

/-- Convert chart agreement and the descendant partition to the input of
the loop assembler. This uses `Cells` only at actual descendant disks. -/
theorem fits_of_models {d : Side → ℕ → Duo → DiskFamily}
    (hm : Models d) (hp : DescendantPartition) (hc : P609.Cells) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, σ ≠ [] → bead s x σ = some v →
      Fits s σ.length v.chart (L x.2) (d s σ.length v.duo) := by
  filter_upwards [hm, hp, hc] with x hmx hpx hcx
  intro s σ v hσ hv
  have m := hmx s σ v hσ hv
  refine ⟨?_, ?_⟩
  · intro τ F y hd
    obtain ⟨w, hw, hy, he, hi⟩ := (m τ).forward hd
    refine ⟨hi, ?_⟩
    have hs := seen_congr he (hcx s (τ ++ σ) w hw)
    simpa only [List.length_append, hy] using hs
  · intro i hi
    obtain ⟨τ, ⟨w, hw, ht⟩, hu⟩ := hpx s σ v hσ hv i hi
    obtain ⟨F, hd, he, -⟩ := (m τ).backward hw
    refine ⟨τ, ⟨F, w.duo, hd, ?_⟩, ?_⟩
    · rwa [← region_congr he]
    · rintro τ' ⟨F', y', hd', ht'⟩
      obtain ⟨w', hw', -, he', -⟩ := (m τ').forward hd'
      exact hu τ' ⟨w', hw', by rwa [region_congr he']⟩

end CriticalFK.P990
