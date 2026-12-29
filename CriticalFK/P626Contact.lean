import CriticalFK.P626Symmetry
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! P626: removing the contact set after exchanging the two sides.
The index of a loop may change under inversion. We therefore exchange the
whole family of loops, rather than assuming that inversion preserves depth. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set

namespace CriticalFK.P626

variable {X Ω A : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Agreement away from a set null for the inner length implies domination
of the whole inner measure. The contact set need not be Borel. -/
theorem le_of_agree_off_contact {μ ν : Measure X} {C : Set X}
    (hC : μ C = 0) (hagree : μ.restrict Cᶜ = ν.restrict Cᶜ) : μ ≤ ν := by
  have hμ : μ.restrict Cᶜ = μ :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hC)
  rw [← hμ, hagree]
  exact Measure.restrict_le_self

/-- Once the finite totals agree, no extra outside mass can remain on the
contact set, and the two measures agree everywhere. -/
theorem eq_of_agree_off_contact {μ ν : Measure X} [IsFiniteMeasure μ] {C : Set X}
    (hC : μ C = 0) (hagree : μ.restrict Cᶜ = ν.restrict Cᶜ)
    (htotal : μ univ = ν univ) : μ = ν ∧ ν C = 0 := by
  have he := Measure.eq_of_le_of_measure_univ_eq
    (le_of_agree_off_contact hC hagree) htotal
  exact ⟨he, he ▸ hC⟩

/-- A simultaneous full event suffices even with a sample-dependent index
type. No measurability of the index map or length readout is required. -/
theorem ae_family_eq_of_exchange [PartialOrder A]
    {μ : Measure Ω} {T : Ω → Ω} {I : Ω → Type*}
    {inner outer : (x : Ω) → I x → A}
    (hT : Measure.QuasiMeasurePreserving T μ μ)
    (hdom : ∀ᵐ x ∂μ, ∀ i, inner x i ≤ outer x i)
    (hswap : ∀ᵐ x ∂μ, ∀ i, ∃ j : I (T x),
      inner (T x) j = outer x i ∧ outer (T x) j = inner x i) :
    ∀ᵐ x ∂μ, ∀ i, inner x i = outer x i := by
  filter_upwards [hdom, hT.ae hdom, hswap] with x hx hTx hs
  intro i
  obtain ⟨j, hi, ho⟩ := hs i
  exact le_antisymm (hx i) (by simpa only [hi, ho] using hTx j)

/-- For a family of finite inner lengths, matching the arcs and swapping
the total lengths under inversion remove the contact set simultaneously. -/
theorem ae_family_contact_eq
    {μ : Measure Ω} {T : Ω → Ω} {I : Ω → Type*}
    {inner outer : (x : Ω) → I x → Measure X}
    {contact : (x : Ω) → I x → Set X}
    (hT : Measure.QuasiMeasurePreserving T μ μ)
    (hgood : ∀ᵐ x ∂μ, ∀ i, IsFiniteMeasure (inner x i) ∧
      inner x i (contact x i) = 0 ∧
      (inner x i).restrict (contact x i)ᶜ = (outer x i).restrict (contact x i)ᶜ)
    (hswap : ∀ᵐ x ∂μ, ∀ i, ∃ j : I (T x),
      inner (T x) j univ = outer x i univ ∧
      outer (T x) j univ = inner x i univ) :
    ∀ᵐ x ∂μ, ∀ i, inner x i = outer x i ∧ outer x i (contact x i) = 0 := by
  have hdom : ∀ᵐ x ∂μ, ∀ i, inner x i univ ≤ outer x i univ := by
    filter_upwards [hgood] with x hx
    intro i
    exact (le_of_agree_off_contact (hx i).2.1 (hx i).2.2) univ
  have he := ae_family_eq_of_exchange hT hdom hswap
  filter_upwards [hgood, he] with x hx he
  intro i
  haveI := (hx i).1
  exact eq_of_agree_off_contact (hx i).2.1 (hx i).2.2 (he i)

end CriticalFK.P626

#print axioms CriticalFK.P626.le_of_agree_off_contact
#print axioms CriticalFK.P626.eq_of_agree_off_contact
#print axioms CriticalFK.P626.ae_family_eq_of_exchange
#print axioms CriticalFK.P626.ae_family_contact_eq
