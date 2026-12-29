import CriticalFK.P1041Defs
import CriticalFK.P1041Big

/-! P1041: the assembler is correct on `Fits`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P1041
open ST3 (Loop NonconstantLoop LoopCollection Occurrence occurrenceLoop Sphere)
open P990 (K Chart DiskCode DiskFamily chartMap Fits)
open P609 (Lc L Seen Sm)

local instance : PolishSpace Loop := ST3.loop_polish

section
variable {s : Side} {n : ℕ} {f : SphereMap} {Γ : LoopCollection} {d : DiskFamily}

/-- The occupied addresses with their codes. -/
abbrev Adr (d : DiskFamily) := {q : List ℕ × DiskCode // d q.1 = some q.2}
/-- The collection at an address. -/
abbrev At (s : Side) (n : ℕ) (q : Adr d) : LoopCollection := Lc s (decide (Even (q.1.1.length + n))) q.1.2.2.2
/-- All loops of all disks. -/
abbrev Ix (s : Side) (n : ℕ) (d : DiskFamily) := Σ q : Adr d, Occurrence (At s n q)

def img (k : Ix s n d) : Loop := im (ext k.1.1.2.1) (occurrenceLoop k.2)

theorem total_eq : total s n d = Measure.sum fun k : Ix s n d => Measure.dirac (img k) := by
  refine Measure.ext fun E hE => ?_
  rw [total, Measure.sum_apply _ hE, Measure.sum_apply _ hE, ENNReal.tsum_sigma']
  have hi : Function.Injective fun q : Adr d => q.1.1 := by
    rintro ⟨⟨τ, p⟩, h⟩ ⟨⟨τ', p'⟩, h'⟩ (rfl : τ = τ')
    obtain rfl : p = p' := Option.some.inj (h.symm.trans h')
    rfl
  rw [← hi.tsum_eq]
  · refine tsum_congr fun q => ?_
    unfold term
    rw [q.2]
    exact Measure.sum_apply _ hE
  · intro τ hτ
    cases hd : d τ with
    | none => exact absurd (show term s (decide (Even (τ.length + n))) τ d E = 0 by unfold term; rw [hd]; rfl) hτ
    | some p => exact ⟨⟨(τ, p), hd⟩, rfl⟩

theorem asm_seen (hf : P25.Gd f) (h : Fits s n f Γ d) : Seen f Γ (asm s n d) := by
  have hcl : closure (f '' half) = f '' K := P609.image_cl hf.cont subset_closure
  choose b hb using fun q : Adr d => (h.1 q.1.1 q.1.2.1 q.1.2.2 q.2).2
  have hinj : ∀ q : Adr d, InjOn (ext q.1.2.1) K := fun q => (h.1 q.1.1 q.1.2.1 q.1.2.2 q.2).1.congr (ext_eq _).symm
  have htr : ∀ k : Ix s n d, (img k).trace = chartMap k.1.1.2.1 '' (occurrenceLoop k.2).trace := fun k => by
    rw [img, im_trace]; exact ((ext_eq _).mono (hb k.1 k.2).2.1).image_eq
  have hK : ∀ k : Ix s n d, (img k).trace ⊆ K := fun k => by
    rw [htr]; exact image_subset_iff.2 fun x hx => P990.chartMap_maps _ ((hb k.1 k.2).2.1 hx)
  have hS : ∀ k : Ix s n d, (img k).IsSimple := fun k =>
    im_simple (hb k.1 k.2).1 ((hinj k.1).mono (hb k.1 k.2).2.1)
  have hT : ∀ k : Ix s n d, (occurrenceLoop (b k.1 k.2).1).trace = f '' (img k).trace := fun k => by
    rw [(hb k.1 k.2).2.2, htr, image_comp]
  let g : Ix s n d → {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure (f '' half)} := fun k =>
    ⟨(b k.1 k.2).1, by rw [hT, hcl]; exact image_mono (hK k)⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨q, j⟩ ⟨q', j'⟩ e
      have e1 : (b q j).1 = (b q' j').1 := congrArg Subtype.val e
      have hu := (h.2 (b q j).1 (g ⟨q, j⟩).2).unique ⟨_, _, q.2, (b q j).2⟩ ⟨_, _, q'.2, by rw [e1]; exact (b q' j').2⟩
      obtain rfl : q = q' := by
        obtain ⟨⟨τ, p⟩, hp⟩ := q
        obtain ⟨⟨τ', p'⟩, hp'⟩ := q'
        obtain rfl : τ = τ' := hu
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        rfl
      rw [(b q).injective (Subtype.ext e1)]
    · rintro ⟨i, hi⟩
      obtain ⟨τ, ⟨F, y, hd, ht⟩, -⟩ := h.2 i hi
      let q : Adr d := ⟨(τ, (F, y)), hd⟩
      exact ⟨⟨q, (b q).symm ⟨i, ht⟩⟩, Subtype.ext (by
        show ((b q) ((b q).symm ⟨i, ht⟩)).1 = i
        rw [(b q).apply_symm_apply])⟩
  let l : Ix s n d → NonconstantLoop := fun k => ⟨img k, P38.simple_loop_positive_diameter (hS k)⟩
  have hl : P38.LocallyFiniteLoops l := fun ε hε => by
    obtain ⟨δ, hδ, hD⟩ := big_image hf.cont hf.inj hε
    refine ((ST3.finite_large_occurrences Γ δ hδ).preimage
      (f := fun k => (g k).1) (Subtype.val_injective.comp hg.1).injOn).subset fun k hk => ?_
    show δ < Metric.diam (occurrenceLoop (b k.1 k.2).1).trace
    rw [hT]
    exact hD _ (hK k) hk
  have he : asm s n d = P38.indexedCollection l hl := by
    rw [asm, total_eq, ← P13.recoverCollection_counting (P38.indexedCollection l hl), P38.counting_indexedCollection]
  rw [he]
  refine ⟨(P38.indexedOccurrenceEquiv l hl).symm.trans (Equiv.ofBijective g hg), fun i => ?_⟩
  obtain ⟨k, rfl⟩ := (P38.indexedOccurrenceEquiv l hl).surjective i
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨hS k, hK k, hT k⟩

end

end CriticalFK.P1041
