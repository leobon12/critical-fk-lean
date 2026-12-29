import CriticalFK.P491TraceIso

/-! Interface incidences preserve the two perimeters, possibly exchanging colours. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open ST1 S03 P70 P84

lemma loopFlags_induction {n : ℕ+} {M : Decorated n} {i : Interface M.1.val M.2}
    (Q : LoopFlags M i → Prop) (hl : ∀ t, Q t → Q (loopLink t))
    (hs : ∀ t, Q t → Q (loopSeam t)) (t u : LoopFlags M i) (ht : Q t) : Q u := by
  let R : Flag n → Prop := fun a => ∀ h : comp M a = i, Q ⟨a, h⟩
  have rl : ∀ a, R a → R (across M.1.val 1 a) := by
    intro a ha h
    exact hl ⟨a, (link_component M a).symm.trans h⟩ (ha _)
  have rs : ∀ a, R a → R (seam M a) := by
    intro a ha h
    exact hs ⟨a, (seam_component M a).symm.trans h⟩ (ha _)
  have rl' : ∀ a, R (across M.1.val 1 a) = R a := fun a => propext
    ⟨fun h => by have := rl _ h; rwa [across_involutive] at this, rl a⟩
  have rs' : ∀ a, R (seam M a) = R a := fun a => propext
    ⟨fun h => by have := rs _ h; rwa [seam_involutive] at this, rs a⟩
  have he := reachable_invariant (interfaceGraph M.1.val M.2) R (fun a b hab => by
    rcases hab.2 with (h | h) | (h | h)
    · rw [← h, rl']
    · change seam M _ = _ at h; rw [← h, rs']
    · rw [← h, rl']
    · change seam M _ = _ at h; rw [← h, rs'])
    (SimpleGraph.ConnectedComponent.exact (u.property.trans t.property.symm))
  exact (he.mpr (fun _ => ht)) u.property

namespace InterfaceIso
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n}
  {i : Interface M.1.val M.2} {j : Interface N.1.val N.2} (e : InterfaceIso M N i j)

lemma bits_constant (t u : LoopFlags M i) :
    ((e.flags t).val.2 ^^ t.val.2) = ((e.flags u).val.2 ^^ u.val.2) := by
  have h : ∀ v : LoopFlags M i,
      ((e.flags v).val.2 ^^ v.val.2) = ((e.flags t).val.2 ^^ t.val.2) := by
    intro u
    apply loopFlags_induction (fun v => ((e.flags v).val.2 ^^ v.val.2) =
      ((e.flags t).val.2 ^^ t.val.2)) (t := t) (u := u) (ht := rfl)
    · intro v hv
      rw [e.link]
      change ((across N.1.val 1 (e.flags v).val).2 ^^ (across M.1.val 1 v.val).2) = _
      rw [across_bit, across_bit]
      simpa using hv
    · intro v hv
      rw [e.seam]
      change ((S03.seam N (e.flags v).val).2 ^^ (S03.seam M v.val).2) = _
      rw [seam_bit, seam_bit]
      simpa using hv
  exact (h u).symm

lemma flag_count (Q : Flag m → Prop) (R : Flag n → Prop)
    (h : ∀ t : LoopFlags M i, Q t.val ↔ R (e.flags t).val) :
    (Finset.univ.filter (fun t : Flag m => comp M t = i ∧ Q t)).card =
      (Finset.univ.filter (fun t : Flag n => comp N t = j ∧ R t)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.ofBijective
    (fun t : {t : Flag m // comp M t = i ∧ Q t} =>
      (⟨(e.flags ⟨t.val, t.property.1⟩).val,
        (e.flags ⟨t.val, t.property.1⟩).property,
        (h ⟨t.val, t.property.1⟩).mp t.property.2⟩ :
        {t : Flag n // comp N t = j ∧ R t})) ⟨?_, ?_⟩
  · intro t u htu
    have he : e.flags ⟨t.val, t.property.1⟩ = e.flags ⟨u.val, u.property.1⟩ :=
      Subtype.ext (congrArg (fun x : {t : Flag n // comp N t = j ∧ R t} => x.val) htu)
    exact Subtype.ext (congrArg (fun x : LoopFlags M i => x.val) (e.flags.injective he))
  · intro u
    let t := e.flags.symm ⟨u.val, u.property.1⟩
    have ht : Q t.val := (h t).mpr (by simpa [t] using u.property.2)
    refine ⟨⟨t.val, t.property, ht⟩, ?_⟩
    apply Subtype.ext
    exact congrArg (fun x : LoopFlags N j => x.val) (e.flags.apply_symm_apply ⟨u.val, u.property.1⟩)

lemma colours (hf : ∀ t : LoopFlags M i, firstFlag M t.val ↔ firstFlag N (e.flags t).val) :
    (∀ t : LoopFlags M i, (t.val.1.1 ∈ M.2 ↔ (e.flags t).val.1.1 ∈ N.2)) ∨
      (∀ t : LoopFlags M i, (t.val.1.1 ∈ M.2 ↔ (e.flags t).val.1.1 ∉ N.2)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceFlags_nonempty M i
  have ht₀ : comp M t₀ = i := by simpa [interfaceFlags] using ht₀
  let t : LoopFlags M i := ⟨t₀, ht₀⟩
  by_cases he : (e.flags t).val.2 = t.val.2
  · left
    intro u
    have hb := e.bits_constant t u
    rw [he, Bool.xor_self] at hb
    have hu := hf u
    unfold firstFlag at hu
    cases h1 : u.val.2 <;> cases h2 : (e.flags u).val.2 <;>
      by_cases h3 : u.val.1.1 ∈ M.2 <;> by_cases h4 : (e.flags u).val.1.1 ∈ N.2 <;>
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true] at hb hu ⊢ <;> tauto
  · right
    intro u
    have hb := e.bits_constant t u
    have hb' : ((e.flags t).val.2 ^^ t.val.2) = true := by
      cases h1 : (e.flags t).val.2 <;> cases h2 : t.val.2 <;>
        simp only [h1, h2, Bool.false_xor, Bool.true_xor, Bool.not_false,
          Bool.not_true] at he ⊢ <;> tauto
    rw [hb'] at hb
    have hu := hf u
    unfold firstFlag at hu
    cases h1 : u.val.2 <;> cases h2 : (e.flags u).val.2 <;>
      by_cases h3 : u.val.1.1 ∈ M.2 <;> by_cases h4 : (e.flags u).val.1.1 ∈ N.2 <;>
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true] at hb hu ⊢ <;> tauto

lemma perimeters (hf : ∀ t : LoopFlags M i, firstFlag M t.val ↔ firstFlag N (e.flags t).val) :
    (bluePerimeter M i = bluePerimeter N j ∧ redPerimeter M i = redPerimeter N j) ∨
      (bluePerimeter M i = redPerimeter N j ∧ redPerimeter M i = bluePerimeter N j) := by
  unfold bluePerimeter redPerimeter
  rcases e.colours hf with h | h
  · left
    constructor
    · simpa only [comp] using congrArg (fun k : ℕ => k / 2)
        (e.flag_count (fun t => t.1.1 ∈ M.2) (fun t => t.1.1 ∈ N.2) h)
    · simpa only [comp] using congrArg (fun k : ℕ => k / 2)
        (e.flag_count (fun t => t.1.1 ∉ M.2) (fun t => t.1.1 ∉ N.2) (fun t => not_congr (h t)))
  · right
    constructor
    · simpa only [comp] using congrArg (fun k : ℕ => k / 2)
        (e.flag_count (fun t => t.1.1 ∈ M.2) (fun t => t.1.1 ∉ N.2) h)
    · simpa only [comp] using congrArg (fun k : ℕ => k / 2)
        (e.flag_count (fun t => t.1.1 ∉ M.2) (fun t => t.1.1 ∈ N.2)
          (fun t => by simpa only [not_not] using not_congr (h t)))

end InterfaceIso
end CriticalFK.P491
