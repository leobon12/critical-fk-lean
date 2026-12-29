import CriticalFK.P2110Ticks
import CriticalFK.P1302Codes

/-! P2110, part 10: the births of the named callers (`Env.birth`): the child (i,n+1) leaves its mother at corresponding places of the clock. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069
open P2036 (nd)
open P1374 (At)

/-- The step at which the child s of A was cut off. -/
theorem childStep_child {X : PalmSample} {A : S12.Address} {s : ℕ} {f κ r} (hd : Encodable.decode (α := Bool × ℚ × ℕ) s = some (f,κ,r)) (hκ : 0 < κ) {k : ℕ}
    (hk : (mosaicJumpIndices X A (palmBlue X) κ f)[r]? = some k) : P1302.childStep X (P873.child A s) = some k := by
  by_cases h : A = []
  · subst h
    simp only [P1302.childStep, P873.child, ite_true, List.dropLast_singleton, List.getLast?_singleton, Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel]
    rw [hd]
    simp only [Option.bind_some, not_le.2 hκ, ite_false, hk]
  · simp only [P1302.childStep, P873.child, h, ite_false, List.dropLast_concat, List.getLast?_concat, Option.bind_eq_bind, Option.bind_some]
    rw [hd]
    simp only [Option.bind_some, not_le.2 hκ, ite_false, hk]

theorem child_ne (b : S12.Address) (n : ℕ) : kid b n ≠ [] ∧ kid b n ≠ [0] := by
  rw [show kid b n = P873.child b n from P1860.kid_child b n]
  unfold P873.child
  split_ifs with h
  · simp
  · refine ⟨by simp,fun e => ?_⟩
    have := congrArg List.length e
    simp at this; exact h this

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

theorem take_child {A : S12.Address} {n : ℕ} (hn : n < A.length) (h0 : A.take (n+1) ≠ [0]) : ∃ s, A.take (n+1) = P873.child (A.take n) s := by
  have e : A.take (n+1) = A.take n ++ [A[n]] := (List.take_append_getElem hn).symm
  by_cases h : A.take n = []
  · rw [h, List.nil_append] at e
    rw [e] at h0 ⊢
    refine ⟨A[n] - 1,?_⟩
    have : A[n] ≠ 0 := fun h => h0 (by rw [h])
    simp only [P873.child, h, ite_true]
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero this)]
  · exact ⟨A[n],by rw [e]; simp [P873.child, h]⟩

namespace Env
variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

/-- **Partners of births.** -/
theorem birth (K : Set ℕ) {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {n : ℕ} (hn : n < r.address.length) (h0 : r.address.take (n+1) ≠ [0]) :
    ∃ (b : S12.Address) (I I' : ℕ → ℕ), TreeName (surfaceInput x ω) (r.address.take n) b ∧ Tied x y h ω u ω' h' l' w₀ φ θ K b I (fun _ j => I' j) ∧
      (∀ᶠ j in atTop, P1302.childStep (x.primary.finite j ω) (r.address.take (n+1)) = some (I j)) ∧ ∀ᶠ j in atTop, P1302.childStep (y.primary.finite j ω') (r'.address.take (n+1)) = some (I' j) := by
  have hlen := (E.form.form i r r' hr hr').2.2
  obtain ⟨b,h1,h2,h3,h4,h5⟩ := E.caller hr hr' hn.le
  obtain ⟨d,k1,k2,k3,k4,k5⟩ := E.caller hr hr' (Nat.succ_le_iff.2 hn)
  obtain ⟨s,e1⟩ := take_child hn h0
  have k3' := k3
  rw [Nat.succ_eq_add_one, e1] at k3'
  obtain ⟨I,τ,c,L,rfl,hI⟩ := birth_often E.fit h3 k3'
  obtain ⟨l,hl⟩ := L.born
  obtain ⟨c',e2,hborn⟩ := E.partners.kids b c h1 k1
  have hb := hborn l τ ((P1991.born_reframe z a (surfaceInput x ω) b c l τ).2 hl)
  have h0' : r'.address.take (n+1) ≠ [0] := fun he => by
    rw [Nat.succ_eq_add_one, he, e2] at k5
    obtain ⟨j,q1,q2⟩ := (k5.and ((P873.follows_root y.primary ω').2)).exists
    have := name_unique E.fine' [0] (b := kid (φ b) c') (b' := [0]) (by rw [Nat.succ_eq_add_one, he, e2] at k4; exact k4) rfl
    exact (child_ne _ _).2 this
  obtain ⟨s',e3⟩ := take_child (A := r'.address) (by rw [hlen]; exact hn) h0'
  have k5' := k5
  rw [Nat.succ_eq_add_one, e3] at k5'
  obtain ⟨I',τ',c₂,L',e4,hI'⟩ := birth_often E.fit' h5 k5'
  obtain rfl := kid_inj (e2.symm.trans e4)
  obtain ⟨l',hl'⟩ := L'.born
  obtain rfl := E.fine'.once _ _ _ _ _ _ hb hl'
  refine ⟨b,I,I',h2,⟨τ,.kid c 0,c',l,I,I',hl,e2,L.at_,L'.at_,.of_forall fun _ => rfl,fun _ => .of_forall fun _ => rfl⟩,?_,?_⟩
  · filter_upwards [hI] with j ⟨f,κ,q,g1,g2,g3⟩
    rw [e1]; exact childStep_child g1 g2 g3
  · filter_upwards [hI'] with j ⟨f,κ,q,g1,g2,g3⟩
    rw [e3]; exact childStep_child g1 g2 g3
end Env
end
end CriticalFK.P2110
