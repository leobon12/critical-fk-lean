import CriticalFK.P73ForwardBoundary
import CriticalFK.P84Side

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {R I : Type} [Finite R] [Finite I] (G : RingData R I)

theorem ring_base_same_color (i j : I) (hij : G.w i = G.w j) :
    G.p.SameCycle (G.base i) (G.base j) := by
  cases hi : G.w i
  · have hj : G.w j = false := hij.symm.trans hi
    rw [← (G.r_false i hi).1, ← (G.r_false j hj).1]
    exact (cycleClass_eq_iff _ _ _).mp (G.r_class _ _)
  · have hj : G.w j = true := hij.symm.trans hi
    rw [← (G.b_true i hi).1, ← (G.b_true j hj).1]
    exact (cycleClass_eq_iff _ _ _).mp (G.b_class _ _)

theorem ring_base_cycle_iff (i : I) (x : R) :
    G.p.SameCycle (G.base i) x ↔ ∃ j, G.w j = G.w i ∧ x = G.base j := by
  constructor
  · intro hx
    have hh : ∀ x, (∃ j, G.w j = G.w i ∧ x = G.base j) =
        (∃ j, G.w j = G.w i ∧ G.p x = G.base j) := by
      intro x
      apply propext
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨k, hk, he⟩ := G.p_base j
        exact ⟨k,hk.trans hj,he⟩
      · rintro ⟨j, hj, he⟩
        by_cases hb : ∃ k, G.base k = x
        · obtain ⟨k, rfl⟩ := hb
          obtain ⟨l, hl, he'⟩ := G.p_base k
          have hlj : l = j := G.inj (he'.symm.trans he)
          exact ⟨k, hl.symm.trans (hlj ▸ hj), rfl⟩
        · exact (G.p_out x (fun k hk => hb ⟨k,hk⟩) j he.symm).elim
    exact (P84.sameCycle_inv G.p (fun x => ∃ j, G.w j = G.w i ∧ x = G.base j)
      (fun x => (hh x).symm) hx).mp ⟨i,rfl,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ring_base_same_color G i j hj.symm

theorem ring_base_period (i : I) :
    Function.minimalPeriod G.p (G.base i) = Nat.card {j : I // G.w j = G.w i} := by
  let e : {j : I // G.w j = G.w i} ≃ {x : R // G.p.SameCycle (G.base i) x} :=
    Equiv.ofBijective (fun j => ⟨G.base j.val, ring_base_same_color G i j.val j.property.symm⟩) ⟨by
      intro j k he
      exact Subtype.ext (G.inj (congrArg Subtype.val he)), by
      intro x
      obtain ⟨j,hj,he⟩ := (ring_base_cycle_iff G i x.val).mp x.property
      exact ⟨⟨j,hj⟩, Subtype.ext he.symm⟩⟩
  have hh := Nat.card_congr (permOrbitEquiv G.p (G.base i))
  rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at hh
  exact hh.trans (Nat.card_congr e).symm

theorem ring_red_root (i : I) (hred : G.HasRed) :
    ∃ j, G.w j = false ∧ G.p⁻¹ (G.r i) = G.base j := by
  obtain ⟨j,hj⟩ := hred
  obtain ⟨m, h1, h2⟩ := G.ind_bwd (Q := fun i => ∃ j, G.w j = false ∧ G.r i = G.p (G.base j))
    (fun i hi => by
      obtain ⟨m,h1,h2⟩ := hi
      cases hw : G.w i
      · exact ⟨i,hw,(G.r_false i hw).2.symm⟩
      · exact ⟨m,h1,(G.r_true i hw).symm.trans h2⟩)
    ⟨j,hj,(G.r_false j hj).2.symm⟩ i
  exact ⟨m,h1, by rw [h2]; exact G.p.symm_apply_apply _⟩

#print axioms ring_base_period
end CriticalFK.P73
