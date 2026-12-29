import CriticalFK.F06ArcMatching
import Mathlib.Topology.LocallyFinite

/-! # Gluing the edge matches to a match of finite boundary graphs -/

namespace CriticalFK.F06

open Set Function

theorem match_finite_networks {X Y E V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite E] [Nonempty Y] (A : E → Set X) (B : E → Set Y) (p : V → X) (q : V → Y)
    (f : E → X → Y) (hA : ∀ e, IsClosed (A e))
    (hf : ∀ e, ContinuousOn (f e) (A e)) (hb : ∀ e, BijOn (f e) (A e) (B e))
    (hAv : ∀ e g, e ≠ g → A e ∩ A g ⊆ range p)
    (hBv : ∀ e g, e ≠ g → B e ∩ B g ⊆ range q)
    (hfix : ∀ e v, p v ∈ A e → f e (p v) = q v)
    (hback : ∀ e v, q v ∈ B e → p v ∈ A e) :
    ∃ g : X → Y, ContinuousOn g (⋃ e, A e) ∧ InjOn g (⋃ e, A e) ∧
      ∀ e, EqOn g (f e) (A e) ∧ g '' A e = B e := by
  classical
  have hag : ∀ e j x, x ∈ A e → x ∈ A j → f e x = f j x := by
    intro e j x hxe hxj
    by_cases he : e = j
    · rw [he]
    · obtain ⟨v, rfl⟩ := hAv e j he ⟨hxe, hxj⟩
      rw [hfix e v hxe, hfix j v hxj]
  let g : X → Y := fun x => if h : ∃ e, x ∈ A e then f h.choose x else Classical.arbitrary Y
  have heq : ∀ e, EqOn g (f e) (A e) := by
    intro e x hx
    have hex : ∃ e, x ∈ A e := ⟨e, hx⟩
    dsimp only [g]
    rw [dite_eq_left hex]
    exact hag _ e x hex.choose_spec hx
  have hbij : ∀ e, BijOn g (A e) (B e) := fun e => (hb e).congr (heq e).symm
  refine ⟨g, (locallyFinite_of_finite A).continuousOn_iUnion hA
    (fun e => (hf e).congr (heq e)), ?_, fun e => ⟨heq e, (hbij e).image_eq⟩⟩
  intro x hx y hy hxy
  obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
  obtain ⟨j, hyj⟩ := mem_iUnion.1 hy
  by_cases hej : e = j
  · exact (hbij e).injOn hxe (hej.symm ▸ hyj) hxy
  have hqv : g x ∈ range q := hBv e j hej
    ⟨(hbij e).mapsTo hxe, hxy.symm ▸ (hbij j).mapsTo hyj⟩
  obtain ⟨v, hv⟩ := hqv
  have hpvE := hback e v (hv.symm ▸ (hbij e).mapsTo hxe)
  have hpvJ := hback j v ((hv.trans hxy).symm ▸ (hbij j).mapsTo hyj)
  have hefix : g (p v) = q v := (heq e hpvE).trans (hfix e v hpvE)
  have hxv : x = p v := (hbij e).injOn hxe hpvE (hv.symm.trans hefix.symm)
  have hyv : y = p v := (hbij j).injOn hyj hpvJ (hxy.symm.trans (hv.symm.trans hefix.symm))
  exact hxv.trans hyv.symm

end CriticalFK.F06
