import CriticalFK.S08DefsCuts
import CriticalFK.P650Geometry
import CriticalFK.P38SimpleLoop
import CriticalFK.P170Unique

/-! P1966: two collections of simple disjoint loops of the open disk which decorate one side by one chart are equal. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1966
open ST3 S08

theorem mult_le {Δ : LoopCollection} (h : Δ.IsSimpleDisjoint) (a : NonconstantLoop) : Δ.multiplicity a ≤ 1 := by
  by_contra hc
  have h1 : 1 < Δ.multiplicity a := not_le.1 hc
  let i : Occurrence Δ := ⟨(a,0),by exact zero_lt_one.trans h1⟩
  let j : Occurrence Δ := ⟨(a,1),h1⟩
  have hij : i ≠ j := fun e => by simpa [i, j] using congrArg (fun k : Occurrence Δ => k.val.2) e
  obtain ⟨z, hz⟩ := P170.trace_nonempty a.val
  exact (h.2 i j hij).le_bot ⟨hz, hz⟩

theorem decor_sub {Γ Δ Δ' : LoopCollection} {U : Set ST3.Sphere} {e : SphereClosureMap} (he : Function.Injective e)
    (h : InteriorDecoration Γ Δ U e) (h' : InteriorDecoration Γ Δ' U e) (l : P650.LoopsIn Δ) (l' : P650.LoopsIn Δ') {a : NonconstantLoop}
    (ha : Δ.multiplicity a ≠ 0) : Δ'.multiplicity a ≠ 0 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  let i : Occurrence Δ := ⟨(a,0),Nat.pos_of_ne_zero ha⟩
  let j : Occurrence Δ' := b'.symm (b i)
  have inj : InjOn (closureExtension e) (Metric.closedBall 0 1) := fun x hx y hy hxy => by
    simp only [closureExtension, dite_eq_left hx, dite_eq_left hy] at hxy
    exact congrArg Subtype.val (he hxy)
  have sub : ∀ {T : Set ST3.Sphere}, T ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1 → {z : ℂ | OnePoint.some z ∈ T} ⊆ Metric.closedBall 0 1 := fun hT z hz => by
    obtain ⟨w, hw, hwz⟩ := hT hz
    exact OnePoint.coe_injective hwz ▸ Metric.ball_subset_closedBall hw
  have e1 : closureExtension e '' {z : ℂ | OnePoint.some z ∈ (occurrenceLoop i).trace} =
      closureExtension e '' {z : ℂ | OnePoint.some z ∈ (occurrenceLoop j).trace} := by
    rw [← hb i, ← hb' j, Equiv.apply_symm_apply]
  have e2 := (inj.image_eq_image_iff (sub (l.2 i)) (sub (l'.2 j))).1 e1
  have back : ∀ {T : Set ST3.Sphere}, T ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1 → OnePoint.some '' {z : ℂ | OnePoint.some z ∈ T} = T := fun hT =>
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun x hx => by
      obtain ⟨w, -, rfl⟩ := hT hx
      exact ⟨w, hx, rfl⟩
  have e3 : (occurrenceLoop i).trace = (occurrenceLoop j).trace := by rw [← back (l.2 i), ← back (l'.2 j), e2]
  have e4 : a = j.val.1 := Subtype.ext (P38.simple_loop_eq_of_trace (l.1.1 i) (l'.1.1 j) e3)
  rw [e4]
  exact (Nat.zero_le _).trans_lt j.property |>.ne'

theorem decor_eq {Γ Δ Δ' : LoopCollection} {U : Set ST3.Sphere} {e : SphereClosureMap} (he : Function.Injective e)
    (h : InteriorDecoration Γ Δ U e) (h' : InteriorDecoration Γ Δ' U e) (l : P650.LoopsIn Δ) (l' : P650.LoopsIn Δ') : Δ = Δ' := by
  have k : ∀ a, Δ.multiplicity a = Δ'.multiplicity a := fun a => by
    have h1 := mult_le l.1 a
    have h2 := mult_le l'.1 a
    have h3 := decor_sub he h h' l l' (a := a)
    have h4 := decor_sub he h' h l' l (a := a)
    omega
  obtain ⟨m, f⟩ := Δ
  obtain ⟨m', f'⟩ := Δ'
  obtain rfl : m = m' := funext k
  rfl

end CriticalFK.P1966
