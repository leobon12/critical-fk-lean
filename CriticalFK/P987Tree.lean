import CriticalFK.P609Plan

/-! Deterministic state checks needed for P987. A disk cut off at an even
bead is a first final cell; a disk cut off at an odd bead has value zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P987
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P609

/-- An absorbing final state cannot have a nonfinal child. -/
theorem parent_nonfinal {k : Kn} {i : Ix} {ν : Nd}
    (h : ¬ (sta k (i :: ν)).Lf) : ¬ (sta k ν).Lf := by
  intro hp
  apply h
  change ((sta k ν).nxt i.1).Lf
  rw [leaf_nx hp]
  exact hp

/-- If the present state is not final, none of its ancestors is final. -/
theorem ancestors_nonfinal (k : Kn) : ∀ ν : Nd,
    ¬ (sta k ν).Lf → tl (Nn k) ν
  | [], _ => trivial
  | i :: ν, h => ⟨ancestors_nonfinal k ν (parent_nonfinal h), parent_nonfinal h⟩

theorem disk_state {s : Side} {e : Bool} {ν : Nd} (h : IsDisk s e ν) :
    sta .root ν = .old ⟨.P, cv s e⟩ := by
  obtain ⟨i, μ, rfl, hμ, hi⟩ := h
  change (sta .root μ).nxt i.1 = _
  rw [hμ]
  simp only [Kn.nxt, hi, ite_true]

theorem disk_value {s : Side} {e : Bool} {ν : Nd} (h : IsDisk s e ν) :
    (sta .root ν).val = (cv s e, cv s e) := by
  rw [disk_state h]
  rfl

theorem even_disk_leaf (s : Side) : (Kn.old ⟨.P, cv s true⟩).Lf := by
  show P460.p0.Leaf ⟨.P, cv s true⟩
  refine ⟨rfl, ?_⟩
  cases s
  · exact Or.inl cv_lt
  · exact Or.inr cv_rt

/-- Existing even disks belong to the first final layer of the whole tree. -/
theorem even_disk_final {s : Side} {ν : Nd} {ω : Om}
    (h : IsDisk s true ν) (hx : ω ∈ Tr0.ex ν) : Tr0.bd (Nn .root) ω ν := by
  have hl : (sta .root ν).Lf := by rw [disk_state h]; exact even_disk_leaf s
  refine ⟨⟨?_, fun hn => hn hl⟩, hx⟩
  obtain ⟨i, μ, rfl, hμ, _⟩ := h
  have hm : ¬ (sta .root μ).Lf := by rw [hμ]; exact id
  exact ⟨ancestors_nonfinal .root μ hm, hm⟩

theorem odd_disk_zero {s : Side} {ν : Nd} (h : IsDisk s false ν) :
    (sta .root ν).val = (0, 0) := by rw [disk_value h, cv_f]

/-- The root clause of `TreeLayer`, with the identity chart removed. -/
theorem root_mate (h : TreeLayer) {N : Kernel Om HField} (hN : Ker .root one N) :
    ∀ᵐ q ∂Tr0.P ⊗ₘ N, Mt .root q.1 q.2 := by
  filter_upwards [h N hN] with q hq
  have hr := hq [] rfl (mem_univ _)
  have hs : sb [] q.1 = q.1 := funext fun κ => congrArg q.1 (List.append_nil κ)
  simpa only [sta, Tr.ch, pr_id, hs] using hr

#print axioms even_disk_final
#print axioms root_mate
end CriticalFK.P987
