import CriticalFK.P988Charts

/-! P988: a positive Borel version of the canonical scale at a tree node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P988
open P609 P25 P25.Tr

/-- Positive everywhere, including at fields whose median radius is zero. -/
def nodeScale (ν : Nd) (φ : HField) (ω : Om) : ℝ :=
  Real.exp (Real.log (P467.md (P468.nodeQuantum Tr0 ν ω φ)))

theorem nodeScale_pos (ν : Nd) (φ : HField) (ω : Om) : 0 < nodeScale ν φ ω :=
  Real.exp_pos _

theorem measurable_nodeScale (ν : Nd) :
    Measurable fun q : Om × HField => nodeScale ν q.2 q.1 :=
  Real.measurable_exp.comp (Real.measurable_log.comp (P467.measurable_md.comp
    (P468.measurable_nodeQuantum (ok1 (show Kn.Vk .root from trivial)) ν)))

theorem chart_cut (ν : Nd) (ω : Om) : Tr0.ch ν (cut ν ω) = Tr0.ch ν ω := by
  apply (Tr.agree (T := Tr0) (ν := ν) (ω := cut ν ω) (ω' := ω) ?_).1
  intro κ hκ
  exact ite_eq_right fun ⟨μ, h⟩ => by
    rw [h, List.length_append] at hκ
    exact absurd hκ (not_lt.2 (Nat.le_add_left _ _))

theorem nodeScale_cut (ν : Nd) (φ : HField) (ω : Om) :
    nodeScale ν φ (cut ν ω) = nodeScale ν φ ω := by
  unfold nodeScale P468.nodeQuantum
  rw [chart_cut]

theorem disk_val {s : Side} {e : Bool} {ν : Nd} (h : IsDisk s e ν) :
    (sta .root ν).val = (cv s e, cv s e) := by
  obtain ⟨i, μ, rfl, hμ, hi⟩ := h
  simp only [sta, hμ, Kn.nxt, hi, ite_true, Kn.val]
  rfl

/-- Dilation covariance at the length-field-dependent scale of every occupied disk. -/
def NodeDil : Prop := ∀ N : Kernel Om HField, Ker .root one N →
  ∀ᵐ z ∂S41.D2.prod (Tr0.P ⊗ₘ N), ∀ s e ν,
    IsDisk s e ν → z.2.1 ∈ Tr0.ex ν →
      L (shift (pr (Tr0.ch ν z.2.1) z.2.2) (-cv s e)) =
        big (nodeScale ν z.1 z.2.1)
          (L (P467.dp (nodeScale ν z.1 z.2.1)
            (shift (pr (Tr0.ch ν z.2.1) z.2.2) (-cv s e))))

end CriticalFK.P988

#print axioms CriticalFK.P988.nodeScale_cut
#print axioms CriticalFK.P988.disk_val
