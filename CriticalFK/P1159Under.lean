import CriticalFK.P1159Nest

/-! P1159: the step of a caller which cuts off the disk at an address. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153 S48

section eventual
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a l : S12.Address} {v : S12.PrimaryNode}

/-- **The step of the caller a which cuts off the disk at l**: either there is none from some size on, or it is the step
at a jump of the limit. -/
theorem cut_step (g : P1374.Base p ω) (hF : P1483.Full p ω) (hv : (p.limit ω).tree a = .inr v) (l : S12.Address) :
    (¬ (∃ k, Under (P873.child a k) l) ∧ ∀ᶠ j in atTop, ∀ (s : ℕ) e d, (requestTrace (p.finite j ω) a)[s]? = some e →
        finiteCaller (p.finite j ω) l = some d → ¬ range d.disk.dart ⊆ range e.child.dart) ∨
      ∃ (k : ℕ) (I : ℕ → ℕ) (τ : ℝ≥0), Under (P873.child a k) l ∧ G (path v) τ ≠ 0 ∧ P1374.At p ω a v I τ ∧
        (∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
          finiteCaller (p.finite j ω) (P873.child a k) = some (detachedCaller (p.finite j ω).2.1 c e)) ∧
        ∀ᶠ j in atTop, I j < (requestTrace (p.finite j ω) a).length ∧
          ∀ (s : ℕ) e d, (requestTrace (p.finite j ω) a)[s]? = some e → finiteCaller (p.finite j ω) l = some d →
            (range d.disk.dart ⊆ range e.child.dart ↔ s = I j) := by
  by_cases h : ∃ k, Under (P873.child a k) l
  · right
    obtain ⟨k, hk⟩ := h
    obtain ⟨I, τ, h1, h2, h3⟩ := P1483.kid_step g hF hv k
    refine ⟨k, I, τ, hk, h1, h2, h3, ?_⟩
    filter_upwards [h3, hF l] with j ⟨e, c, q1, q2, q3⟩ ⟨d', r1, r2⟩
    refine ⟨(List.getElem?_eq_some_iff.1 q1).1, fun s e' d hs hd => ?_⟩
    cases r1.symm.trans hd
    have h4 := sub_of_under hd q3 hk
    rw [P505.detachedCaller_disk] at h4
    constructor
    · intro h5
      exact step_eq hs q1 r2 h5 h4
    · rintro rfl
      cases q1.symm.trans hs
      exact h4
  · refine Or.inl ⟨h, ?_⟩
    filter_upwards [hF l, hF (P873.child l 0), hF (P873.child l 1)] with j ⟨d', r1, r2⟩ k0 k1 s e d hs hd h5
    cases r1.symm.trans hd
    cases hc : finiteCaller (p.finite j ω) a with
    | none => simp [requestTrace, hc] at hs
    | some c =>
      obtain ⟨i, hi⟩ := P1483.kid_name hc hs
      refine h ⟨i, under_of_sub hd r2 (fun i hi => ?_) hi (by rwa [P505.detachedCaller_disk])⟩
      interval_cases i
      exacts [k0, k1]

end eventual
end CriticalFK.P1159
#print axioms CriticalFK.P1159.cut_step
