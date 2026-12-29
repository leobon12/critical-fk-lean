import CriticalFK.P1408Reduction
import CriticalFK.P1408Continuity

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1408

def Geometry.anchor_left {O : Window} (g : Geometry O) : C(g.Anchors, g.W) where
  toFun p := ⟨p.val.1, g.property.2.1 (subset_closure (g.property.2.2.2 p.property.1))⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

def Geometry.anchor_right {O : Window} (g : Geometry O) : C(g.Anchors, g.W) where
  toFun p := ⟨p.val.2, g.property.2.1 (subset_closure (g.property.2.2.2 p.property.2.1))⟩
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem length_continuous {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (g : Geometry O) (a s : ℚ) :
    Continuous (fun p : g.Anchors => (g.witness p a s).length d) := by
  exact (continuous_internal hd (W := g.W) (domain_open _ _)).comp
    (g.anchor_left.continuous.prodMk g.anchor_right.continuous)

theorem exit_left_continuous {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (g : Geometry O) (a s : ℚ) :
    Continuous (fun p : g.Anchors => (g.witness p a s).exit d p.val.1) := by
  change Continuous (fun p : g.Anchors =>
    ⨅ q ∈ g.W \ g.K, P02.internalDistance d g.W p.val.1 q)
  have h := (continuous_exit hd (W := g.W) (domain_open _ _) g.K).comp g.anchor_left.continuous
  exact h

theorem exit_right_continuous {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (g : Geometry O) (a s : ℚ) :
    Continuous (fun p : g.Anchors => (g.witness p a s).exit d p.val.2) := by
  change Continuous (fun p : g.Anchors =>
    ⨅ q ∈ g.W \ g.K, P02.internalDistance d g.W p.val.2 q)
  have h := (continuous_exit hd (W := g.W) (domain_open _ _) g.K).comp g.anchor_right.continuous
  exact h

theorem budget_continuous {Ω : Type} {O : Window} {W : ℕ → Type}
    {E : S17.PassageData Ω O W} {ω : Ω} (hc : EndpointRegular E ω) (g : Geometry O) :
    Continuous (fun p : g.Anchors => S17.F_U E ω g.U p.val.1 p.val.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  exact (endpoint_continuousAt hc (U := g.U) (domain_open _ _) p.property.2.2.2).comp
    (f := fun q : g.Anchors => q.val) (x := p) continuous_subtype_val.continuousAt

/-- A successful test is open in the space of admissible anchor pairs. Exit
distances are allowed to be infinite; their continuity is in `ENNReal`. -/
theorem event_open {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (hc : EndpointRegular E ω)
    (g : Geometry O) (a s : ℚ) (c : ℝ) :
    IsOpen {p : g.Anchors | ω ∈ (g.witness p a s).event E (fun _ => d) c 0} := by
  have hl := length_continuous hd g a s
  have he₀ := exit_left_continuous hd g a s
  have he₁ := exit_right_continuous hd g a s
  have hb := budget_continuous hc g
  have hs : Continuous (fun p : g.Anchors =>
      ENNReal.ofReal (s : ℝ) * (g.witness p a s).length d) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp hl
  have hcc : Continuous (fun p : g.Anchors =>
      ENNReal.ofReal (c - 0) * (g.witness p a s).length d) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp hl
  change IsOpen {p : g.Anchors | ENNReal.ofReal (a : ℝ) < (g.witness p a s).length d ∧
    (g.witness p a s).length d < ENNReal.ofReal (2 * (a : ℝ)) ∧
    ENNReal.ofReal (s : ℝ) * (g.witness p a s).length d < (g.witness p a s).exit d p.val.1 ∧
    ENNReal.ofReal (s : ℝ) * (g.witness p a s).length d < (g.witness p a s).exit d p.val.2 ∧
    ENNReal.ofReal (c - 0) * (g.witness p a s).length d < S17.F_U E ω g.U p.val.1 p.val.2}
  exact (isOpen_lt (continuous_const (y := ENNReal.ofReal (a : ℝ))) hl).inter
    ((isOpen_lt hl (continuous_const (y := ENNReal.ofReal (2 * (a : ℝ))))).inter ((isOpen_lt hs he₀).inter
      ((isOpen_lt hs he₁).inter (isOpen_lt hcc hb))))

/-- The countable family is chosen using only the chart. All tests have
protected rational domains and anchors in the same component of the inner domain. -/
theorem detection_of : Detection := by
  intro O
  choose A hA hAd using fun g : Geometry O =>
    TopologicalSpace.exists_countable_dense g.Anchors
  let Q := {as : ℚ × ℚ // 0 < as.1 ∧ 1 < as.2}
  have (g : Geometry O) : Countable (A g) := (hA g).to_subtype
  let I := Σ g : Geometry O, (A g) × Q
  let v : I → S18.Witness O := fun i => i.1.witness i.2.1.val i.2.2.val.1 i.2.2.val.2
  refine ⟨range v, countable_range v, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.1.witness_safe i.2.1.val i.2.2.property.1 i.2.2.property.2,
      i.1.witness_component i.2.1.val _ _⟩
  · intro Ω W E ω d hd hc c _ he
    obtain ⟨w, hw, he⟩ := he
    obtain ⟨g, p, a, s, ha, hs, hp⟩ := rational_detection E ω hd hw he
    obtain ⟨p', hp', he'⟩ := (hAd g).exists_mem_open (event_open E ω hd hc g a s c) ⟨p, hp⟩
    let i : I := ⟨g, ⟨⟨p', hp'⟩, ⟨(a,s), ha, hs⟩⟩⟩
    exact ⟨v i, mem_range_self i, he'⟩

end CriticalFK.P1408
