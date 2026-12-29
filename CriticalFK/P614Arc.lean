import CriticalFK.P614Local
import CriticalFK.P296Arcs

/-! P614: compact subarcs of a simple chord, including their two endpoints. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint

namespace CriticalFK.P614

/-- A closed parameter interval, in the finite coordinate of the sphere. -/
def arc (c : Curve) (a b : ℝ) : Set ℂ := pt ⁻¹' (c.run '' Icc a b)

theorem isClosed_arc (c : Curve) (a b : ℝ) : IsClosed (arc c a b) :=
  (isCompact_Icc.image (Lib.N17_2Window.continuous_run c)).isClosed.preimage
    OnePoint.continuous_coe

theorem arc_subset_trace (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    arc c a b ⊆ c.finiteTrace := by
  rintro x ⟨t, ht, he⟩
  exact ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, he⟩

/-- Inside the parameter interval, the subarc and the full simple curve
have the same trace on a neighbourhood. The removed tails are compact. -/
theorem arc_local {c : Curve} (hc : c.Simple) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Ioo a b) {x : ℂ}
    (hx : c.run t = pt x) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ c.finiteTrace ∩ V = arc c a b ∩ V := by
  let K := Icc (0 : ℝ) 1 \ Ioo a b
  let V := (pt ⁻¹' (c.run '' K))ᶜ
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have hV : IsOpen V :=
    ((hK.image (Lib.N17_2Window.continuous_run c)).isClosed.preimage
      OnePoint.continuous_coe).isOpen_compl
  refine ⟨V, hV, ?_, ?_⟩
  · rintro ⟨u, hu, he⟩
    have htu : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    exact hu.2 (hc hu.1 htu (he.trans hx.symm) ▸ ht)
  · apply Subset.antisymm
    · rintro y ⟨⟨u, hu, he⟩, hy⟩
      have hui : u ∈ Ioo a b := by
        by_contra h
        exact hy ⟨u, ⟨hu, h⟩, he⟩
      exact ⟨⟨u, Ioo_subset_Icc_self hui, he⟩, hy⟩
    · exact inter_subset_inter_left _ (arc_subset_trace c ha hb)

/-- The only additional exceptions introduced by taking a closed subarc
are its two endpoints. Boundary contacts are excluded explicitly. -/
theorem regular_arc {c : Curve} (hc : c.Simple) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) {U : Set ℂ} (hU : IsOpen U)
    (hm : P302.Mild U c.finiteTrace)
    (hin : ∀ t ∈ Ioo a b, ∀ x : ℂ, c.run t = pt x → x ∈ U) :
    Regular (arc c a b) := by
  let e : Set ℂ := pt ⁻¹' {c.run a, c.run b}
  have he : e.Finite := ((Set.finite_singleton _).insert _).preimage
    OnePoint.coe_injective.injOn
  refine ⟨isClosed_arc c a b, e, he.countable, ?_⟩
  rintro x ⟨⟨t, ht, hx⟩, hxe⟩
  change pt x ∉ ({c.run a, c.run b} : Set Sph) at hxe
  have hta : t ≠ a := by
    intro hta
    exact hxe (show pt x ∈ {c.run a, c.run b} from Or.inl (hx.symm.trans (congrArg c.run hta)))
  have htb : t ≠ b := by
    intro htb
    exact hxe (show pt x ∈ {c.run a, c.run b} from
      Or.inr (mem_singleton_iff.2 (hx.symm.trans (congrArg c.run htb))))
  have hti : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
  obtain ⟨V, hV, hxV, heq⟩ := arc_local hc ha hb hti hx
  have ho : IsOpen (V ∩ U) := hV.inter hU
  exact ⟨V ∩ U, ho, ⟨hxV, hin t hti x hx⟩,
    mild_congr (hm.mono inter_subset_right ho) (P295.inter_congr heq inter_subset_left)⟩

/-- Two closed regular subarcs may be joined at any countable set of points. -/
theorem regular_two_arcs {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    {a b u v : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : 0 ≤ u) (hv : v ≤ 1)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hm : P302.Mild U c.finiteTrace) (hn : P302.Mild V d.finiteTrace)
    (hin : ∀ t ∈ Ioo a b, ∀ x : ℂ, c.run t = pt x → x ∈ U)
    (hjn : ∀ t ∈ Ioo u v, ∀ x : ℂ, d.run t = pt x → x ∈ V)
    (hcd : (arc c a b ∩ arc d u v).Countable) :
    Regular (arc c a b ∪ arc d u v) :=
  (regular_arc hc ha hb hU hm hin).union (regular_arc hd hu hv hV hn hjn) hcd

end CriticalFK.P614
