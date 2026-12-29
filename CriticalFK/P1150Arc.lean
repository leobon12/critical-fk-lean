import CriticalFK.P801Witness
import CriticalFK.P801LocalDefs
import CriticalFK.P223Standard

/-! For a bounded Jordan window E the existence of a proper boundary arc of E
inside Q is a Borel condition: the boundary of E meets Q and is not contained
in Q. No analytic set and no measurable choice of a chart is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801

theorem mem_onSphere {W : Window} {z : ℂ} : pt z ∈ onSphere W ↔ z ∈ points W :=
  ⟨fun ⟨_, hw, he⟩ => OnePoint.coe_injective he ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem cis_period (t : ℝ) : cis (t + 2 * Real.pi) = cis t := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_closed (t : ℝ) : pt (cis t) ∈ closure disc := by
  rw [Lib.N77_4Narrow.pt_closedBall_eq]
  exact ⟨cis t, mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I _).le, rfl⟩

theorem cis_not_disc (t : ℝ) : pt (cis t) ∉ disc := by
  rintro ⟨w, hw, he⟩
  have h : w = cis t := OnePoint.coe_injective he
  have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  rw [h, cis, Complex.norm_exp_ofReal_mul_I] at h1
  exact lt_irrefl _ h1

theorem chart_frontier {f : SphereMap} {V : Region} (hf : Extended f disc V)
    (hi : InjOn f (closure disc)) (t : ℝ) : f (pt (cis t)) ∈ frontier V := by
  have hc : f (pt (cis t)) ∈ closure V :=
    ((hf.2 _ (cis_closed t)).mono subset_closure).mem_closure (cis_closed t) hf.1.2.2.1.mapsTo
  refine ⟨hc, fun h => ?_⟩
  obtain ⟨x, hx, he⟩ := hf.1.2.2.1.surjOn (interior_subset h)
  exact cis_not_disc t (hi (subset_closure hx) (cis_closed t) he ▸ hx)

theorem frontier_chart {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {y : ST3.Sphere} (hy : y ∈ frontier V) : ∃ t : ℝ, f (pt (cis t)) = y := by
  have hK : IsCompact (f '' closure disc) :=
    isClosed_closure.isCompact.image_of_continuousOn hf.2
  have hV : IsOpen V := hf.1.2.1.1
  have hs : closure V ⊆ f '' closure disc :=
    closure_minimal (hf.1.2.2.1.image_eq ▸ image_mono subset_closure) hK.isClosed
  obtain ⟨x, hx, he⟩ := hs hy.1
  have hx' := hx
  rw [Lib.N77_4Narrow.pt_closedBall_eq] at hx'
  obtain ⟨w, hw, rfl⟩ := hx'
  have hn : ‖w‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h => ?_)
    have : f (pt w) ∈ V := hf.1.2.2.1.mapsTo ⟨w, mem_ball_zero_iff.2 h, rfl⟩
    rw [he] at this
    exact hy.2 (hV.interior_eq.symm ▸ this)
  refine ⟨w.arg, ?_⟩
  have : cis w.arg = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rwa [hn, Complex.ofReal_one, one_mul] at h
  rw [this, he]

/-- A maximal parameter interval of an open set of angles which is periodic
and not everything. -/
theorem exists_interval {A : Set ℝ} (hA : IsOpen A) {t s : ℝ} (ht : t ∈ A) (hs : s ∉ A)
    (hp : ∀ x, x + 2 * Real.pi ∈ A ↔ x ∈ A) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ A ∧ a ∉ A ∧ b ∉ A ∧ b - a ≤ 2 * Real.pi := by
  have hpi := Real.two_pi_pos
  have hz : ∀ n : ℤ, s + n * (2 * Real.pi) ∉ A := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using hs
    | succ n ih =>
      intro h
      refine ih ((hp _).1 ?_)
      convert h using 1
      push_cast; ring
    | pred n ih =>
      intro h
      refine ih ?_
      have := (hp _).2 h
      convert this using 1
      push_cast; ring
  let L : Set ℝ := Aᶜ ∩ Iic t
  let R : Set ℝ := Aᶜ ∩ Ici t
  have hLc : IsClosed L := hA.isClosed_compl.inter isClosed_Iic
  have hRc : IsClosed R := hA.isClosed_compl.inter isClosed_Ici
  have hLb : BddAbove L := ⟨t, fun x hx => hx.2⟩
  have hRb : BddBelow R := ⟨t, fun x hx => hx.2⟩
  let n : ℤ := ⌊(t - s) / (2 * Real.pi)⌋
  have hn1 : s + n * (2 * Real.pi) ≤ t := by
    have := (le_div_iff₀ hpi).1 (Int.floor_le ((t - s) / (2 * Real.pi)))
    linarith
  have hn2 : t ≤ s + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one ((t - s) / (2 * Real.pi)))
    push_cast
    linarith
  have hL1 : s + n * (2 * Real.pi) ∈ L := ⟨hz n, hn1⟩
  have hR1 : s + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) ∈ R := ⟨hz (n + 1), hn2⟩
  have ha := hLc.csSup_mem ⟨_, hL1⟩ hLb
  have hb := hRc.csInf_mem ⟨_, hR1⟩ hRb
  have hat : sSup L < t := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ ht)
  have htb : t < sInf R := lt_of_le_of_ne hb.2 fun h => hb.1 (h ▸ ht)
  refine ⟨sSup L, sInf R, hat.trans htb, fun x hx => ?_, ha.1, hb.1, ?_⟩
  · by_contra hn
    rcases le_total x t with h | h
    · exact not_lt.2 (le_csSup hLb ⟨hn, h⟩) hx.1
    · exact not_lt.2 (csInf_le hRb ⟨hn, h⟩) hx.2
  · have h1 := le_csSup hLb hL1
    have h2 := csInf_le hRb hR1
    push_cast at h2
    linarith

theorem arc_iff {Q E : Set ST3.Sphere} (hQ : IsOpen Q) (hE : JordanDisk E) :
    ProperBoundaryComponent Q E ↔ (frontier E ∩ Q).Nonempty ∧ (frontier E \ Q).Nonempty := by
  constructor
  · rintro ⟨f, hf, hi, I, _, _, ⟨t, ht⟩, _, hm, hl, _⟩
    refine ⟨⟨_, chart_frontier hf hi t, hm t ht⟩, ⟨_, chart_frontier hf hi (sInf I), fun h => ?_⟩⟩
    exact hl.2 (hQ.interior_eq.symm ▸ h)
  · rintro ⟨⟨y, hy, hyQ⟩, ⟨x, hx, hxQ⟩⟩
    obtain ⟨f, hf, hi⟩ := hE
    obtain ⟨t, rfl⟩ := frontier_chart hf hy
    obtain ⟨s, rfl⟩ := frontier_chart hf hx
    have hc : Continuous fun t : ℝ => f (pt (cis t)) :=
      hf.2.comp_continuous (OnePoint.continuous_coe.comp continuous_cis) cis_closed
    obtain ⟨a, b, hab, hs, ha, hb, hl⟩ := exists_interval (A := {t : ℝ | f (pt (cis t)) ∈ Q})
      (hQ.preimage hc) hyQ hxQ (fun x => by simp only [mem_ofPred_eq, cis_period])
    have hcl : ∀ x ∈ Icc a b, f (pt (cis x)) ∈ closure Q := by
      intro x hx
      rw [← closure_Ioo hab.ne] at hx
      exact map_mem_closure (f := fun t : ℝ => f (pt (cis t))) hc hx hs
    refine ⟨f, hf, hi, Ioo a b, isOpen_Ioo, isConnected_Ioo hab, nonempty_Ioo.2 hab,
      Metric.isBounded_Ioo a b, hs, ?_, ?_, ?_⟩
    · rw [csInf_Ioo hab]
      exact ⟨hcl a (left_mem_Icc.2 hab.le), fun h => ha (interior_subset (s := Q) h)⟩
    · rw [csSup_Ioo hab]
      exact ⟨hcl b (right_mem_Icc.2 hab.le), fun h => hb (interior_subset (s := Q) h)⟩
    · rwa [csInf_Ioo hab, csSup_Ioo hab]

/-- The plane form of the arc condition. -/
def ArcCode (p : Window × Window) : Prop :=
  (frontier (points p.2) ∩ points p.1).Nonempty ∧ (frontier (points p.2) \ points p.1).Nonempty

theorem arcCode_iff {Q E : Window} (hb : Bornology.IsBounded (points E))
    (hE : JordanDisk (onSphere E)) :
    ProperBoundaryComponent (onSphere Q) (onSphere E) ↔ ArcCode (Q, E) := by
  rw [arc_iff (P38.sphereWindow_isOpen _) hE, P38.frontier_onSphere_of_bounded hb]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩; exact ⟨z, hz, mem_onSphere.1 h⟩
  · rintro ⟨z, hz, h⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, mem_onSphere.2 h⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩; exact ⟨z, hz, fun h' => h (mem_onSphere.2 h')⟩
  · rintro ⟨z, hz, h⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, fun h' => h (mem_onSphere.1 h')⟩

end CriticalFK.P1150
