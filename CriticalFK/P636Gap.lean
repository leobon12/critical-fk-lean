import CriticalFK.P636Chart
import CriticalFK.S50Defs
import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N78_MwcHit

/-! P636, step 2b: a region between two curves (`S50.IsGap`). A boundary point which belongs to one of the two curves only has one preimage. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P636
open IGBlueprint.Lib

/-- The region with `l` on the bank `s` and `r` on the other bank. -/
structure Gap (s : Side) (l r : Curve) (U : Region) (f : SphereMap) : Prop where
  chart : ChordChart f U l.start l.finish
  start : r.start = l.start
  finish : r.finish = l.finish
  comp : IsComp (l.trace ∪ r.trace)ᶜ U
  bank : IGBlueprint.bank f s = l.openTrace
  bank' : IGBlueprint.bank f s.opp = r.openTrace

theorem gap_iff (s : Side) {l r : Curve} {U : Region} {f : SphereMap} : S50.IsGap (s.select l r) (s.select r l) U f ↔ Gap s l r U f := by
  cases s with
  | left => exact ⟨fun ⟨a, b, c, d, e, g⟩ => ⟨a, b, c, d, e, g⟩, fun ⟨a, b, c, d, e, g⟩ => ⟨a, b, c, d, e, g⟩⟩
  | right =>
    constructor
    · rintro ⟨a, b, c, d, e, g⟩
      change ChordChart f U r.start r.finish at a
      change l.start = r.start at b
      change l.finish = r.finish at c
      change IsComp (r.trace ∪ l.trace)ᶜ U at d
      exact ⟨by rw [b, c]; exact a, b.symm, c.symm, by rwa [union_comm] at d, g, e⟩
    · rintro ⟨a, b, c, d, e, g⟩
      refine ⟨?_, b.symm, c.symm, by rwa [union_comm] at d, g, e⟩
      change ChordChart f U r.start r.finish
      rw [b, c]; exact a

theorem start_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
theorem finish_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
theorem open_sub (c : Curve) : c.openTrace ⊆ c.trace := image_mono Ioo_subset_Icc_self
theorem ends_ne {c : Curve} (h : c.Simple) : c.start ≠ c.finish := fun e => zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)
theorem start_notMem {c : Curve} (h : c.Simple) : c.start ∉ c.openTrace := by rw [N9_3Fin.openTrace_simple h]; exact fun h => h.2 (Or.inl rfl)
theorem finish_notMem {c : Curve} (h : c.Simple) : c.finish ∉ c.openTrace := by rw [N9_3Fin.openTrace_simple h]; exact fun h => h.2 (Or.inr rfl)
theorem trace_closed (c : Curve) : IsClosed c.trace := (N19_2.isCompact_trace c).isClosed

variable {s : Side} {l r : Curve} {U : Region} {f : SphereMap}

/-- Two curves with the same ends stay connected when a point of one of them is taken away. -/
theorem conn_minus (hl : l.Simple) (hr : r.Simple) (h0 : r.start = l.start) (h1 : r.finish = l.finish) {z : Sph} (hz : z ∈ l.trace)
    (hn : z ∈ l.openTrace → z ∉ r.trace) : IsConnected ((l.trace ∪ r.trace) \ {z}) := by
  have hc := fun (c : Curve) => N17_2Window.continuous_run c
  obtain ⟨t, ht, rfl⟩ := hz
  have img : ∀ {c : Curve}, c.Simple → ∀ {u : ℝ}, u ∈ unitInterval → c.trace \ {c.run u} = c.run '' (Ico 0 u) ∪ c.run '' (Ioc u 1) := by
    intro c hs u hu
    ext p; constructor
    · rintro ⟨⟨v, hv, rfl⟩, hne⟩
      rcases lt_trichotomy v u with h | h | h
      exacts [Or.inl ⟨v, ⟨hv.1, h⟩, rfl⟩, absurd (by rw [h]; rfl) hne, Or.inr ⟨v, ⟨h, hv.2⟩, rfl⟩]
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨⟨v, ⟨hv.1, hv.2.le.trans hu.2⟩, rfl⟩, fun e => hv.2.ne (hs ⟨hv.1, hv.2.le.trans hu.2⟩ hu e)⟩
      · exact ⟨⟨v, ⟨hu.1.trans hv.1.le, hv.2⟩, rfl⟩, fun e => hv.1.ne' (hs ⟨hu.1.trans hv.1.le, hv.2⟩ hu e)⟩
  have tr : ∀ c : Curve, IsConnected c.trace := fun c => (isConnected_Icc zero_le_one).image _ (hc c).continuousOn
  rcases ht.1.eq_or_lt with h | h
  · subst h
    have e : (l.trace ∪ r.trace) \ {l.run 0} = l.run '' Ioc 0 1 ∪ r.run '' Ioc 0 1 := by
      have e2 : r.trace \ {l.run 0} = r.trace \ {r.run 0} := by rw [show r.run 0 = l.run 0 from h0]
      rw [union_sdiff_distrib, e2, img hl ⟨le_rfl, zero_le_one⟩, img hr ⟨le_rfl, zero_le_one⟩]; simp
    rw [e]
    exact ((isConnected_Ioc one_pos).image _ (hc l).continuousOn).union ⟨l.run 1, ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩, ⟨1, ⟨one_pos, le_rfl⟩, h1⟩⟩
      ((isConnected_Ioc one_pos).image _ (hc r).continuousOn)
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    have e : (l.trace ∪ r.trace) \ {l.run 1} = l.run '' Ico 0 1 ∪ r.run '' Ico 0 1 := by
      have e2 : r.trace \ {l.run 1} = r.trace \ {r.run 1} := by rw [show r.run 1 = l.run 1 from h1]
      rw [union_sdiff_distrib, e2, img hl ⟨zero_le_one, le_rfl⟩, img hr ⟨zero_le_one, le_rfl⟩]; simp
    rw [e]
    exact ((isConnected_Ico one_pos).image _ (hc l).continuousOn).union ⟨l.run 0, ⟨0, ⟨le_rfl, one_pos⟩, rfl⟩, ⟨0, ⟨le_rfl, one_pos⟩, h0⟩⟩
      ((isConnected_Ico one_pos).image _ (hc r).continuousOn)
  · have hr' : r.trace \ {l.run t} = r.trace := sdiff_singleton_eq_self (hn ⟨t, ⟨h, h'⟩, rfl⟩)
    rw [union_sdiff_distrib, hr', img hl ht, union_right_comm, union_assoc]
    refine ((isConnected_Ico h).image _ (hc l).continuousOn).union ⟨l.run 0, ⟨0, ⟨le_rfl, h⟩, rfl⟩, Or.inl (by rw [show l.run 0 = r.start from h0.symm]; exact start_mem r)⟩ ?_
    exact (tr r).union ⟨l.run 1, by rw [show l.run 1 = r.finish from h1.symm]; exact finish_mem r, ⟨1, ⟨h', le_rfl⟩, rfl⟩⟩ ((isConnected_Ioc h').image _ (hc l).continuousOn)

/-- A point of the boundary set which does not separate it has one preimage. -/
theorem once {F : Region} (hF : IsClosed F) (hU : IsComp Fᶜ U) (hf : Extended f half U) {z : Sph} (hz : z ∈ F) (he : IsConnected (F \ {z}))
    {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) (h1 : f p = z) (h2 : f q = z) : p = q := by
  have hle := SectorSeparation.accesses_le hF hU (N46_2Fin.disc_ext hf) z (by rw [N20_2.componentsOf_eq_singleton he]; exact finite_singleton _)
  rw [N20_2.componentsOf_eq_singleton he, encard_singleton] at hle
  have hsub := Set.encard_le_one_iff_subsingleton.1 hle
  have key : ∀ {p : Sph}, p ∈ closure half → f p = z → HydroBdry.T p ∈ accesses (f ∘ HydroBdry.T.symm) z := fun {p} hp h => by
    refine ⟨?_, by rw [Function.comp_apply, HydroBdry.T.symm_apply_apply]; exact h⟩
    have h3 : HydroBdry.T p ∈ closure disc := by
      rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]; exact mem_image_of_mem _ hp
    obtain ⟨w, hw, h4⟩ := SphereRiemann.closure_disc_subset h3
    refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h5 => ?_)), h4⟩
    have h6 : HydroBdry.T p ∈ HydroBdry.T '' half := by rw [HydroBdry.T_image_half, ← h4]; exact ⟨w, mem_ball_zero_iff.2 h5, rfl⟩
    obtain ⟨p', hp', h7⟩ := h6
    rw [HydroBdry.T.injective h7] at hp'
    have := hf.1.2.2.1.mapsTo hp'
    rw [h] at this
    obtain ⟨x, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _ this hz
  exact HydroBdry.T.injective (hsub (key hp h1) (key hq h2))

namespace Gap
variable (G : Gap s l r U f)
include G

theorem ext : Extended f half U := G.chart.1
theorem cont : ContinuousOn f (closure half) := G.ext.2
theorem maps {p : Sph} (h : p ∈ half) : f p ∈ U := G.ext.1.2.2.1.mapsTo h
theorem isOpen : IsOpen U := G.ext.1.2.1.1
theorem conn : IsConnected U := G.ext.1.2.1.2
theorem off : U ⊆ (l.trace ∪ r.trace)ᶜ := by obtain ⟨x, -, rfl⟩ := G.comp; exact connectedComponentIn_subset _ _
omit G in
theorem closed : IsClosed (l.trace ∪ r.trace) := (trace_closed l).union (trace_closed r)

/-- Where the points of the closed half-plane go. -/
theorem cases {p : Sph} (hp : p ∈ closure half) : (p ∈ half ∧ f p ∈ U) ∨ (p ∈ s.physicalRay ∧ f p ∈ l.openTrace) ∨
    (p ∈ s.opp.physicalRay ∧ f p ∈ r.openTrace) ∨ (p = pt 0 ∧ f p = l.start) ∨ (p = pole ∧ f p = l.finish) := by
  rcases half_split s hp with h | h | h | h | h
  · exact Or.inl ⟨h, G.maps h⟩
  · exact Or.inr (Or.inl ⟨h, G.bank ▸ mem_image_of_mem f h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, G.bank' ▸ mem_image_of_mem f h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h ▸ G.chart.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h ▸ G.chart.2.2⟩)))

theorem bdry {p : Sph} (hp : p ∈ closure half) (h : p ∉ half) : f p ∈ l.trace ∪ r.trace := by
  rcases G.cases hp with h' | h' | h' | h' | h'
  exacts [absurd h'.1 h, Or.inl (open_sub _ h'.2), Or.inr (open_sub _ h'.2), Or.inl (h'.2 ▸ start_mem l), Or.inl (h'.2 ▸ finish_mem l)]

theorem half_iff {p : Sph} (hp : p ∈ closure half) : f p ∈ U ↔ p ∈ half :=
  ⟨fun h => by_contra fun h' => G.off h (G.bdry hp h'), fun h => G.maps h⟩

theorem maps_cl {p : Sph} (hp : p ∈ closure half) : f p ∈ closure U :=
  closure_mono (image_subset_iff.2 fun _ h => G.maps h) (G.cont.image_closure (mem_image_of_mem f hp))
end Gap
end CriticalFK.P636
