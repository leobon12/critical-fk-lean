import CriticalFK.P1800Side
import CriticalFK.P1629Compiler
import CriticalFK.P1648Source
import CriticalFK.P1645Places
import CriticalFK.P1647Settle
import CriticalFK.P964

/-! P1800: `P1629.Gap4`: the code fixes the history. The only fact which needs a typical sample is that the outer number of a designated ring
tends to infinity along the sequence (`large_of`); all the rest holds at every realization. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1800
open I01 P872 P873 P865 P1629 P1514
open P866 (Known)

variable {c : FiniteChartCode}

theorem opt_eq {o o' : Option Bool} {b b' : Bool} (h : o = some b) (h' : o' = some b') (k : o = some true ↔ o' = some true) : o = o' := by
  subst h h'
  cases b <;> cases b' <;> simp_all

theorem fresh_root (hN : NormalQ (reqs c)) {x P m} (hx : c.Realized x P m) {a} (h0 : a = [] ∨ a = [0]) : P866.freshAt x a = some true := by
  obtain ⟨d, hd, -⟩ := blue_live hN hx
  obtain ⟨pair, hp⟩ := cut_of hd
  rcases h0 with rfl | rfl <;> simp [P866.freshAt, mosaicCaller, hp, descendMosaicCaller, freshCaller]

/-- **Freshness.** -/
theorem fresh_of (H : Normal c) {x P m x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {a} (ha : Known c a) :
    P866.freshAt x a = P866.freshAt x' a := by
  rcases child_cases a with h | h | ⟨n, s, h⟩
  · rw [fresh_root H.form hx (.inl h), fresh_root H.form hx' (.inl h)]
  · rw [fresh_root H.form hx (.inr h), fresh_root H.form hx' (.inr h)]
  have oa := (known_cases ha).resolve_left fun h' => by have := congrArg List.length (h.symm.trans h'); rw [child_length] at this; cases this
  obtain ⟨_, _, i, t, hi, -⟩ := H.chains _ oa
  have some_ : ∀ {x P m}, c.Realized x P m → ∃ b, P866.freshAt x a = some b := fun {x P m} hx => by
    obtain ⟨d, hd, -⟩ := (adm_of hx.1).darts hi
    exact ⟨d.fresh, by rw [P866.freshAt, hd]; rfl⟩
  have key : P866.freshAt x a = some true ↔ P866.freshAt x' a = some true := by
    by_cases ht : t = .start
    · subst ht
      have e : ∀ {x P m}, c.Realized x P m → (P866.freshAt x a = some true ↔ ∀ o ∈ rowAt x P c.key.requests m (i, false, 1), o = none) := fun {x P m} hx => by
        rw [fresh_port hx hi, rowAt, ← row_empty (labels_mem (port_mem (jump_index hi) false (.inr rfl))), labels, List.map_eq_nil_iff]
      rw [e hx, e hx', rows_same hx hx' (port_mem (jump_index hi) false (.inr rfl))]
    · rw [fresh_marks hx hi ht, fresh_marks hx' hi ht]
  obtain ⟨b, hb⟩ := some_ hx
  obtain ⟨b', hb'⟩ := some_ hx'
  exact opt_eq hb hb' key

/-- All of `P866.Steady`, for a normal code whose first slices are wide. -/
theorem steady_of (H : Normal c) (hL : Large c) : P866.Steady c := by
  refine ⟨fun x P m x' P' m' hx hx' => ⟨fun i i' r r' h1 h2 h3 h4 h5 => ?_, fun i i' r r' h1 h2 h3 h4 h5 h6 h7 => ?_,
    fun i r h1 h2 => side_of H hL hx hx' h1 h2, fun i r a h1 h2 h3 => born_of H hx hx' h1 h2 h3, fun a h => fresh_of H hx hx' h⟩, gapless_of H.form⟩
  · rw [firstStep_eq, firstStep_eq, firstStep_eq, firstStep_eq]
    exact order_of H.form hx hx' h1 h2 h3 h4 h5
  · rw [firstStep_eq, firstStep_eq] at h7
    exact ring_of H.form hx hx' h1 h2 h3 h4 h5 h6 h7

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- The outer number of a designated ring tends to infinity. -/
theorem ring_grows {h : ℕ} (T : Typ p ω m h) {i r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (K : ℕ) :
    ∀ᶠ j in atTop, ∀ e side runs, (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i]? = some e →
      e.step = .face side runs → K ≤ runs.length := by
  obtain ⟨hj, hc⟩ := ring_jump hr
  obtain ⟨a, v, hv, hf⟩ := node_of T (named_of_occurs (occurs_of hi hc))
  obtain ⟨f, s, F⟩ := lab_ends T hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  filter_upwards [ring_large T.base hv hf h0 hI K, F.eq] with j k1 k2 e side runs he hs
  refine k1 e side runs ?_ hs
  rw [← k2]; exact he

/-- **Stability gives wide slices.** -/
theorem large_of (T : Typ p ω m c.key.requests) (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) : Large c := by
  intro j n κ u hj x P m' hx
  -- the end of the first slice is a positive time
  obtain ⟨j1, h1⟩ := hc.exists
  have hu : 0 < mosaicTime m u := by
    obtain ⟨_, _, runs, _, -, -, O⟩ := outer_of (adm_of h1.1) hj
    by_contra hn
    have h2 := O.pos
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hn))] at h2
    exact lt_irrefl _ h2
  obtain ⟨j2, h2, h3⟩ := (hc.and (ring_grows T hj rfl ⌈4 / mosaicTime m u⌉₊)).exists
  obtain ⟨e, s, runs, ρ, g1, g2, O⟩ := outer_of (adm_of h2.1) hj
  have h4 : (4 : ℝ) ≤ runs.length * mosaicTime m u := by
    rw [← div_le_iff₀ hu]
    exact (Nat.le_ceil _).trans (by exact_mod_cast h3 e s runs g1 g2)
  obtain ⟨y, hy, z, hz, hne⟩ := O.two (Nat.le_floor (by exact_mod_cast h4))
  rw [rows_same hx h2 (port_mem (jump_index hj) true (.inl rfl))]
  exact wide_nodup (labels_mem (port_mem (jump_index hj) true (.inl rfl))) O.nd hy hz hne

/-- Almost every sample and almost all marks are typical. -/
theorem typ_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h m → Typ p ω m h := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  filter_upwards [P964.base_ae X, X.conv, Measure.ae_ae_of_ae_prod (P1160.quiet_ae X.tree (X.conv.mono fun ω h => h.good))] with ω a1 a2 a3
  filter_upwards [a3] with m a4 h ha
  exact ⟨a1, a2.good, a4, ha.mono fun j hj => hj.2.1⟩

end limit

/-- **`P1629.Gap4`: the code fixes the history.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1629.Gap4 := by
  intro Ω _ p hp hm
  filter_upwards [typ_ae hT hF hp hm] with ω h1
  filter_upwards [h1] with m h2 c hc H
  exact steady_of H (large_of (h2 _ (hc.mono fun j hj => hj.1)) hc)

end CriticalFK.P1800
#print axioms CriticalFK.P1800.Gap4_of
