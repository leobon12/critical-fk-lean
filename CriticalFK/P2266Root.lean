import CriticalFK.P2266Strip
import CriticalFK.P2181Full

/-! P2266, part 7. Slices of the central ring against the rim of a fresh caller A with a designated remaining cell (`blue_facts`, `red_facts`). The blue side lies on the rim of the first root, the red side on that of the second root;
if A is this root, the slice runs with or against the rim; else the two rims have no common label (`rims_apart`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P1681 (ringNum ringLen ringLen_central ringNum_central ring_limits)
open P873 (IsCentral child)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n A : S12.Address} {h i j0 : ℕ} {a b : MosaicTime} {F G : ℕ → List (ℕ × ℕ)}

/-- A designated remaining cell of the caller A which starts with the caller; A is fresh. -/
structure Goal (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (A : S12.Address) (j0 : ℕ) (G : ℕ → List (ℕ × ℕ)) : Prop where
  gen : Gen p ω h m
  marks : P1681.Site p ω h m
  get : (mosaicRequests h)[j0]? = some (.terminal A .start)
  fresh : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) A = some c → c.fresh = true
  list : ∀ᶠ j in atTop, G j = (rimB (p.finite j ω) A).zipIdx

variable (W : Goal p ω h m A j0 G)
include W

theorem Goal.scale : Tendsto p.scale atTop atTop := W.gen.site.ready.base.scale

omit W in
theorem term_cen : ¬ IsCentral (MosaicRequest.terminal A .start) := by rintro ⟨_, _, h⟩; cases h

theorem Goal.occurs : Occurs (mosaicRequests h) A := occurs_of W.get term_cen

theorem Goal.named : Named (mosaicRequests h) A := named_of_occurs W.occurs

/-- No common label. -/
theorem Goal.off (hF : P2181.Full p.scale F) (H : ∀ᶠ j in atTop, ∀ v ∈ Lb (F j), v ∉ rimB (p.finite j ω) A) : Facts p.scale F G (Turn p.scale F G) := by
  refine off_facts W.scale hF ?_ fun _ h => h
  filter_upwards [H, W.list] with j h1 h2 d c ⟨v, h3, h4⟩
  rw [h2] at h4
  exact h1 v (List.mem_map.2 ⟨_, h3, rfl⟩) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h4))

/-- Labels on the rim of another fresh caller. -/
theorem Goal.apart (hF : P2181.Full p.scale F) (hn : Named (mosaicRequests h) n) (hne : n ≠ A) (hf : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = true)
    (H : ∀ᶠ j in atTop, ∀ v ∈ Lb (F j), v ∈ rimB (p.finite j ω) n) : Facts p.scale F G (Turn p.scale F G) := by
  refine W.off hF ?_
  filter_upwards [H, hf, W.fresh, sit_ev (typ_of W.gen.env.set), W.gen.env.adm, trace_pos W.gen.env hn, trace_pos W.gen.env W.named] with j h1 h2 h3 S hA ⟨c, c1, c2⟩ ⟨d, d1, d2⟩ v hv
  have h4 := h1 v hv
  rw [rimB_eq c1] at h4
  rw [rimB_eq d1]
  exact rims_apart S (births_of S (adm_of hA).unique) hn W.named hne c1 d1 c2 d2 (h2 _ c1) (h3 _ d1) v h4

/-- The rim of A has a positive limit length. -/
theorem Goal.size : ∃ M : ℝ, Tendsto (fun j => ((rimB (p.finite j ω) A).length : ℝ) / p.scale j) atTop (𝓝 M) := by
  have ev := trace_pos W.gen.env W.named
  obtain ⟨M, -, hM⟩ := rim_limit W.gen.site.ready (n := A) (ev.mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩)
  refine ⟨M, hM.congr' ?_⟩
  filter_upwards [ev] with j ⟨c, h1, _⟩
  rw [rimB_eq h1, rimLen_eq h1, P656.boundary_length, Int.cast_natCast]

omit W in
theorem root_fresh {x : PalmSample} (hn : n = [] ∨ n = [0]) {c} (hc : mosaicCaller x n = some c) : c.fresh = true := by
  rcases hn with rfl | rfl
  all_goals
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj h
    rfl

/-- **The blue side.** -/
theorem blue_facts (hi : (mosaicRequests h)[i]? = some (.central a b)) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G) := by
  have E := W.gen
  have hc : P1681.Cuts (.central a b) := .inl ⟨a, b, rfl⟩
  have hF := (P2181.slice_full E.env W.marks.slice hi hc (k := 0) (by omega)).1
  by_cases hA : [] = A
  · subst hA
    obtain ⟨y, hy, -, hy2⟩ := ring_limits W.marks.ready W.marks.slice W.marks.legal hi hc
    obtain ⟨j₀, h0⟩ := (E.env.set.legal.at hi).exists
    obtain ⟨-, -, -, -, tb, tab⟩ := P2135.central_cuts h0
    have ta : 0 ≤ mosaicTime m a := (cuts_nonneg (.inr ⟨a, b, rfl⟩) h0).1
    refine fwd_facts (B := fun j => rimB (p.finite j ω) []) W.scale hF (hy2 false a ta (tab.le.trans tb)) (hy2 false b (ta.trans tab.le) tb) (mul_lt_mul_of_pos_left tab hy) ?_
    filter_upwards [central_ev E.env hi, E.env.set.legal.at hi, W.list] with j ⟨pair, c, c', hp, h1, h2, h3, _⟩ hv h4
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    have e : ∀ t, ringNum (p.finite j ω) (p.scale j) h m false i t = ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun t => by
      simp only [ringNum, ringLen_central hi, Bool.false_eq_true, ite_false]
    rw [e, e]
    refine ⟨by rw [rimB_eq h1]; exact P656.boundary_nodup _ (disk_inj h1 h3), k1.le, ?_, by rw [rimB_eq h1, h2]; exact k3, h4⟩
    rw [rimB_eq h1, P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
  · exact W.apart hF (.inl rfl) hA (.of_forall fun j c hc => root_fresh (.inl rfl) hc) (blue_rim E.env hi).2

/-- **The red side.** -/
theorem red_facts (hi : (mosaicRequests h)[i]? = some (.central a b)) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G) := by
  have E := W.gen
  have hc : P1681.Cuts (.central a b) := .inl ⟨a, b, rfl⟩
  have hF := (P2181.slice_full E.env W.marks.slice hi hc (k := 1) (by omega)).1
  by_cases hA : [0] = A
  · subst hA
    obtain ⟨y, hy, -, hy2⟩ := ring_limits W.marks.ready W.marks.slice W.marks.legal hi hc
    obtain ⟨j₀, h0⟩ := (E.env.set.legal.at hi).exists
    obtain ⟨-, -, -, -, tb, tab⟩ := P2135.central_cuts h0
    have ta : 0 ≤ mosaicTime m a := (cuts_nonneg (.inr ⟨a, b, rfl⟩) h0).1
    obtain ⟨M, hM⟩ := W.size
    refine back_facts (B := fun j => rimB (p.finite j ω) [0]) W.scale hF hM (hy2 true a ta (tab.le.trans tb)) (hy2 true b (ta.trans tab.le) tb) (mul_lt_mul_of_pos_left tab hy) (fun h1 => ?_) ?_
    · refine .of_forall fun j => ?_
      rw [ringNum_central hi, (mul_eq_zero.1 h1).resolve_left hy.ne', mul_zero, Nat.floor_zero]
      simp [innerBefore]
    filter_upwards [central_ev E.env hi, E.env.set.legal.at hi, palm_blue E.env.set.ready, W.list] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb h7
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    have e : (rimB (p.finite j ω) [0]).length = palmRed (p.finite j ω) := by rw [rimB_eq h4, P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
    rw [ringNum_central hi, ringNum_central hi, e]
    exact ⟨by rw [rimB_eq h4]; exact P656.boundary_nodup _ (disk_inj h4 h6), rfl, inner_mono _ k1.le, (inner_mono _ k2).trans hb.2.2.le, by rw [rimB_eq h4, h5]; exact k3, h7⟩
  · exact W.apart hF (.inr (.inl rfl)) hA (.of_forall fun j c hc => root_fresh (.inr rfl) hc) (red_rim E.env hi).2

end CriticalFK.P2266
