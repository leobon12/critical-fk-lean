import CriticalFK.P1513Follow
import CriticalFK.P964Law
import CriticalFK.P542Restrict

/-! P1513: at a typical sample every piece which is valid infinitely often is valid from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1513
open I01 S08 P1153 P1374 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- What is used of one sample and one choice of the marks. -/
structure Ready (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  base : Base p ω
  conv : P964.Conv p ω
  source : ∀ A : S12.Address, (p.limit ω).sources (Encodable.encode A) ≠ 0
  quiet : Quiet (p.limit ω) m
  seeds : ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1

/-- **Freshness settles**: the source of the limit node is its source number or 0. -/
theorem fresh_persist (g : Ready p ω m) (a : S12.Address)
    (h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ c.fresh = true) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → c.fresh = true := by
  have h1 := (continuous_fst.tendsto _).comp (g.conv.fin a)
  have h2 := (continuous_snd.fst.tendsto _).comp (g.conv.fin a)
  have hc := g.conv.caller a
  have val : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)}, finiteCaller (p.finite j ω) a = some c → 0 < c.disk.filling.1 →
      (P964.finT (p.finite j ω) a).1 = (if c.fresh = true then sourceSeed (p.finite j ω).2.1.2 c.disk.key else 0) ∧
      (P964.finT (p.finite j ω) a).2.1 = sourceSeed (p.finite j ω).2.1.2 c.disk.key := by
    intro j c hc h0
    simp only [P964.finT, hc, Option.map_some, Option.getD_some, P964.valT, P964.tl, callerNode, h0, and_true, ite_true]
  have e : (P964.limT (p.limit ω) a).1 = (P964.limT (p.limit ω) a).2.1 := by
    by_contra hne
    have h3 : ∀ᶠ j in atTop, (P964.finT (p.finite j ω) a).1 - (P964.finT (p.finite j ω) a).2.1 ≠ 0 :=
      (h1.sub h2).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨j, ⟨c, hc, hf⟩, h4, c', hc', h0⟩ := (h.and_eventually (h3.and hc)).exists
    cases hc.symm.trans hc'
    obtain ⟨q1, q2⟩ := val hc h0
    rw [q1, q2, ite_eq_left hf, sub_self] at h4
    exact h4 rfl
  have h5 : (P964.limT (p.limit ω) a).1 ≠ 0 := by rw [e]; exact g.source a
  filter_upwards [h1.eventually_ne h5, hc] with j h6 ⟨c', hc', h0⟩ c hc
  cases hc.symm.trans hc'
  by_contra hf
  exact h6 ((val hc h0).1.trans (ite_eq_right hf))

/-! Jump requests. -/

/-- A jump which exists infinitely often exists from some size on, with a step count in proportion to the scale. -/
theorem jump_persist (g : Ready p ω m) {n : S12.Address} {ε : ℚ} (hε : 0 < ε) {f : Bool} {r : ℕ}
    (h : ∃ᶠ j in atTop, (mosaicJump (p.finite j ω) n (p.scale j) ε f r).isSome) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∃ i e, mosaicJump (p.finite j ω) n (p.scale j) ε f r = some (i, e) ∧
      (mosaicState (p.finite j ω) n i).isSome ∧ (f = true → ∃ side runs, e.step = .face side runs ∧ η * p.scale j ≤ runs.length) := by
  have hcall : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := h.mono fun j hj => by
    obtain ⟨⟨i, e⟩, hie⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.mp hie
    obtain ⟨e', h2, -⟩ := Option.bind_eq_some_iff.mp h2
    cases hc : mosaicCaller (p.finite j ω) n with
    | none => simp [mosaicTrace, hc] at h2
    | some c => exact ⟨c, rfl⟩
  have hcall' := persist g.base n hcall
  obtain ⟨a, v, hv, hf⟩ := follow g.base n hcall'
  obtain ⟨I, τ, -, h0, hI, hsel⟩ := jump_selected g.base hv hε (f := f) (r := r) ((h.and_eventually hf).mono fun j ⟨hj, h2⟩ => by
    obtain ⟨⟨i, e⟩, hie⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨i', h1, -⟩ := Option.bind_eq_some_iff.mp hie
    rw [jumps_same h2] at h1
    rw [h1]; rfl)
  have hG := abs_pos.2 h0
  set d := |G (path v) τ|
  refine ⟨d / 4, by positivity, ?_⟩
  filter_upwards [hsel, hf, hcall', hI.size g.base hv (show 0 < d / 4 by positivity), g.base.ring a (d / 4) (by positivity),
    g.base.scale.eventually_gt_atTop 0] with j q1 q2 ⟨c, hc⟩ q3 q4 hP
  have hm := List.mem_of_getElem? q1
  unfold jumpIndices at hm
  obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
  have hlt := List.mem_range.mp hm1
  have he : (requestTrace (p.finite j ω) a)[I j]? = some ((requestTrace (p.finite j ω) a)[I j]'hlt) := List.getElem?_eq_getElem _
  set e := (requestTrace (p.finite j ω) a)[I j]'hlt
  refine ⟨I j, e, ?_, state_isSome hc (by rw [trace_same q2]; exact hlt.le), fun hft => ?_⟩
  · unfold mosaicJump
    rw [jumps_same q2, q1, trace_same q2]
    simp only [Bind.bind, Option.bind_some, he]
  · subst hft
    rw [he] at hm2
    simp only [Option.map_some] at hm2
    cases hs : e.step with
    | bridge s k => rw [hs] at hm2; simp at hm2
    | face side runs =>
      refine ⟨side, runs, rfl, ?_⟩
      have h1 := (abs_le.1 (q3 e he)).1
      have h2 := abs_lt.1 (q4 e (List.mem_of_getElem? he) side runs hs)
      rw [hs] at h1
      have h3 : 3 * d / 4 ≤ (stepSize (.face side runs) : ℝ) / p.scale j := by linarith
      rw [le_div_iff₀ hP] at h3
      simp only [stepSize, Nat.cast_max] at h3
      have h4 : 0 < d * p.scale j := mul_pos hG hP
      rcases le_max_iff.1 h3 with h5 | h5 <;> linarith [h2.1]

/-- Slices with different ends are not empty in a long ring. -/
theorem slice_persist {N : ℕ → ℕ} (hN : Tendsto (fun j => (N j : ℝ)) atTop atTop) {s t : ℝ} (hs : 0 ≤ s)
    (h : ∃ᶠ j in atTop, ⌊(N j : ℝ) * s⌋₊ < ⌊(N j : ℝ) * t⌋₊) : ∀ᶠ j in atTop, ⌊(N j : ℝ) * s⌋₊ < ⌊(N j : ℝ) * t⌋₊ := by
  have hst : s < t := by
    by_contra hn
    obtain ⟨j, hj⟩ := h.exists
    exact absurd hj (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  filter_upwards [hN.eventually_ge_atTop (1 / (t - s))] with j hj
  have h1 : 1 ≤ (N j : ℝ) * (t - s) := (div_le_iff₀ (sub_pos.2 hst)).1 hj
  refine Nat.lt_of_succ_le (Nat.le_floor ?_)
  have h2 := Nat.floor_le (show 0 ≤ (N j : ℝ) * s by positivity)
  push_cast
  nlinarith

end CriticalFK.P1513
