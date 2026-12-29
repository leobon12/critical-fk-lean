import CriticalFK.P1456Squeeze
import CriticalFK.P1311Coords
import CriticalFK.P538Plan

/-! P1456: the retained areas of every eventually admissible mosaic converge (`P538.Gap1`). Stops and sweeps are read from
the area which is left at their cuts; fresh sources and bridges have no flags; rings have only as many flags as places. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1456
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem unit_small {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) : Tendsto (fun j => pairAreaUnit (P j) * P j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 := (h1.comp hP).const_mul (Real.pi ^ 2 / 8)⁻¹
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with j hj
  simp only [Function.comp, pairAreaUnit]
  field_simp

/-- At most `B * P` flags have no area in the limit. -/
theorem ring_small {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {N : ℕ → ℕ} {B : ℝ} (h : ∀ᶠ j in atTop, (N j : ℝ) ≤ B * P j) :
    Tendsto (fun j => ar (P j) (N j)) atTop (𝓝 0) := by
  have h1 := (unit_small hP).const_mul (B / 2)
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun j => ar_nonneg _ _) ?_ h1
  filter_upwards [h] with j hj
  have := mul_le_mul_of_nonneg_left hj (unit_nonneg (P j))
  unfold ar
  linarith

/-- A ring piece of a caller. -/
theorem face_small (g : Good p ω) {m : MosaicMarks} {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {r b ε}
    (hr : (mosaicRequests h)[i]? = some r) (ha : asks r = some (b, ε, true)) :
    ∃ B : ℝ, ∀ᶠ j in atTop,
      (fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell : ℝ) ≤ B * p.scale j := by
  obtain ⟨R, h1, ⟨y, hy⟩, h3⟩ := ring_limit g hl hr ha
  refine ⟨2 * (2 * (y + 1) + 1), ?_⟩
  filter_upwards [h1, hy.eventually_lt_const (show y < y + 1 by linarith), h3 1 one_pos, g.scale.eventually_gt_atTop 0, hl.at hr]
    with j ⟨k, e, s, q1, q2⟩ q3 q4 hP hval
  rw [div_lt_iff₀ hP] at q3
  have q5 := q4 0 (R j).length (Nat.zero_le _) le_rfl
  simp only [List.drop_zero, Nat.sub_zero, List.take_length, Nat.cast_zero, sub_zero] at q5
  have q6 := (abs_lt.1 q5).2
  have key : ∃ lo hi z, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell =
      (facePanel (p.finite j ω).2.1 z e).slice lo hi := by
    obtain ⟨-, hb, -, -⟩ := hval
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hb
    cases r <;> simp only [asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, Bool.false_eq_true] at ha
    · obtain ⟨rfl, rfl, -⟩ := ha
      simp only [readMosaicPiece, MosaicRequest.address, q1] at hz
      refine ⟨0, (facePanel (p.finite j ω).2.1 z e).outer, z, ?_⟩
      simp only [readMosaicPiece, MosaicRequest.address, q1, MosaicPiece.cell, MosaicPiece.panel, List.head?_cons, hz]
    · rename_i b₁ ε₁ t u
      refine ⟨(readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.chunk b₁ ε₁ t u)).outerStart,
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.chunk b₁ ε₁ t u)).outerStop, z, ?_⟩
      obtain ⟨rfl, rfl, -⟩ := ha
      simp only [readMosaicPiece, MosaicRequest.address, q1] at hz
      simp only [readMosaicPiece, MosaicRequest.address, q1, MosaicPiece.cell, MosaicPiece.panel, List.head?_cons, hz]
  obtain ⟨lo, hi, z, hK⟩ := key
  rw [hK]
  have k1 := slice_flags (x := p.finite j ω) (facePanel (p.finite j ω).2.1 z e) lo hi
  have k2 := (List.length_filter_le (fun i => decide (lo ≤ (facePanel (p.finite j ω).2.1 z e).baseIndex i ∧
    (facePanel (p.finite j ω).2.1 z e).baseIndex i < hi)) (List.finRange (facePanel (p.finite j ω).2.1 z e).length))
  rw [List.length_finRange] at k2
  have k3 := face_length (x := p.finite j ω) (z := z) q2
  have k4 : (fc (x := p.finite j ω) ((facePanel (p.finite j ω).2.1 z e).slice lo hi) : ℝ) ≤
      2 * ((R j).length + (R j).sum) := by exact_mod_cast k1.trans (Nat.mul_le_mul_left 2 (k2.trans k3))
  nlinarith

/-- **Every requested piece has a limit area.** -/
theorem piece_limit (g : Good p ω) (hC : Conserves (p.limit ω).tree) {m : MosaicMarks} (hm : Avoids p ω m) {h : ℕ}
    (hl : Legal p ω m h) {i : ℕ} {r} (hr : (mosaicRequests h)[i]? = some r) :
    ∃ w, Tendsto (fun j => ar (p.scale j)
      (fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell)) atTop (𝓝 w) := by
  have hv := hl.at hr
  have zero : (∀ᶠ j in atTop, fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell = 0) →
      ∃ w, Tendsto (fun j => ar (p.scale j)
        (fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell)) atTop (𝓝 w) := fun h =>
    ⟨0, ring_small (B := 0) g.scale (h.mono fun j hj => by rw [hj]; simp)⟩
  -- the area which is left at a legal time
  have left : ∀ n t, (∀ᶠ j in atTop, (mosaicState (p.finite j ω) n 0).isSome) →
      (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) →
      ∃ w, Tendsto (fun j => ar (p.scale j) (nf (P872.St (p.finite j ω) n
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)))) atTop (𝓝 w) := fun n t h1 h2 => by
    obtain ⟨a, v, hv, hf⟩ := follow g n (h1.mono fun j => state_caller)
    exact left_limit g hC hv hf (time_decided g hm hv hf hl.positive h2)
  have call : ∀ {n : S12.Address} {l : ℕ → ℕ}, (∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (l j)).isSome) →
      ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n 0).isSome := fun h1 => h1.mono fun j hj => by
    obtain ⟨c, hc⟩ := state_caller hj
    rw [P874.requestState_zero hc]; rfl
  cases r with
  | fresh a => exact zero (.of_forall fun j => empty_flags)
  | sweep n t u =>
    have s1 : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u)).isSome := hv.mono fun j hj => hj.2.2.1
    obtain ⟨w1, h1⟩ := left n t (call s1) (hv.mono fun j hj => hj.2.2.2.1)
    obtain ⟨w2, h2⟩ := left n u (call s1) (hv.mono fun j hj => hj.2.2.2.2.1)
    refine ⟨w1 - w2, (h1.sub h2).congr' ?_⟩
    filter_upwards [hv, s1] with j hj hs
    obtain ⟨c, hc⟩ := state_caller hs
    have hlt : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t <
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u := hj.2.2.2.2.2.1
    rw [← sweep_flags hc (i := i) hlt.le hs, ar_add]
    ring
  | bridge n ε =>
    refine zero (hv.mono fun j hj => ?_)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.1
    have : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.bridge n ε)).cell = activeEdgeTrace z := by
      have e : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.bridge n ε)).request = .bridge n ε :=
        P562.readMosaicPiece_request ..
      unfold MosaicPiece.cell
      rw [e, hz]; rfl
    rw [this, edge_flags]
  | face n ε =>
    obtain ⟨B, hB⟩ := face_small g hl hr rfl
    exact ⟨0, ring_small g.scale hB⟩
  | chunk n ε t u =>
    obtain ⟨B, hB⟩ := face_small g hl hr rfl
    exact ⟨0, ring_small g.scale hB⟩
  | central t u =>
    refine ⟨0, ring_small (B := 2 * (2 * ((p.limit ω).perimeter [] + 1) + 1)) g.scale ?_⟩
    filter_upwards [hv, (g.slice 1 one_pos).1, g.scale.eventually_gt_atTop 0,
      g.blue.eventually_lt_const (show (p.limit ω).perimeter [] < (p.limit ω).perimeter [] + 1 by linarith)] with j hj q1 hP q2
    rw [div_lt_iff₀ hP] at q2
    obtain ⟨-, -, -, -, -, -, -, -, -, h2, h3⟩ := hj
    set q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.central t u) with hq
    have k0 : q.cell = (centralPanel (p.finite j ω)).slice q.outerStart q.outerStop := rfl
    have k1 := slice_flags (x := p.finite j ω) (centralPanel (p.finite j ω)) q.outerStart q.outerStop
    have k2 := (abs_lt.1 (q1 _ _ h2.le h3)).2
    have k3 : (q.outerStop : ℝ) ≤ palmBlue (p.finite j ω) := by exact_mod_cast h3
    have k4 : (0 : ℝ) ≤ q.outerStart := Nat.cast_nonneg _
    have k5 := (Nat.cast_le (α := ℝ)).2 k1
    rw [← k0, Nat.cast_mul, Nat.cast_ofNat] at k5
    linarith
  | terminal n t =>
    have s1 : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).isSome := hv.mono fun j hj => hj.2.2.1
    obtain ⟨w, h1⟩ := left n t (call s1) (hv.mono fun j hj => hj.2.2.2.1)
    refine ⟨w, h1.congr' ?_⟩
    filter_upwards [s1] with j hs
    obtain ⟨c, hc⟩ := state_caller hs
    rw [terminal_flags hc hs]

/-- **Areas of mosaics converge**, from the limit tree and the limit fan. -/
theorem areas (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : P538.MosaicAreaLimits := by
  intro Ω _ p hp h
  filter_upwards [good_ae h1 h3 hp] with ω ⟨g, hC⟩
  filter_upwards [avoids_ae p ω] with m hm hadm i hi
  have hl : Legal p ω m h := hadm.mono fun j hj => hj.2.1
  obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨w, hw⟩ := piece_limit g hC hm hl hr
  have e : ∀ j, retainedArea p j ω h m i = ENNReal.ofReal (ar (p.scale j)
      (fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell)) := fun j => by
    rcases piece_at h i with h0 | ⟨r', hr', h0⟩
    · have := h0 (p.finite j ω) (p.scale j) m
      simp [finiteMosaicPieces, List.getElem?_zipIdx, hr] at this
    · cases hr.symm.trans hr'
      simp only [retainedArea, mosaicPieceAt, h0, Option.map_some, Option.getD_some]
      rfl
  have h4 := (ENNReal.continuous_ofReal.tendsto w).comp hw
  have h5 : Tendsto (fun j => retainedArea p j ω h m i) atTop (𝓝 (ENNReal.ofReal w)) := by
    simp_rw [e]; exact h4
  rw [h5.liminf_eq]
  exact h5

/-- **The target.** The hypotheses are two named statements of S48 (existence of the disk tree, convergence of the fan). -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P538.Gap1 :=
  fun _ => areas h1 h3

end CriticalFK.P1456
#print axioms CriticalFK.P1456.Gap1_of
