import CriticalFK.P1457Law
import CriticalFK.P1311Chart
import CriticalFK.P1179Observations
import CriticalFK.P538Plan

/-! P1457: `P538.Gap2`, the perimeters of the pieces of a mosaic converge. The state after ANY piece
is the state of its caller at one legal time of the mosaic; `P1311.time_limit` gives the
limit of both side lengths there, and their sum is the perimeter up to 2. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1457
open S08 I01 P1153 P1311

/-- Both side lengths of a state are its perimeter, up to the two tips. -/
theorem state_perimeter {x : PalmSample} {n : S12.Address} {i : ℕ} {z}
    (h : mosaicState x n i = some z) :
    z.frame.lengths.left + z.frame.lengths.right ≤ z.disk.filling.1 ∧
      z.disk.filling.1 ≤ z.frame.lengths.left + z.frame.lengths.right + 2 := by
  have h0 := h
  unfold mosaicState at h0
  obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.mp h0
  clear h0
  split_ifs at h' with hi
  · obtain rfl := Option.some.inj h'
    have := P874.frame_lengths c.disk.boundary c.sourceIndex
      (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))
    rwa [P656.boundary_length] at this
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h'
    have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
    obtain ⟨w, -, hw, -⟩ := P872.step_data hc (ht ▸ he)
    obtain ⟨-, -, r, hr⟩ := hw.2.1
    have hlen := congrArg List.length hr
    rw [List.length_reverse, List.length_rotate, P656.boundary_length] at hlen
    simp only [SlotFrame.slots, List.length_cons, List.length_append, List.length_reverse,
      List.length_nil] at hlen
    simp only [SlotFrame.lengths]
    omega

/-- The time at which the state after a piece is read. -/
def stopTime (n : ℕ) : MosaicRequest → MosaicTime
  | .sweep _ _ u => u
  | .terminal _ t => t
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => .afterJump n
  | .fresh _ | .central _ _ => .start

/-- A piece which reads a jump. -/
theorem jump_after {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n : ℕ}
    {r b ε f} (hr : q[n]? = some r) (ha : asks r = some (b, ε, f))
    (hv : (readMosaicPiece x P q m n r).Valid P q m) :
    ValidTime x P q m b (.afterJump n) ∧ (readMosaicPiece x P q m n r).after =
      mosaicState x b (requestStep x P q m b (.afterJump n)) := by
  obtain ⟨⟨i, e⟩, he⟩ := Option.isSome_iff_exists.mp (jump_piece ha hv)
  obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  cases Option.some.inj h4
  have hd : designatedStep x P q m b n = some i := by
    cases r <;> simp only [asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
      obtain ⟨rfl, rfl, rfl⟩ := ha <;> simpa [designatedStep, hr] using h1
  have hc : ∃ c, mosaicCaller x b = some c := by
    by_contra h0
    have h5 : mosaicCaller x b = none := by
      by_contra h6; exact h0 (Option.ne_none_iff_exists'.mp h6)
    simp [mosaicTrace, h5] at h3
  obtain ⟨c, hc⟩ := hc
  obtain ⟨-, -, -, -, -, hs⟩ := P872.step_data hc h3
  refine ⟨⟨trivial, by simp, ?_⟩, ?_⟩
  · rintro k (h | h)
    · cases h
    · cases h; rw [hd]; rfl
  · have hstep : requestStep x P q m b (.afterJump n) = i + 1 := by simp [requestStep, hd]
    rw [hstep, hs]
    cases r <;> simp only [asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
      obtain ⟨rfl, rfl, rfl⟩ := ha <;>
      simp only [readMosaicPiece, MosaicRequest.address, he]

/-- **The state after any piece is the state of its caller at a legal time.** -/
theorem piece_after {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n : ℕ} {r}
    (hr : q[n]? = some r) (hv : (readMosaicPiece x P q m n r).Valid P q m) :
    ValidTime x P q m r.address (stopTime n r) ∧ (readMosaicPiece x P q m n r).after =
      mosaicState x r.address (requestStep x P q m r.address (stopTime n r)) := by
  have hstart : ∀ a, ValidTime x P q m a .start := fun a => ⟨trivial, by simp, by simp⟩
  cases r with
  | fresh a => exact ⟨hstart _, rfl⟩
  | central t u => exact ⟨hstart _, rfl⟩
  | sweep a t u => exact ⟨hv.2.2.2.2.1, rfl⟩
  | terminal a t => exact ⟨hv.2.2.2.1, rfl⟩
  | bridge a ε => exact jump_after hr rfl hv
  | face a ε => exact jump_after hr rfl hv
  | chunk a ε t u => exact jump_after hr rfl hv

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- **Perimeters at one sample and one choice of the marks.** -/
theorem perimeter_limit (g : Good p ω) (hm : MarkLimits p (ω, m)) (hl : Legal p ω m h) {n : ℕ}
    (hn : n < (mosaicRequests h).length) :
    ∃ w, Tendsto (fun j => retainedPerimeter p j ω h m n) atTop (𝓝 w) := by
  obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests h)[n]? = some r := ⟨_, List.getElem?_eq_getElem hn⟩
  have hA := (hl.at hr).mono fun j hj => And.intro hj.2.2.1 (piece_after hr hj)
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) r.address = some c :=
    hA.mono fun j ⟨h1, _, h3⟩ => state_caller (h3 ▸ h1)
  obtain ⟨a, v, hv, hf⟩ := follow g r.address hc
  have hT := fun s => time_limit g hm hv hf hl.positive (hA.mono fun _ h => h.2.1) s
  obtain ⟨w₀, h0⟩ := hT 0
  obtain ⟨w₁, h1⟩ := hT 1
  have hsum := h0.add h1
  have hup := hsum.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop g.scale)
  rw [add_zero] at hup
  have key : ∀ᶠ j in atTop, ∃ N : ℕ, retainedPerimeter p j ω h m n = (N : ℝ) / p.scale j ∧
      ∀ b : SideLengths, b = fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j)
        (mosaicRequests h) m r.address (stopTime n r)) → b.left + b.right ≤ N ∧
          N ≤ b.left + b.right + 2 := by
    filter_upwards [hA, hf] with j ⟨k1, _, k3⟩ hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp k1
    have hz' := k3.symm.trans hz
    refine ⟨z.disk.filling.1, ?_, ?_⟩
    · unfold retainedPerimeter mosaicPieceAt
      rw [P1179.pieces_get hr, Option.bind_some, hz]
      rfl
    · rintro b rfl
      rw [← state_sides hj hz']
      exact state_perimeter hz'
  refine ⟨w₀ + w₁, tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_⟩
  · filter_upwards [key, g.scale.eventually_gt_atTop 0] with j ⟨N, k1, k2⟩ hP
    rw [k1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have := (k2 _ rfl).1
    simp only [sd, ite_true, one_ne_zero, ite_false]
    exact_mod_cast this
  · filter_upwards [key, g.scale.eventually_gt_atTop 0] with j ⟨N, k1, k2⟩ hP
    rw [k1, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have := (k2 _ rfl).2
    simp only [sd, ite_true, one_ne_zero, ite_false]
    exact_mod_cast this

theorem perimeters (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    P538.MosaicPerimeterLimits := by
  intro Ω _ p hp h
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have : IsProbabilityMeasure p.law := hp.2.2.1.1
  have hg := good_ae h1 h3 hp
  filter_upwards [hg, Measure.ae_ae_of_ae_prod (mark_limits hp (hg.mono fun ω h => h.node))]
    with ω g hω
  filter_upwards [hω] with m hm hadm n hn
  obtain ⟨w, hw⟩ := perimeter_limit g hm (hadm.mono fun j hj => hj.2.1) hn
  rwa [hw.liminf_eq]

/-- **The target.** The hypothesis `S08.P5_11` inside of `Gap2` is not used. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P538.Gap2 := fun _ => perimeters h1 h3

end CriticalFK.P1457
#print axioms CriticalFK.P1457.Gap2_of
