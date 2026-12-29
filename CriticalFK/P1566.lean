import CriticalFK.P1190Plan
import CriticalFK.P1291Entry
import CriticalFK.P964Pool
import CriticalFK.P966Sizes
import CriticalFK.P1596
import CriticalFK.P562StageTape

/-! P1566: the finite invariants of the nuisance entries (`P1190.Gap3`). Disks of entries are located (from
`P1291.mosaic_good`), an entry is a birth or keeps an old non-empty rim, its mode carries its own signs, and the
target lists visit every slot for almost every tape. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1566
open I01 S03 S08 P564 P1190 P964

section one
variable {k : ℕ} {x : FiniteSample k}

/-- A birth, or a negative continuation of an old non-empty rim. -/
def Form (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) : Prop :=
  (d.fresh = true → d = freshCaller x d.disk d.positive) ∧
  (d.fresh = false → d.sourceIndex = 0 ∧ d.positive = false ∧ d.originalRim ≠ [])

theorem form_fresh (D : EmbeddedDisk (ST1.representative x.1.1)) (b : Bool) : Form x (freshCaller x D b) :=
  ⟨fun _ => rfl, fun h => absurd h (by simp [freshCaller])⟩

theorem form_detached {c : FanCaller (ST1.representative x.1.1)} (hc : Clear x c) (e) :
    Form x (detachedCaller x c e) := by
  rcases P957.detached_shape x c e with ⟨pos, h⟩ | ⟨hne, h⟩ <;> rw [h]
  · exact form_fresh _ pos
  · refine ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl, fun h0 => ?_⟩⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    have := ((hc.el t).1 (List.mem_filter.1 ht).1).1
    dsimp only at h0
    rw [h0] at this
    cases this

/-- Without a rim there is no target and no step. -/
theorem trace_nil {c : FanCaller (ST1.representative x.1.1)} (h : c.originalRim = []) : callerTrace x c = [] := by
  have ht : ∀ j, c.targetAt x j = none := by
    intro j
    cases hj : c.targetAt x j with
    | none => rfl
    | some t => have := rim_of_target hj; rw [h] at this; cases this
  have : c.target x = none := by
    unfold FanCaller.target
    rw [dite_eq_right]
    rintro ⟨j, t, hj, -⟩
    rw [ht j] at hj; cases hj
  unfold callerTrace
  rw [this]
end one

variable {x : PalmSample}

theorem form_mosaic (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c → Form x.2.1 c := by
  induction n using name_induction with
  | h0 => intro c h; obtain ⟨D, b, -, rfl⟩ := root_call (.inl rfl) h; exact form_fresh D b
  | h1 => intro c h; obtain ⟨D, b, -, rfl⟩ := root_call (.inr rfl) h; exact form_fresh D b
  | h2 n s ih =>
    intro c h
    obtain ⟨d, hd, e, -, rfl⟩ := child_call h
    exact form_detached (clear_mosaic n hd) e

/-- A caller with an empty rim has only its point disk. -/
theorem state_point {a : S12.Address} {c} (hc : mosaicCaller x a = some c) (h : c.originalRim = [])
    {l : ℕ} {z} (hz : mosaicState x a l = some z) : z.disk.filling.1 = 0 := by
  have hf : c.fresh = true := by
    by_contra hf
    exact ((form_mosaic a hc).2 (by simpa using hf)).2.2 h
  have hb : c.disk.boundary = [] := by
    have h1 := (form_mosaic a hc).1 hf
    rw [h1] at h
    exact List.rotate_eq_nil_iff.1 h
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc, trace_nil h] at hz
  unfold P874.stateAt at hz
  split_ifs at hz
  · cases hz
    change c.disk.filling.1 = 0
    rw [← P656.boundary_length c.disk, hb]; rfl
  · simp at hz

theorem geometry_of {d : FanCaller (ST1.representative x.2.1.1.1)} (hl : P659.Located d.disk)
    (hi : Function.Injective d.disk.dart) (hf : Form x.2.1 d) : EntryGeometry x.2.1 d :=
  ⟨hl, hi, hf.1, fun h => ⟨(hf.2 h).1, (hf.2 h).2.1, fun _ => (hf.2 h).2.2⟩⟩

variable {P : ℝ} {h : ℕ} {m : MosaicMarks}

theorem sweep_geometry (hx : x.2.2.2 = false) {p : MosaicPiece x} {j : ℕ} {a t u}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {k : ℕ} {d}
    (hd : sweepEntry x p k = some d) : EntryGeometry x.2.1 d := by
  unfold sweepEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl := Option.some.inj hd
  have hc' : mosaicCaller x a = some c := by
    rw [hp, P562.readMosaicPiece_request] at hc; exact hc
  have h1 := P1118.sweep_event hp he
  rw [P874.requestTrace_eq hc'] at h1
  have hm := List.mem_of_getElem? h1
  exact geometry_of (P659.detached_located (P1291.mosaic_good hx hc').2 hm)
    (P656.detached_valid hm).1 (form_detached (clear_mosaic a hc') e)

/-- The entry of a terminal is the untouched birth, or a continuation at slot 0. -/
theorem terminal_geometry (hx : x.2.2.2 = false) {p : MosaicPiece x} {j : ℕ} {a t}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.terminal a t)) {d}
    (hd : terminalEntry x p = some d) :
    EntryGeometry x.2.1 d ∧ (d.fresh = true → mosaicCaller x p.request.address = some d) := by
  unfold terminalEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc' : mosaicCaller x a = some c := by
    rw [hp, P562.readMosaicPiece_request] at hc; exact hc
  split_ifs at hd with h0
  · obtain rfl := Option.some.inj hd
    have hg := P1291.mosaic_good hx hc'
    exact ⟨geometry_of hg.2 hg.1.1 (form_mosaic a hc'), fun _ => hc⟩
  · obtain rfl := Option.some.inj hd
    obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
    have hs : ∃ l, mosaicState x a l = some z := by
      rw [hp] at hz; exact ⟨_, hz⟩
    obtain ⟨l, hs⟩ := hs
    have hg := P1291.state_good hx hs
    have hloc : (P659.Located D ∧ Function.Injective D.dart) ∧ D.filling.1 = z.disk.filling.1 := by
      split_ifs at hD
      · exact hD ▸ ⟨hg, rfl⟩
      · exact hD ▸ ⟨P1291.rerootAt_located hg.1 hg.2 _, P966.reroot_degree _ _⟩
    refine ⟨⟨hloc.1.1, hloc.1.2, fun h => (by cases h), fun _ => ⟨rfl, rfl, fun hpos hr => ?_⟩⟩,
      fun h => by cases h⟩
    have := state_point hc' hr hs
    dsimp only at hpos
    omega

/-- The mode of a present entry. -/
theorem mode_fits {c : FiniteChartCode} {i : ℕ} {d}
    (hs : ∀ s, cutSign c x P m none i = some s → d.fresh = true → s = (d.positive, callerDirection x.2.1 d)) :
    ModeFits x.2.1 d (signedMode (cutSign c x P m none i) (callerMode x.2.1 d)) := by
  cases hd : d.fresh with
  | false => exact inherited_signs_irrelevant hd _
  | true =>
    cases hc : cutSign c x P m none i with
    | none => exact callerMode_fits
    | some s =>
      have := hs s hc hd
      subst this
      simp [ModeFits, signedMode, callerMode, hd]

/-- **The finite part**: no probability is left. -/
theorem entry_facts (hx : x.2.2.2 = false) {c : FiniteChartCode} {i : ℕ} {d}
    (hd : nuisanceEntry c x P m i = some d) : EntryGeometry x.2.1 d ∧
      ModeFits x.2.1 d (signedMode (cutSign c x P m none i) (callerMode x.2.1 d)) := by
  unfold nuisanceEntry at hd
  dsimp only at hd
  by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left hg] at hd; cases hd
  rw [ite_eq_right hg] at hd
  obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hq := P1118.piece_get hp
  have hsign : ∀ s, cutSign c x P m none i = some s → terminalSign x p = some s := by
    intro s hs
    change (if (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0 then none else
      ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).bind (terminalSign x)) = some s at hs
    split_ifs at hs
    rw [hp, Option.bind_some] at hs
    exact hs
  cases hr : p.request with
  | terminal a t =>
    rw [hr] at hq
    simp only [hr] at hd
    split_ifs at hd
    obtain ⟨h1, h2⟩ := terminal_geometry hx hq hd
    refine ⟨h1, mode_fits fun s hs hf => ?_⟩
    have h3 := hsign s hs
    have h4 := h2 hf
    unfold terminalSign at h3
    simp only [hr] at h3 h4
    rw [h4] at h3
    exact (Option.some.inj h3).symm
  | sweep a t u =>
    rw [hr] at hq
    simp only [hr] at hd
    have hm := List.mem_of_getElem? hd
    rw [List.mem_mergeSort] at hm
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hm
    refine ⟨sweep_geometry hx hq hk, mode_fits fun s hs _ => ?_⟩
    have h3 := hsign s hs
    simp [terminalSign, hr] at h3
  | _ => simp [hr] at hd

/-- `P1190.Gap3`. -/
theorem Gap3_of : CriticalFK.P1190.Gap3 := by
  intro Ω _ p F L hp c hc bound j i
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, Visits (P562.palmTape (p.finite j z.1)) :=
    ae_of_ae_map (P562.stageTape_measurable p hp.1 j).aemeasurable
      ((P562.stageTape_ac p hp.1 c bound j).ae_le P1291.visits_ae)
  have h2 : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    obtain ⟨-, hm, hl⟩ := hp.1.1.2.1 j
    exact ae_of_ae_map hm.aemeasurable (hl ▸ P1596.bit_ae (p.scale j))
  have h3 : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h2)
  filter_upwards [h1, h3] with z hv hb
  refine ⟨hv, fun d hd => ?_⟩
  obtain ⟨g, hm⟩ := entry_facts hb (c := c) (P := p.scale j) (m := z.2) (i := i) hd
  refine ⟨g, ?_⟩
  have he : (headerAt p c j z).1.2 i = signedMode (cutSign c (p.finite j z.1) (p.scale j) z.2 none i)
      (((entryAt p c j z i).map (callerMode (p.finite j z.1).2.1)).getD freshMode) := rfl
  rw [he, hd]
  exact hm

#print axioms Gap3_of
end CriticalFK.P1566
