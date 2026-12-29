import CriticalFK.P2261Off
import CriticalFK.P2181Plan

/-! P2261: **`P2181.Gap1`: slices consume nothing which a slice created.** A slice of the central ring consumes nothing. A slice of a ring consumes at most the slot which was active just before the jump (`ring_input`),
and this slot carries no label which a slice created (`slice_off`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2261
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- A slice of a designated ring consumes at most the active slot. -/
theorem ring_input (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (l : ℕ) :
    ∀ᶠ j in atTop, ∀ a ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, l), ∃ z,
      mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) = some z ∧ z.frame.active = a.1 := by
  have hj := (ring_jump hr).1
  obtain ⟨s1, hs1⟩ := P1647.ring_side E hi rfl hj hr
  filter_upwards [jump_facts E hi rfl hj, hs1, ring_big E hi rfl hj 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h9 h10 a ha
  refine ⟨z, h4.1, ?_⟩
  obtain ⟨runs, hst⟩ := h9 z e h4
  obtain ⟨-, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
  have hin : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
  have side : ∀ s : F14.Side, a ∈ ((sideLabels z.frame s).filter fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary) → z.frame.active = a.1 := by
    intro s hs
    obtain ⟨v, d⟩ := a
    rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at hs
    rcases hs with ⟨⟨-, h12⟩ | ⟨q, -, h12⟩, h13⟩
    · exact h12.symm
    · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
  rw [port_read hi, ite_eq_right Bool.false_ne_true] at ha
  change a ∈ ((pc p ω h m i r j).inputs[l]?).getD [] at ha
  rw [hin] at ha
  split_ifs at ha with h11
  · rcases l with - | - | l
    · exact side .left ha
    · exact side .right ha
    · simp [PeelState.freshSides] at ha
  · simp at ha

/-- **The active slot before a requested jump carries no label which a slice created.** -/
theorem slice_off (E : Env p ω h m) (N : New p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) :
    Off p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address i' := by
  have W : Eater p ω h m i' r' (.beforeJump i') :=
    { get := hi', cen := (by rintro ⟨_, _, rfl⟩; cases hj'), fre := (by rintro a rfl; cases hj'), work := ⟨hi', rfl, .inr (.inl hj')⟩, cut := .before hi' rfl hj'
      first := (jump_facts E hi' rfl hj').mono fun j ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.symm
      live := jump_live E hi' rfl hj' }
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · exact root_off E N W hj' (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2
    · exact root_off E N W hj' (.inr rfl) (red_rim E hi).1 (red_rim E hi).2
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  interval_cases k
  · exact outer_off E hi hj N W hj' (outer_anch E hi hring) (outer_mem E hi hring)
  · exact inner_off E hi hj N W hj' (fun n' hn' hb => inner_rim E hi hring hn' hb) (inner_mem E hi hring)

/-- One sample with marks: no slice consumes a label which a slice created. -/
theorem no_hit (E : Env p ω h m) (N : New p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hr' : r'.isChunk = true) (l : ℕ) :
    ∀ᶠ j in atTop, ∀ d c, ¬ P2181.Hit (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) d c := by
  by_cases hc : IsCentral r'
  · obtain ⟨a, b, rfl⟩ := hc
    refine .of_forall fun j d c ⟨v, _, h2⟩ => ?_
    rw [P2176.central_none hi'] at h2
    cases h2
  have hring : isRing r' = true := by
    cases r' with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr'
  filter_upwards [slice_off E N hi hr hk hi' (ring_jump hring).1, ring_input E hi' hring l] with j h1 h2 d c ⟨v, h3, h4⟩
  obtain ⟨z, h5, h6⟩ := h2 _ h4
  exact h1 z h5 (h6 ▸ List.mem_map.2 ⟨_, h3, rfl⟩)

/-- Almost every sample and choice of marks. -/
theorem news (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → New p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  exact Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → New p z.1 h z.2) (ae_all_iff.2 fun h => new_ae hT hF hp hm h)

/-- **`P2181.Gap1`.** -/
theorem Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2181.Gap1 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, (∀ h, eventuallyAdmissible y.primary ω h u → Env y.primary ω h u) ∧ ∀ h, eventuallyAdmissible y.primary ω h u → New y.primary ω h u}, univ, ?_,
    .of_forall fun _ => trivial, fun ω hω r _ _ => ?_⟩
  · filter_upwards [P2181.envs hT hF (.inl hp.1) hp.2, news hT hF (.inl hp.1) hp.2] with ω h1 h2 using h1.and h2
  filter_upwards [hω] with u ⟨E, N⟩ e J π ok p i P s j Q s1 t1 hi k hk l _ hj
  have ha := P2176.ok_admitted ok
  obtain ⟨r1, a1, c1⟩ := P2181.chunk_cuts (P2176.spot_reads ok s1) hi
  obtain ⟨r2, a2, c2⟩ := P2181.chunk_cuts (P2176.spot_reads ok t1) hj
  have hc : ∀ {r}, P1681.Cuts r → r.isChunk = true := by rintro r (⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩) <;> rfl
  exact no_hit (E _ ha) (N _ ha) a1 (hc c1) hk a2 (hc c2) l

end CriticalFK.P2261
#print axioms CriticalFK.P2261.Gap1_of
