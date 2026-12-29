import CriticalFK.P966ActualMain
import CriticalFK.P1291Tail
import CriticalFK.P1647Rim

/-! P1666: a terminal which stops a route after at least one step. Its entry keeps the target of the route, so its path
is the path of the caller from the stopping step on. Restarted paths converge in J1 if close time changes hit the
restarting times exactly. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1666

/-- The path from the time `s` on. -/
def tailPath (x : S12.SidePath) (s : ℝ≥0) : S12.SidePath :=
  ⟨fun u => x (s + u), x.cadlag.comp_of_monotone_of_continuous (fun _ _ h => add_le_add_right h s) (by fun_prop)⟩

/-- **Restarting converging paths.** -/
theorem tail_tendsto {z W : ℕ → S12.SidePath} {x : S12.SidePath} {A : ℕ → ℝ≥0} {s : ℝ≥0}
    (H : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ᶠ j in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l u : ℝ) - u| ≤ ε) ∧
      (∀ u ≤ T, dist (z j (l u)) (x u) ≤ ε) ∧ l s = A j)
    (hW : ∀ᶠ j in atTop, ∀ u, W j u = z j (A j + u)) : Tendsto W atTop (𝓝 (tailPath x s)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro η hη T
  filter_upwards [H (η / 2) (by positivity) (s + T), hW] with j ⟨l, l1, l2, l3⟩ hw
  refine ⟨P966.shiftIso l s, fun u => ?_, fun u hu => ?_⟩
  · have a1 : (l s : ℝ) + P966.shiftIso l s u = l (s + u) := by exact_mod_cast P966.add_shiftIso l s u
    have a2 := abs_le.1 (l1 (s + u))
    have a3 := abs_le.1 (l1 s)
    push_cast at a2
    rw [abs_le]
    constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  · rw [hw, ← l3, P966.add_shiftIso]
    exact (l2 (s + u) (add_le_add_right hu s)).trans (by linarith)

section finite
open I01 S03 S08 S48 P656 P1291
variable {k : ℕ} {x : FiniteSample k}

/-- **A stopped caller keeps its target.** -/
theorem stopped_keeps {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {t₀ : ℕ} (hct : c.target x = some t₀) :
    (stopped c z).target x = some t₀ := by
  have hact : (stopped c z).active = z.pointedDisk.boundary[0]?.getD 0 := rfl
  have hv0 : (P872.start x c).Valid := by
    have := caller_initial hc hct
    simpa [P872.start, hct] using this
  have hs2 := target_perimeter hc (by simp [hct])
  have hs : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
  have hm0 := hc.2.1 _ (target_spec hct).1
  have a0 : (P872.start x c).frame.active = c.active := frameAt_active _ hs
  have t0 : (P872.start x c).frame.target = t₀ := by
    show (frameAt _ _ (c.disk.boundary.idxOf ((c.target x).getD c.active))).target = _
    rw [hct, Option.getD_some, frameAt_target _ (List.idxOf_lt_length_iff.2 hm0),
      List.getElem?_idxOf hm0, Option.getD_some]
  have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) (P872.start x c) := by
    simp [callerTrace, hct, routeTrace, P872.start]
  have key : z.Valid ∧ z.frame.target = t₀ ∧
      (z.frame.active = c.active ∨ ∀ d, sideNumber (z.disk.dart d) ≠ c.active) := by
    unfold P872.before at hz
    split_ifs at hz with h0
    · obtain rfl := Option.some.inj hz
      exact ⟨hv0, t0, .inl a0⟩
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
      rw [htr] at ha
      obtain ⟨h1, h2, -, h4, -⟩ := trace_state _ _ _ _ ha
      exact ⟨h1, h2.trans t0, .inr (a0 ▸ h4)⟩
  obtain ⟨hv, ht, hsrc⟩ := key
  obtain ⟨E, r, hE, hr⟩ := pointed_root hv
  have hrim : z.pointedDisk.boundary = frameRim z.frame := by rw [hE]; exact hr.rim hv
  have hda : (stopped c z).active = z.frame.active := by rw [hact, hrim]; rfl
  have hnd : z.frame.active ≠ z.frame.target := by
    have := hv.2.1
    unfold SlotFrame.Valid SlotFrame.slots at this
    intro he
    rw [he] at this
    simp at this
  have hmem : t₀ ∈ z.pointedDisk.boundary := by rw [hrim, ← ht]; simp [frameRim]
  have hct' := hct
  unfold FanCaller.target at hct' ⊢
  split_ifs at hct' with h1
  have hgood : t₀ ∈ (stopped c z).eligible ∧ t₀ ≠ (stopped c z).active :=
    ⟨List.mem_filter.2 ⟨(target_spec hct).1, decide_eq_true hmem⟩, by rw [hda, ← ht]; exact hnd.symm⟩
  have h2 : ∃ j, ∃ t, (stopped c z).targetAt x j = some t ∧ t ∈ (stopped c z).eligible ∧ t ≠ (stopped c z).active :=
    ⟨_, t₀, hct', hgood⟩
  rw [dite_eq_left h2]
  have hf : Nat.find h2 = Nat.find h1 := by
    refine find_eq h1 h2 ⟨t₀, hct', hgood⟩ ?_
    rintro j ⟨u, u1, u2, u3⟩
    have u4 := List.mem_filter.1 (show u ∈ c.eligible.filter (· ∈ z.pointedDisk.boundary) from u2)
    have u5 : u ∈ z.pointedDisk.boundary := of_decide_eq_true u4.2
    refine ⟨u, u1, u4.1, fun he => ?_⟩
    rcases hsrc with h | h
    · exact u3 (by rw [hda, h, he])
    · rw [hE] at u5
      obtain ⟨d, hd⟩ := boundary_dart u5
      exact h (r d) (hd.trans he)
  rw [hf]
  exact hct'

/-- The path of a stopped caller is the path of the caller from the stopping step on. -/
theorem stopped_path {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ} (hl : 0 < l)
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {P : ℝ} (hP : 1 < P) (u : ℝ≥0) :
    callerPath x (stopped c z) P u = callerPath x c P (l * P163.clockMesh P + u) := by
  obtain ⟨t, ht⟩ : ∃ t, c.target x = some t := by
    cases h : c.target x with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have h0 : callerTrace x c = [] := by simp [callerTrace, h]
      simp [P872.before, h0, hl.ne'] at hz
  have hm := P163.clockMesh_pos hP
  have fl : ⌊(l * P163.clockMesh P + u) / P163.clockMesh P⌋₊ = l + ⌊u / P163.clockMesh P⌋₊ := by
    rw [add_div, mul_div_cancel_right₀ _ hm.ne', add_comm, Nat.floor_add_natCast zero_le, add_comm]
  rw [P661.callerPath_eq, P661.callerPath_eq, P661.sidesPath_apply hP, P661.sidesPath_apply hP, fl,
    stopped_sides hc hz (stopped_keeps hc hz ht)]

/-- The entry of a terminal which is not at the start. -/
theorem terminal_path {x : PalmSample} {P : ℝ} (hP : 1 < P) {q : MosaicRequests} {m : MosaicMarks} {i : ℕ}
    {n : S12.Address} {t : MosaicTime} {c} (hc : mosaicCaller x n = some c) (hl : 0 < requestStep x P q m n t)
    (hs : (mosaicState x n (requestStep x P q m n t)).isSome) :
    ∃ d, terminalEntry x (readMosaicPiece x P q m i (.terminal n t)) = some d ∧
      ∀ u, callerPath x.2.1 d P u = callerPath x.2.1 c P (requestStep x P q m n t * P163.clockMesh P + u) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  have hb : P872.before (P872.start x.2.1 c) (callerTrace x.2.1 c) (requestStep x P q m n t) = some z := by
    obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.1 hz
    cases hc.symm.trans hc'
    exact h
  refine ⟨stopped c z, ?_, stopped_path (P1647.mosaic_valid hc) hl hb hP⟩
  have hcell : (readMosaicPiece x P q m i (.terminal n t)).terminalCell = some z.pointedDisk := by
    have h1 : (readMosaicPiece x P q m i (.terminal n t)).after = some z := hz
    have h2 : (readMosaicPiece x P q m i (.terminal n t)).last = requestStep x P q m n t := rfl
    unfold MosaicPiece.terminalCell
    rw [h1, h2]
    simp [hl.ne']
  have h2 : (readMosaicPiece x P q m i (.terminal n t)).last = requestStep x P q m n t := rfl
  have h3 : mosaicCaller x (readMosaicPiece x P q m i (.terminal n t)).request.address = some c := hc
  unfold terminalEntry
  rw [h3, hcell, h2]
  simp [hl.ne', stopped]
end finite
end CriticalFK.P1666
