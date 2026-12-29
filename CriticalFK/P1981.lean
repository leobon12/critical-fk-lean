import CriticalFK.P1981Jump
import CriticalFK.P1981Whole

/-! P1981. **The transports of a regular sequence of charts settle** (`P1893.Gap10`). The labels which a piece creates are seen by each consumer as
finitely many arcs with marked ends, or not at all (`SeenBy`: `sweep_seen`, `outer_seen`, `inner_seen`, `root_seen`); a consumer which reads its
target has marked ends too; a disk which is kept whole is read by `use_birth` or `use_heir`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P965 P1645 P872 P865 P1893
open P1647
open P1648 (port_read central_read face_read)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

theorem zip_sorted (l : List ℕ) (q : ℕ × ℕ → Bool) : (l.zipIdx.filter q).Pairwise fun a b => a.2 < b.2 := by
  refine List.Pairwise.sublist List.filter_sublist ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

theorem use_all_sweep (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hi : (requests ch)[i]? = some (.sweep n t u)) (k : ℕ)
    (hA : Apart ch Q M X S n t ∨ Anch ch Q M X S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) := by
  have e : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) z w, mosaicState x n (requestStep x P (requests ch) m n t) = some z → mosaicState x n (requestStep x P (requests ch) m n u) = some w →
      chartInterface x P ch.key.requests m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P m z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (requests ch) m n t), mosaicState x n (requestStep x P (requests ch) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  by_cases hk : k < 2
  · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
        ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
      interval_cases k
      · exact ⟨.left, fun z L => rfl⟩
      · exact ⟨.right, fun z L => rfl⟩
    exact use_sweep E hi s hA hS (.of_forall fun j z w hz hw => by rw [e _ _ _ z w hz hw, hs])
  · refine empty_fixed ?_
    filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [e _ _ _ z w h3 h4]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [Nat.add_comm]; rfl

/-- **A terminal** at a later time. -/
theorem use_all_terminal (E : Env ch Q M X) {i : ℕ} {t : MosaicTime} (hi : (requests ch)[i]? = some (.terminal n t)) (ht : t ≠ .start) (k : ℕ)
    (hA : Apart ch Q M X S n t ∨ Anch ch Q M X S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) := by
  have rd := reads_stop hi ht
  have hc : IsCut ch.key.requests n t := .stop (List.mem_of_getElem? hi)
  have hl : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧ mosaicState (X j) n (stp ch Q M X n t j) = some z :=
    .of_forall fun j => live E rd hc j
  have e : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) z, mosaicState x n (requestStep x P (requests ch) m n t) = some z → chartInterface x P ch.key.requests m (i, false, k) =
      ((if requestStep x P (requests ch) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P m z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (requests ch) m n t) with
      | some w => if requestStep x P (requests ch) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp ch Q M X n t j) = some z → chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) =
      ([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD [] := by
    refine .of_forall fun j z hz => ?_
    have h7 : 0 < stp ch Q M X n t j := (legal (E.draft j) hi).2.2.2.2 ht
    rw [e _ _ _ z hz, ite_eq_right fun h => h7.ne' h.1]
  rcases k with - | - | k
  · refine use_terminal E rd hc .left True hA hS ?_
    filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
    have vz := valid_state h2 h3 hz
    rw [h1 z hz]
    constructor
    · intro v b b' h5 h6
      refine zipIdx_unique ?_ h5 h6
      have h7 := vz.2.1
      rw [SlotFrame.Valid] at h7
      have h8 := List.nodup_cons.1 h7
      have h9 := (List.nodup_append.1 h8.2).1
      rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
      rw [List.nodup_append] at h9
      refine ⟨?_, List.nodup_reverse.2 h9.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
      · rintro (h | h)
        · exact h9.2.2 _ (List.mem_reverse.1 h) _ (List.mem_singleton_self _) rfl
        · exact target_active vz.2.1 (List.mem_singleton.1 h).symm
      · rintro rfl
        rw [List.mem_singleton.1 hb] at ha
        exact h8.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.1 ha)))
    · intro v b
      have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx =
          sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
        rw [List.zipIdx_append]
        simp [sideLabels, SlotFrame.sideList]
      change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
      rw [this, List.mem_append, List.mem_singleton]
      simp [SlotFrame.sideList]
  · refine use_terminal E rd hc .right False hA hS ?_
    filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
    rw [h1 z hz]
    refine ⟨one_side (valid_state h2 h3 hz).2.1 _, fun v b => ?_⟩
    simp
  · refine empty_fixed ?_
    filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩
    rw [h1 y h4]; rfl

/-- **All consuming interfaces**, for labels which every consumer sees as arcs or not at all. -/
theorem consumers (E : Env ch Q M X) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hO : ∀ᶠ j in atTop, One (S j))
    (H : ∀ n' ∈ callers ch, ∀ t', IsCut ch.key.requests n' t' → SeenBy ch Q M X S n' t') (i' k' : ℕ) :
    Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i', false, k') := by
  have R : ∀ n' t', readsTarget ch n' → IsCut ch.key.requests n' t' → Apart ch Q M X S n' t' ∨ Anch ch Q M X S n' t' := fun n' t' rd ht =>
    (H n' (reads_mem rd) t' ht).imp id fun h => h.elim And.right fun h => (h.1 rd).elim
  cases hi : (requests ch)[i']? with
  | none => exact empty_fixed (.of_forall fun j => by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none])
  | some r' =>
    have jump : ∀ (hj : r'.isJump = true), Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i', false, k') := fun hj => by
      have := use_all_jump E hi rfl hj k' (R _ _ (reads_jump hi hj) (.before hi rfl hj)) hS
      simpa only [port_read hi, Bool.false_eq_true, ite_false] using this
    cases r' with
    | central a b => exact empty_fixed (.of_forall fun j => by rw [port_read hi]; rfl)
    | fresh a => exact empty_fixed (.of_forall fun j => by rw [port_read hi]; rfl)
    | sweep a t u => exact use_all_sweep E hi k' (R _ _ (reads_sweep hi) (.sweep_first (List.mem_of_getElem? hi))) hS
    | terminal a t =>
      by_cases ht : t = .start
      · subst ht
        have hr := whole_not (E.draft 0) hi
        have hn : a ∈ callers ch := mem_of (ch := ch) hi
        have hA : Apart ch Q M X S a .start ∨ (RimOK ch Q M X S a ∧ Pure X S a) :=
          (H a hn .start .start).imp id fun h => h.elim (fun h => (hr h.1).elim) And.right
        by_cases hb : poolBirth (X 0) a = a
        · exact use_birth E hn hb hi k' (hA.imp id And.left) hS
        · exact use_heir E hn hr hb hi k' hA hS hO
      · exact use_all_terminal E hi ht k' (R _ _ (reads_stop hi ht) (.stop (List.mem_of_getElem? hi))) hS
    | bridge a ε => exact jump rfl
    | face a ε => exact jump rfl
    | chunk a ε t u => exact jump rfl

/-- **Transports out of ring slices.** -/
theorem slice_fixed (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hr : r.isChunk = true) (k i' k' : ℕ) :
    Settled (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k)) fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i', false, k') := by
  have none : (∀ᶠ j in atTop, chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k) = []) →
      Settled (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k)) fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i', false, k') :=
    fun h0 => ⟨(false, []), h0.mono fun j hj => quiet_read hj⟩
  have hv := fun j => legal (E.draft j) hi
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    have G := central_ev E
    rcases k with - | - | k
    · refine consumers E ?_ (central_one E hi 0) (fun _ hn _ ht => root_seen E (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2 hn ht) i' k'
      filter_upwards [G] with j ⟨pair, _, _, hp, _⟩
      rw [(central_read hi (hv j) hp).2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine consumers E ?_ (central_one E hi 1) (fun _ hn _ ht => root_seen E (.inr rfl) (red_rim E hi).1 (red_rim E hi).2 hn ht) i' k'
      filter_upwards [G] with j ⟨pair, _, _, hp, _⟩
      rw [(central_read hi (hv j) hp).2.2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine none ?_
      filter_upwards [G] with j ⟨pair, _, _, hp, _⟩
      exact (central_read hi (hv j) hp).2.2.2.2 k
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  rcases k with - | - | k
  · refine consumers E (.of_forall fun j => ?_) (ring_one E hi hring 0) (fun _ hn _ ht => outer_seen E hi hring hn ht) i' k'
    obtain ⟨z, e, s, runs, -, -, -, -, -, ⟨ρ, -, h1⟩, -⟩ := face_read hi hring (hv j)
    rw [h1]; exact zip_sorted _ _
  · refine consumers E (.of_forall fun j => ?_) (ring_one E hi hring 1) (fun _ hn _ ht => inner_seen E hi hring hn ht) i' k'
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, h1, -⟩ := face_read hi hring (hv j)
    rw [h1]; simpa using zip_sorted _ fun _ => true
  · refine none (.of_forall fun j => ?_)
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, -, h1⟩ := face_read hi hring (hv j)
    exact h1 k

/-- **Transports out of sweeps.** -/
theorem sweep_fixed (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hi : (requests ch)[i]? = some (.sweep n t u)) (k i' k' : ℕ) :
    Settled (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k)) fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i', false, k') := by
  have e : (∃ s0, ∀ j, chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k) = newLabels (X j) (Q j) ch.key.requests (M j) n t u s0) ∨
      ∀ j, chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k) = [] := by
    have e : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), chartInterface x P ch.key.requests m (i, true, k) = ((match mosaicState x n (requestStep x P (requests ch) m n t),
        mosaicState x n (requestStep x P (requests ch) m n u) with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => [])[k]?).getD [] := fun x P m => by rw [interface_eq x P hi]; rfl
    rcases k with - | - | k
    · refine .inl ⟨.left, fun j => ?_⟩
      rw [e, newLabels]; cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n t) <;> cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n u) <;> rfl
    · refine .inl ⟨.right, fun j => ?_⟩
      rw [e, newLabels]; cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n t) <;> cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n u) <;> rfl
    · refine .inr fun j => ?_
      rw [e]; cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n t) <;> cases mosaicState (X j) n (requestStep (X j) (Q j) (requests ch) (M j) n u) <;> rfl
  rcases e with ⟨s0, e⟩ | e
  · simp only [e]
    exact consumers E (.of_forall fun j => source_sorted _ _ _ _ _) (.of_forall fun j => sweep_one E hi s0 j) (fun _ hn _ ht => sweep_seen E hi s0 hn ht) i' k'
  · exact ⟨(false, []), .of_forall fun j => quiet_read (e j)⟩

/-- **`P1893.Gap10`: transports settle.** -/
theorem Gap10_of : CriticalFK.P1893.Gap10 := by
  intro c hc Q M X hF hL i k i' k'
  have E : Env c Q M X := ⟨hc, hF, hL⟩
  cases hr : (requests c)[i]? with
  | none => exact ⟨(false, []), .of_forall fun j => quiet_read (quiet_port fun r h => by cases hr.symm.trans h)⟩
  | some r =>
    by_cases h1 : r.isChunk = true
    · exact slice_fixed E hr h1 k i' k'
    by_cases h2 : r.isSweep = true
    · cases r with
      | sweep n t u => exact sweep_fixed E hr k i' k'
      | _ => cases h2
    exact ⟨(false, []), .of_forall fun j => quiet_read (quiet_port fun r' h => by
      cases hr.symm.trans h; exact ⟨by simpa using h2, by simpa using h1⟩)⟩

end CriticalFK.P1981
#print axioms CriticalFK.P1981.Gap10_of
