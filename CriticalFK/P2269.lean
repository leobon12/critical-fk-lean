import CriticalFK.P2269Land
import CriticalFK.P2269Lists
import CriticalFK.P2257
import CriticalFK.P2261
import CriticalFK.P2181Eat
import CriticalFK.P2205Plan

/-! P2269: **`P2205.Gap2`: which single labels a bridge or the root slice of a ring consumes.** The active slot before a jump is a label of a passage which ends at the jump, with the number 0, or no label (`P2257.active_off`, `P2261.slice_off`);
the paired slot is no label, or its number has the order of the scale (`P2269Land.paired`); the consumer has only the number 0 (`P2269Eat.jump_lists`); so the rows are these labels (`P2269Lists.rule_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2269
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2264
open P1648 (Eater ring_state outer_one face_read inner_mono outer_mem inner_mem outer_anch blue_rim red_rim jump_named jump_vl)
open P873 (IsCentral)
open P2181 (Hit)
open P2254 (lw)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem eater (E : Env p ω h m) {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) : Eater p ω h m i' r' (.beforeJump i') :=
  { get := hi', cen := (by rintro ⟨_, _, rfl⟩; cases hj'), fre := (by rintro a rfl; cases hj'), work := ⟨hi', rfl, .inr (.inl hj')⟩, cut := .before hi' rfl hj'
    first := (jump_facts E hi' rfl hj').mono fun j ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.symm
    live := jump_live E hi' rfl hj' }

/-- A label stands once in a slice of a ring, also of a whole ring. -/
theorem ring_one (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) {k : ℕ} (hk : k < 2) :
    ∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) := by
  filter_upwards [E.set.legal.at hi, ring_state E hi hr] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩
  obtain ⟨z', e', s', runs', g1, -, g3, g5, g6, -, g4, -⟩ := face_read hi hr hv
  cases k3.1.symm.trans g1.1; cases k3.2.symm.trans g1.2; cases k7.symm.trans g3
  interval_cases k
  · have hw : e.after.Valid := valid_state k1 k2 k5
    obtain ⟨f1, f2, -, -, f5, f6⟩ := outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4
    intro v d d' hd hd'
    obtain ⟨q, hq⟩ := List.getElem?_of_mem (f6 v (List.mem_map.2 ⟨_, hd, rfl⟩)).1
    have h1 := (f5 q d).1 ⟨q, v, d, rfl, rfl, hq, hd⟩
    have h2 := (f5 q d').1 ⟨q, v, d', rfl, rfl, hq, hd'⟩
    omega
  · have top : innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := (P1646.face_places _ _ _ z e s runs k3.1 k3.2 k7).2.1
    have q2 := inner_mono (facePanel (p.finite j ω).2.1 z e) g6
    rw [top] at q2
    have hin : e.child.boundary.length = runs.sum ∧ e.child.boundary.Nodup :=
      ⟨by rw [P656.boundary_length, ((step_lengths k3.1 k3.2).2 s runs k7).1], P656.boundary_nodup _ (P656.event_child_injective k4)⟩
    have hw : (if s = .left then innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).2⌋₊
        else runs.sum - innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).1⌋₊) ≤ runs.sum := by
      split_ifs
      · exact q2
      · exact Nat.sub_le _ _
    refine P2181.arc_one hin.2 g4 (fun r _ h => ?_) (P2181.back_inj hw)
    rw [hin.1]; exact Nat.mod_lt _ (by omega)

/-! ### One jump -/

/-- The active slot before the jump has the number 0, or no number. -/
def Act (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (i : ℕ) : Prop :=
  ∃ A : Prop, ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z → ∀ d : ℕ, (z.frame.active, d) ∈ S j ↔ A ∧ d = 0

theorem Act.none {i : ℕ} (H : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z → z.frame.active ∉ Lb (S j)) : Act p ω h m S n i :=
  ⟨False, H.mono fun _ h z hz _ => ⟨fun hd => (h z hz (List.mem_map.2 ⟨_, hd, rfl⟩)).elim, fun h => h.1.elim⟩⟩

/-- **What a jump meets of a list of labels.** -/
theorem meets_of (Z : Sure p ω h m) {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) {u : MosaicTime}
    (one : ∀ᶠ j in atTop, One (S j)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (a : Act p ω h m S r'.address i')
    (K : Spot p ω h m S n u r'.address (.beforeJump i')) (A : r'.address = n → Anch p ω h m S n u)
    (same : r'.address = n → (∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i') j) → ∀ s c0, ¬ ∀ᶠ j in atTop, ∃ z,
      mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i') j) = some z ∧ Rel (z.frame.sideList s) (S j) (lw p ω h m n s (.afterJump i') (.afterJump i') j + 1) c0) :
    ∃ (A C : Prop) (σ : ℕ) (y : ℕ → ℤ) (B : ℝ), 0 < B ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 B) ∧
      ∀ᶠ j in atTop, (S j).Pairwise (fun a b => a.2 < b.2) ∧ ∀ v < 2, (∀ a ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, v), a.2 = 0) ∧
        ∀ d e, Hit (S j) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, v)) d e ↔ e = 0 ∧ ((A ∧ d = 0) ∨ ((C ∧ v = σ) ∧ (d : ℤ) = y j)) := by
  obtain ⟨g, b, s, R⟩ := jump_lists Z.gen.env hi' rfl hj'
  obtain ⟨A0, a⟩ := a
  have sdq : ∀ v < 2, sd v = s ↔ v = if s = .left then 0 else 1 := by
    intro v hv
    interval_cases v <;> cases s <;> simp [sd]
  obtain ⟨C0, y, B, hB, hy, H⟩ : ∃ (C0 : Prop) (y : ℕ → ℤ) (B : ℝ), 0 < B ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 B) ∧
      ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z → ∀ d, Rel (z.frame.sideList s) (S j) (lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1) d ↔ C0 ∧ d = y j := by
    rcases paired Z (eater Z.gen.env hi' hj') hj' one K A same s with h1 | ⟨y, B, h1, h2, h3⟩
    · refine ⟨False, fun j => (⌊p.scale j⌋₊ : ℕ), 1, one_pos, ?_, h1.mono fun j h z hz d => by simp [h z hz d]⟩
      exact (((tendsto_nat_floor_div_atTop (R := ℝ)).comp Z.gen.scale).congr fun j => by simp)
    · exact ⟨True, y, B, h1, h2, h3.mono fun j h z hz d => by rw [h z hz d]; simp⟩
  refine ⟨g ∧ A0, b ∧ C0, if s = .left then 0 else 1, y, B, hB, hy, ?_⟩
  filter_upwards [R, a, H, hS] with j ⟨c, z, e, h1, h2, h3, h4, h5⟩ h6 h7 h8
  refine ⟨h8, fun v hv => ⟨fun a ha => ((h5 v hv a.1 a.2).1 ha).1, fun d q => ?_⟩⟩
  have h7 := h7 z h3.1
  rw [h4 s] at h7
  have h7' : ∀ d : ℕ, (∃ w, (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some w ∧ (w, d) ∈ S j) ↔ C0 ∧ (d : ℤ) = y j := fun d => by
    rw [← h7 d, show ((e.after.frame.sideList s).length : ℤ) + 1 = (((e.after.frame.sideList s).length + 1 : ℕ) : ℤ) by push_cast; rfl, rel_nat]
    refine exists_congr fun w => and_congr_right fun _ => ⟨fun h => ⟨d, rfl, h⟩, fun ⟨d', q1, q2⟩ => ?_⟩
    obtain rfl : d' = d := by exact_mod_cast q1
    exact q2
  rw [← sdq v hv]
  constructor
  · rintro ⟨w, q1, q2⟩
    obtain ⟨rfl, ⟨g1, rfl⟩ | ⟨g1, g2, g3⟩⟩ := (h5 v hv w q).1 q2
    · obtain ⟨q3, q4⟩ := (h6 z h3.1 d).1 q1
      exact ⟨rfl, .inl ⟨⟨g1, q3⟩, q4⟩⟩
    · obtain ⟨q3, q4⟩ := (h7' d).1 ⟨w, g3, q1⟩
      exact ⟨rfl, .inr ⟨⟨⟨g1, q3⟩, g2⟩, q4⟩⟩
  · rintro ⟨rfl, ⟨⟨g1, g2⟩, rfl⟩ | ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩⟩
    · exact ⟨_, (h6 z h3.1 0).2 ⟨g2, rfl⟩, (h5 v hv _ 0).2 ⟨rfl, .inl ⟨g1, rfl⟩⟩⟩
    · obtain ⟨w, q1, q2⟩ := (h7' d).2 ⟨g2, g4⟩
      exact ⟨w, q2, (h5 v hv _ 0).2 ⟨rfl, .inr ⟨g1, g3, q1⟩⟩⟩

/-- The conclusion for one source interface and one jump. -/
def Meet1 (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i k i' : ℕ) : Prop :=
  ∃ (A C : Prop) (σ : ℕ) (y : ℕ → ℤ) (B : ℝ), 0 < B ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 B) ∧
    ∀ᶠ j in atTop, (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)).Pairwise (fun a b => a.2 < b.2) ∧ ∀ v < 2, (∀ a ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, v), a.2 = 0) ∧
      ∀ d e, Hit (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, v)) d e ↔ e = 0 ∧ ((A ∧ d = 0) ∨ ((C ∧ v = σ) ∧ (d : ℤ) = y j))

/-- **The source is a passage.** -/
theorem sweep_meets (Z : Sure p ω h m) (X : P1644.Set3 p ω m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k : ℕ} (hk : k < 2)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) : Meet1 p ω h m i k i' := by
  have E := Z.gen.env
  have T := typ_of E.set
  obtain ⟨s0, hs⟩ : ∃ s0, ∀ x P, chartInterface x P h m (i,true,k) = newLabels x P h m n t u s0 := by
    have e1 : ∀ x P, chartInterface x P h m (i,true,k) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
    refine ⟨if k = 0 then .left else .right, fun x P => ?_⟩
    rw [e1, newLabels]
    interval_cases k <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  unfold Meet1
  simp only [hs]
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have G := sweep_states E hi
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hh : Here p ω n := G.mono fun j ⟨c, _, _, h1, _⟩ => ⟨c, h1⟩
  have W := eater E hi' hj'
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h3, h4, h5, fun v hv => ?_⟩
    rw [newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  refine meets_of Z hi' hj' (n := n) (u := u) ?_ (.of_forall fun j => source_sorted _ _ _ _ _) ?_ ?_ (fun _ => sweep_anch E hi s0) ?_
  · filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [newLabels_eq h3 h4]
    exact (one_side (valid_state h1 h2 h4).2.1 s0).filter _
  · rcases P2257.active_off E X hi s0 hi' rfl hj' with ⟨e1, hu⟩ | off
    · refine ⟨True, ?_⟩
      rw [e1]
      filter_upwards [G, hu, P2257.fresh_active E hi' e1 hj' X ct (by filter_upwards [G, hu] with j ⟨_, _, _, _, _, _, _, a⟩ b; omega)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 y hy d
      have h8 := h7 z y h3 hy
      rw [← h6] at hy
      cases h4.symm.trans hy
      obtain ⟨-, -, m2, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)
      constructor
      · exact fun h => ⟨trivial, by exact_mod_cast ((m2 d).1 ⟨d, rfl, h⟩).1⟩
      · rintro ⟨-, rfl⟩
        obtain ⟨d, q1, q2⟩ := (m2 0).2 ⟨rfl, h8⟩
        obtain rfl : d = 0 := by exact_mod_cast q1
        exact q2
    · exact .none off
  · refine outer_spot Z hn ⟨_, hi, rfl, .inl rfl⟩ (.of_forall fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl) W (sweep_anch E hi s0) mem fun e1 => ?_
    filter_upwards [E.adm, E.set.legal.at hi', W.first] with j hA hv hf h6
    have hii : i ≠ i' := by
      rintro rfl
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      cases hj'
    have h8 := (adm_of hA).separate i _ i' r' hi hi' hii
    have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).first = stp p ω h m n t j := rfl
    have h10 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).last = stp p ω h m n u j := rfl
    have h11 := (jump_first hj' hi' hv).2
    rw [e1] at hf
    unfold MosaicPiece.Separate at h8
    rw [request_eq, request_eq] at h8
    cases r' with
    | central a b => cases hj'
    | fresh a => cases hj'
    | terminal a b => cases hj'
    | sweep a b c => cases hj'
    | bridge a b => rcases h8 e1.symm with k | k | ⟨k, -⟩; · omega
                    · omega
                    · cases k
    | face a b => rcases h8 e1.symm with k | k | ⟨k, -⟩; · omega
                  · omega
                  · cases k
    | chunk a b c d => rcases h8 e1.symm with k | k | ⟨k, -⟩; · omega
                       · omega
                       · cases k
  · intro e1 hle s c0 H
    refine same_sweep Z hh (.after hi' e1 hj') cu ?_ hle H
    exact G

/-- **The source is a slice.** -/
theorem slice_meets (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) : Meet1 p ω h m i k i' := by
  have E := Z.gen.env
  have W := eater E hi' hj'
  have hS : ∀ᶠ j in atTop, (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)).Pairwise fun a b => a.2 < b.2 := by
    obtain ⟨K, C, ht, τ, hτ, hS, -⟩ := P2181.slice_runs E hi hr hk i' 0
    exact hS
  have ha : Act p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address i' := .none (P2261.slice_off E Z.new hi hr hk hi' hj')
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    have one := P2181.slice_one E hi (.inl ⟨a, b, rfl⟩) hk
    interval_cases k
    · rcases root_spot (n₀ := 0 :: r'.address) (u := .start) Z W (.inl rfl) (blue_c Z hi).rimo (blue_rim E hi).2 with K | K | ⟨K, -⟩
      · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inl K) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
      · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inr (.inl K)) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
      · simpa using congrArg List.length K
    · rcases root_spot (n₀ := 0 :: r'.address) (u := .start) Z W (.inr rfl) (red_c Z hi).rimo (red_rim E hi).2 with K | K | ⟨K, -⟩
      · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inl K) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
      · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inr (.inl K)) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
      · simpa using congrArg List.length K
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  have one := ring_one E hi hring hk
  interval_cases k
  · have hh : Here p ω r.address := (ring_state E hi hring).mono fun j ⟨c, _, _, _, _, h1, _⟩ => ⟨c, h1⟩
    refine meets_of (n := r.address) (u := .afterJump i) Z hi' hj' one hS ha ?_ (fun _ => outer_anch E hi hring) fun e1 hle s c0 H => ?_
    · refine outer_spot (i0 := i) (t := .beforeJump i) Z (jump_named E hi hj) ⟨r, hi, rfl, .inr (.inl hj)⟩ ((jump_vl E hi hj).mono fun j h => by omega) W (outer_anch E hi hring) ?_ fun e1 => ?_
      · filter_upwards [outer_mem E hi hring] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
        exact ⟨c, z, w, h1, h2, h3, by omega, h5⟩
      · filter_upwards [jump_vl E hi hj] with j a b; omega
    · exact same_ring Z hh (.after hi' e1 hj') hi hring rfl (.before hi' e1 hj') hle H
  · rcases inner_spot (n₀ := 0 :: r'.address) (u := .start) Z hi hj W (fun n' hn' hb => (inner_c Z hi hring hn' hb).rimo) (inner_mem E hi hring) with K | K | ⟨K, -⟩
    · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inl K) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
    · exact meets_of (n := 0 :: r'.address) (u := .start) Z hi' hj' one hS ha (.inr (.inl K)) (fun h => by simpa using congrArg List.length h) fun h => by simpa using congrArg List.length h
    · simpa using congrArg List.length K

/-! ### The surface -/

/-- **`P2205.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2205.Gap2 := by
  intro κ Ω _ x T F L hb c hc hR
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  have hq : Extraction x.primary ∧ HasMosaicLimits x.primary := by
    cases κ with
    | free => exact ⟨.inl hp.1, hp.2⟩
    | unit n => exact ⟨.inr ⟨n, hp.1⟩, hp.2⟩
  have real : ∀ᵐ z ∂allChartMeasure x.primary c, ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 := by
    refine (ae_allCharts x.primary c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
    filter_upwards [ae_restrict_mem hS] with z hz
    exact Eventually.mono hz fun j hj => hj.2
  filter_upwards [real, P2205.kinds_ae h1 h3 κ Ω x T F L hb c hc hR, ae_restrict_of_ae (sure_ae h1 h3 hq.1 hq.2 c.key.requests),
    ae_restrict_of_ae (P1644.set3_ae h1 h3 hq.1 hq.2)] with z a1 a2 a3 a4 b i u l ⟨r', hl, hj'⟩
  have Z := a3 (a1.mono fun j hj => hj.1)
  by_cases hrow : ∃ v < 2, ∃ rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]
  · obtain ⟨v, hv, rev, k, hk⟩ := hrow
    obtain ⟨j, hj⟩ := a1.exists
    obtain ⟨i₁, hi₁, u₁, hu₁, l₁, hl₁, v₁, -, rev₁, k₁, h, -⟩ := P2025.row_form hj hk (.inl ⟨_, _, _, _, rfl⟩)
    simp only [SlotRowQuery.transport.injEq, Prod.mk.injEq, true_and, reduceCtorEq, or_false] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, -⟩, -, -⟩ := h
    have M : Meet1 x.primary z.1 c.key.requests z.2 i u l := by
      rcases (a2 b i u l v rev k hk).1 with ⟨r, hr, h4⟩ | ⟨r, hr, h4⟩
      · cases r with
        | sweep n t u => exact sweep_meets Z a4 hr hu₁ hl hj'
        | _ => cases h4
      · exact slice_meets Z hr h4 hu₁ hl hj'
    exact rule_of X.scale a1 hu₁ hi₁ hl₁ M
  · exact rule_none fun v hv rev k hk => hrow ⟨v, hv, rev, k, hk⟩

end CriticalFK.P2269
#check (CriticalFK.P2269.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2205.Gap2)
#print axioms CriticalFK.P2269.Gap2_of
