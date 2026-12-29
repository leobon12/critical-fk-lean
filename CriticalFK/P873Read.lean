import CriticalFK.P873Block

/-! P873: what the requests of the explicit schedule of one caller read: a sweep between two cuts,
a part of one designated jump, or the final terminal. Serves the pieces `Gap3` and `Gap5`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

/-- `r` is a sweep from the end of the cut number `m - 1` to the cut number `m`. -/
def ReadsSweep (x : PalmSample) (P : ℝ) (Q : MosaicRequests) (M : MosaicMarks) (n : S12.Address)
    (b e : ℕ → ℕ) (m : ℕ) (r : MosaicRequest) : Prop :=
  ∃ t v, r = .sweep n t v ∧ ValidTime x P Q M n t ∧ ValidTime x P Q M n v ∧
    requestStep x P Q M n t = e m ∧ requestStep x P Q M n v = b (m + 1)

theorem designated_jump {x : PalmSample} {P : ℝ} {Q : MosaicRequests} {u : Seeds} {L : List ℕ}
    {n : S12.Address} {κ : ℚ} {D : ℕ} {f : Bool} {i ρ : ℕ} {r : MosaicRequest}
    {θ : ℕ → ℕ} (hr : r ∈ jumpAt θ n κ D f) (hQ : Q[i]? = some r) (hL : L[i]? = some ρ) :
    designatedStep x P Q (u, L) n i = (mosaicJumpIndices x n P κ f)[ρ]? := by
  rcases mem_jumpAt hr with ⟨rfl, k, -, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [designatedStep, hQ, hL]

/-- Number of requests which belong to one cut: a sweep, and the jump. -/
def cutSize (D : ℕ) : Cut → ℕ
  | .time _ _ => 1
  | .jump f _ => 1 + if f then D else 1

/-- Place of the sweep before the cut number `k`. -/
def off (D : ℕ) : List Cut → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | c :: cs, k + 1 => cutSize D c + off D cs k

theorem off_succ {D : ℕ} : ∀ {cs : List Cut} {k : ℕ} {c : Cut}, cs[k]? = some c →
    off D cs (k + 1) = off D cs k + cutSize D c
  | [], k, c, h => by simp at h
  | c' :: cs, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [off, h]
  | c' :: cs, k + 1, c, h => by
    rw [List.getElem?_cons_succ] at h
    rw [off, off_succ h, off]
    omega

theorem off_mono {D : ℕ} : ∀ (cs : List Cut) {k l : ℕ}, k ≤ l → off D cs k ≤ off D cs l
  | _, 0, _, _ => by simp [off]
  | [], k + 1, l, _ => by simp [off]
  | c :: cs, k + 1, 0, h => by omega
  | c :: cs, k + 1, l + 1, h => by
    have := off_mono (D := D) cs (Nat.le_of_succ_le_succ h)
    simp only [off]
    omega

theorem schedule_length {g n κ D} : ∀ (cs : List Cut) (prev o m),
    (schedule g n κ D prev o m cs).length = off D cs cs.length + 1
  | [], prev, o, m => rfl
  | .time lo hi :: cs, prev, o, m => by
    simp only [schedule, List.length_cons, schedule_length cs, off, cutSize]; omega
  | .jump f r :: cs, prev, o, m => by
    simp only [schedule, List.length_cons, List.length_append, schedule_length cs, off, cutSize,
      jumpAt_length]; omega

theorem schedule_read (g : ℕ → ℕ → ℕ) {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ : ℚ} {D : ℕ} (hD : 0 < D)
    {u : Seeds} (hu : InteriorSeeds u) (hs : mosaicTrace x n = requestTrace x a)
    {Q : MosaicRequests} {L : List ℕ} {b e : ℕ → ℕ} :
    ∀ (cs : List Cut) (pre : MosaicRequests) (preL : List ℕ) (prev : MosaicTime) (m : ℕ),
      Q = pre ++ schedule g n κ D prev pre.length m cs → L = preL ++ ranks D cs →
      preL.length = pre.length → requestStep x P Q (u, L) n prev = e m →
      ValidTime x P Q (u, L) n prev →
      (∀ (k : ℕ) (c : Cut), cs[k]? = some c → c.steps x a P κ (pull (g 0) u) (m + k) = some (b (m + k + 1), e (m + k + 1)) ∧
        ∀ lo hi, c = .time lo hi → 0 ≤ lo ∧ lo < hi) →
      ∀ (i : ℕ) (r : MosaicRequest), pre.length ≤ i → Q[i]? = some r →
        (∃ k, i = pre.length + off D cs k ∧ k < cs.length ∧
          ReadsSweep x P Q (u, L) n b e (m + k) r) ∨
        (∃ (k : ℕ) (f : Bool) (ρ j : ℕ), i = pre.length + off D cs k + 1 + j ∧
          cs[k]? = some (.jump f ρ) ∧ (jumpAt (g (m + k + 1)) n κ D f)[j]? = some r ∧ L[i]? = some ρ) ∨
        ∃ t, i = pre.length + off D cs cs.length ∧ (cs = [] → t = prev) ∧ r = .terminal n t ∧ ValidTime x P Q (u, L) n t ∧
          requestStep x P Q (u, L) n t = e (m + cs.length) := by
  intro cs
  induction cs with
  | nil =>
    intro pre preL prev m hQ hL hl hp hv _ i r hi hr
    rw [hQ, List.getElem?_append_right hi] at hr
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk, Nat.add_sub_cancel_left] at hr
    rcases k with - | k
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at hr
      exact Or.inr (Or.inr ⟨prev, by simp [hk, off], fun _ => rfl, hr.symm, hv, by simpa using hp⟩)
    · simp [schedule] at hr
  | cons c cs ih =>
    intro pre preL prev m hQ hL hl hp hv hc i r hi hr
    have hc0 := hc 0 c rfl
    have hc' : ∀ k c', cs[k]? = some c' → c'.steps x a P κ (pull (g 0) u) (m + 1 + k) =
        some (b (m + 1 + k + 1), e (m + 1 + k + 1)) ∧
          ∀ lo hi, c' = .time lo hi → 0 ≤ lo ∧ lo < hi := by
      intro k c' hk
      have := hc (k + 1) c' (by simpa using hk)
      rwa [show m + (k + 1) = m + 1 + k by omega] at this
    rw [Nat.add_zero] at hc0
    cases c with
    | time lo hi' =>
      obtain ⟨h1, h2⟩ := hc0
      obtain ⟨h0, hlt⟩ := h2 lo hi' rfl
      simp only [P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at h1
      have hnext : requestStep x P Q (u, L) n (.mark lo hi' (g 0 m)) = e (m + 1) := h1.2
      have hnextb : requestStep x P Q (u, L) n (.mark lo hi' (g 0 m)) = b (m + 1) := h1.1
      have hval : ValidTime x P Q (u, L) n (.mark lo hi' (g 0 m)) := by
        refine ⟨?_, by simp, by simp⟩
        obtain ⟨u0, u1⟩ := hu (g 0 m)
        have hd : (0:ℝ) < (hi':ℝ) - lo := by
          have : (lo:ℝ) < hi' := by exact_mod_cast hlt
          linarith
        refine ⟨by exact_mod_cast h0, hlt, ?_, ?_⟩
        · change (lo:ℝ) < (lo:ℝ) + ((hi':ℝ) - lo) * u (4, [], g 0 m)
          nlinarith
        · change (lo:ℝ) + ((hi':ℝ) - lo) * u (4, [], g 0 m) < hi'
          nlinarith
      rcases Nat.eq_or_lt_of_le hi with rfl | hi1
      · rw [hQ, List.getElem?_append_right le_rfl, Nat.sub_self] at hr
        simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at hr
        exact Or.inl ⟨0, by simp [off], by simp, _, _, hr.symm, hv, hval, hp, hnextb⟩
      · have H := ih (pre ++ [.sweep n prev (.mark lo hi' (g 0 m))]) (preL ++ [0]) (.mark lo hi' (g 0 m)) (m + 1)
          (by rw [hQ]; simp [schedule]) (by rw [hL]; simp [ranks]) (by simp [hl]) hnext hval hc' i r
          (by simpa using hi1) hr
        rcases H with ⟨k, H0, hk, H⟩ | ⟨k, f, ρ, j, H0, hk, H⟩ | ⟨t, H0, -, H1, H2, H3⟩
        · refine Or.inl ⟨k + 1, by rw [H0]; simp [off, cutSize]; omega, by simpa using hk, ?_⟩
          rwa [show m + (k + 1) = m + 1 + k by omega]
        · exact Or.inr (Or.inl ⟨k + 1, f, ρ, j, by rw [H0]; simp [off, cutSize]; omega,
            by simpa using hk, by rwa [show m + (k + 1) = m + 1 + k by omega]⟩)
        · refine Or.inr (Or.inr ⟨t, by rw [H0]; simp [off, cutSize]; omega, by simp, H1, H2, ?_⟩)
          rw [H3, List.length_cons]
          congr 1
          omega
    | jump f ρ =>
      obtain ⟨h1, -⟩ := hc0
      simp only [P872.Cut.steps, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨l, hl0, hlb, hle⟩ := h1
      set J := jumpAt (g (m + 1)) n κ D f with hJ
      set S := schedule g n κ D (.afterJump (pre.length + 1)) (pre.length + 1 + J.length) (m + 1) cs
        with hS
      have hQ' : Q = (pre ++ [.sweep n prev (.beforeJump (pre.length + 1))]) ++ (J ++ S) := by
        rw [hQ]; simp [schedule, hJ, hS]
      have hJl : J.length = if f then D else 1 := jumpAt_length _ n κ D f
      have hJ0 : 0 < J.length := by rw [hJl]; split_ifs <;> omega
      have hL' : L = (preL ++ [0]) ++ (List.replicate J.length ρ ++ ranks D cs) := by
        rw [hL, hJl]; simp [ranks]
      -- the ranks of the requests of this jump
      have hrank : ∀ k, k < J.length → L[pre.length + 1 + k]? = some ρ := by
        intro k hk
        rw [hL', List.getElem?_append_right (by simp [hl])]
        have : pre.length + 1 + k - (preL ++ [0]).length = k := by simp [hl]
        rw [this, List.getElem?_append_left (by simpa using hk), List.getElem?_replicate]
        simp [hk]
      have hreq : ∀ k, k < J.length → Q[pre.length + 1 + k]? = J[k]? := by
        intro k hk
        rw [hQ', List.getElem?_append_right (by simp)]
        have : pre.length + 1 + k - (pre ++ [MosaicRequest.sweep n prev
            (.beforeJump (pre.length + 1))]).length = k := by simp
        rw [this, List.getElem?_append_left hk]
      have hdes : designatedStep x P Q (u, L) n (pre.length + 1) = some l := by
        have h3 := hreq 0 hJ0
        rw [Nat.add_zero, List.getElem?_eq_getElem hJ0] at h3
        rw [designated_jump (List.getElem_mem hJ0) h3 (by simpa using hrank 0 hJ0), ← hl0]
        unfold mosaicJumpIndices jumpIndices
        rw [hs]
      have hvb : ValidTime x P Q (u, L) n (.beforeJump (pre.length + 1)) := by
        refine ⟨trivial, by simp, ?_⟩
        rintro i (h | h) <;> simp only [MosaicTime.beforeJump.injEq, reduceCtorEq] at h
        subst h
        rw [hdes]; rfl
      have hva : ValidTime x P Q (u, L) n (.afterJump (pre.length + 1)) := by
        refine ⟨trivial, by simp, ?_⟩
        rintro i (h | h) <;> simp only [MosaicTime.afterJump.injEq, reduceCtorEq] at h
        subst h
        rw [hdes]; rfl
      have hsb : requestStep x P Q (u, L) n (.beforeJump (pre.length + 1)) = b (m + 1) := by
        simp [requestStep, hdes, hlb]
      have hsa : requestStep x P Q (u, L) n (.afterJump (pre.length + 1)) = e (m + 1) := by
        simp [requestStep, hdes, hle]
      rcases Nat.eq_or_lt_of_le hi with rfl | hi1
      · rw [hQ, List.getElem?_append_right le_rfl, Nat.sub_self] at hr
        simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at hr
        exact Or.inl ⟨0, by simp [off], by simp, _, _, hr.symm, hv, hvb, hp, hsb⟩
      rcases Nat.lt_or_ge i (pre.length + 1 + J.length) with hi2 | hi2
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show pre.length + 1 ≤ i by omega)
        have hk : k < J.length := by omega
        rw [hreq k hk] at hr
        exact Or.inr (Or.inl ⟨0, f, ρ, k, by simp [off], rfl, hr, hrank k hk⟩)
      · have hlen : (pre ++ [MosaicRequest.sweep n prev (.beforeJump (pre.length + 1))] ++ J).length =
            pre.length + 1 + J.length := by simp; omega
        have H := ih (pre ++ [.sweep n prev (.beforeJump (pre.length + 1))] ++ J)
          (preL ++ [0] ++ List.replicate J.length ρ) (.afterJump (pre.length + 1)) (m + 1)
          (by rw [hlen, hQ']; simp [hS]) (by rw [hL']; simp) (by simp [hl]) hsa hva hc' i r
          (by rw [hlen]; exact hi2) hr
        rcases H with ⟨k, H0, hk, H⟩ | ⟨k, f, ρ, j, H0, hk, H⟩ | ⟨t, H0, -, H1, H2, H3⟩
        · refine Or.inl ⟨k + 1, by rw [H0, hlen, hJl]; simp only [off, cutSize]; omega, by simpa using hk, ?_⟩
          rwa [show m + (k + 1) = m + 1 + k by omega]
        · exact Or.inr (Or.inl ⟨k + 1, f, ρ, j, by rw [H0, hlen, hJl]; simp only [off, cutSize]; omega,
            by simpa using hk, by rwa [show m + (k + 1) = m + 1 + k by omega]⟩)
        · refine Or.inr (Or.inr ⟨t, by rw [H0, hlen, hJl]; simp only [off, cutSize, List.length_cons]; omega, by simp, H1, H2, ?_⟩)
          rw [H3, List.length_cons]
          congr 1
          omega

section
variable {g : ℕ → ℕ → ℕ} {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ : ℚ} {D : ℕ} (hD : 0 < D)
  {u : Seeds} (hu : InteriorSeeds u) (hs : mosaicTrace x n = requestTrace x a) {cuts : List Cut}
  (ht : ∀ c ∈ cuts, ∀ lo hi, c = Cut.time lo hi → 0 ≤ lo ∧ lo < hi) {b e : ℕ → ℕ} (h0 : e 0 = 0)
  (hc : ∀ (m : ℕ) (c : Cut), cuts[m]? = some c → c.steps x a P κ (pull (g 0) u) m = some (b (m + 1), e (m + 1)))
include hD hu hs ht h0 hc

/-- **The three kinds of requests of `keyedBlock`, with their places.** -/
theorem keyed_at {i : ℕ} {r : MosaicRequest} (hr : (keyedBlock g n κ D cuts).q[i]? = some r) :
    let Q := (keyedBlock g n κ D cuts).q
    let L := (keyedBlock g n κ D cuts).l
    (∃ m, i = off D cuts m ∧ m < cuts.length ∧ ReadsSweep x P Q (u, L) n b e m r) ∨
    (∃ (m : ℕ) (f : Bool) (ρ j : ℕ), i = off D cuts m + 1 + j ∧ cuts[m]? = some (.jump f ρ) ∧
      (jumpAt (g (m + 1)) n κ D f)[j]? = some r ∧ L[i]? = some ρ) ∨
    ∃ t, i = off D cuts cuts.length ∧ (cuts = [] → t = .start) ∧ r = .terminal n t ∧
      ValidTime x P Q (u, L) n t ∧ requestStep x P Q (u, L) n t = e cuts.length := by
  intro Q L
  have H := schedule_read g (b := b) (e := e) hD hu hs (Q := Q) (L := L) cuts [] [] .start 0 rfl rfl rfl
    (by simp [requestStep, h0]) ⟨trivial, by simp, by simp⟩
    (fun k c hk => by
      rw [Nat.zero_add]
      exact ⟨hc k c hk, ht c (List.mem_of_getElem? hk)⟩) i r (Nat.zero_le _) hr
  simpa only [Nat.zero_add, List.length_nil] using H

/-- The three kinds of requests of `keyedBlock`. -/
theorem keyed_read {i : ℕ} {r : MosaicRequest} (hr : (keyedBlock g n κ D cuts).q[i]? = some r) :
    let Q := (keyedBlock g n κ D cuts).q
    let L := (keyedBlock g n κ D cuts).l
    (∃ m, m < cuts.length ∧ ReadsSweep x P Q (u, L) n b e m r) ∨
    (∃ (m : ℕ) (f : Bool) (ρ : ℕ), cuts[m]? = some (.jump f ρ) ∧ r ∈ jumpAt (g (m + 1)) n κ D f ∧
      L[i]? = some ρ) ∨
    ∃ t, r = .terminal n t ∧ ValidTime x P Q (u, L) n t ∧
      requestStep x P Q (u, L) n t = e cuts.length := by
  rcases keyed_at hD hu hs ht h0 hc hr with
    ⟨m, -, h⟩ | ⟨m, f, ρ, j, -, h1, h2, h3⟩ | ⟨t, -, -, h⟩
  · exact Or.inl ⟨m, h⟩
  · exact Or.inr (Or.inl ⟨m, f, ρ, h1, List.mem_of_getElem? h2, h3⟩)
  · exact Or.inr (Or.inr ⟨t, h⟩)
end

/-- The three kinds of requests of `chartBlock`. -/
theorem chartBlock_read {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ : ℚ} {D : ℕ} (hD : 0 < D)
    {u : Seeds} (hu : InteriorSeeds u) (hs : mosaicTrace x n = requestTrace x a) {cuts : List Cut}
    (ht : ∀ c ∈ cuts, ∀ lo hi, c = Cut.time lo hi → 0 ≤ lo ∧ lo < hi) {b e : ℕ → ℕ} (h0 : e 0 = 0)
    (hc : ∀ (m : ℕ) (c : Cut), cuts[m]? = some c → c.steps x a P κ u m = some (b (m + 1), e (m + 1)))
    {i : ℕ} {r : MosaicRequest} (hr : (chartBlock n κ D cuts).q[i]? = some r) :
    let Q := (chartBlock n κ D cuts).q
    let L := (chartBlock n κ D cuts).l
    (∃ m, m < cuts.length ∧ ReadsSweep x P Q (u, L) n b e m r) ∨
    (∃ (m : ℕ) (f : Bool) (ρ : ℕ), cuts[m]? = some (.jump f ρ) ∧ r ∈ jumpRequests n κ D f ∧
      L[i]? = some ρ) ∨
    ∃ t, r = .terminal n t ∧ ValidTime x P Q (u, L) n t ∧
      requestStep x P Q (u, L) n t = e cuts.length := by
  have H := keyed_read (g := fun _ i => i) hD hu hs ht h0 hc hr
  simp only [jumpAt_plain] at H
  exact H

end CriticalFK.P873
