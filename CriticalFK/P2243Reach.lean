import CriticalFK.P2243Law
import CriticalFK.P1972
import CriticalFK.P1404Keys
import CriticalFK.P1921Back

/-! P2243, Way B, first half of `Blind`: for a good chart every caller in front of a request has a boundary, so the twin map (`P1972.Twin`) reaches the whole chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2243
open I01 S03 S08 S48 P656 P659 P1404 P1972

variable {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem trace_size {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (h : mosaicTrace x a ≠ []) : 0 < d.disk.filling.1 := by
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  unfold mosaicTrace
  rw [hd, Option.map_some, Option.getD_some, caller_trace_zero (P1647.mosaic_valid hd) h0]

/-- The two roots have a boundary. -/
def Rooty (x : PalmSample) : Prop := ∀ d, (mosaicCaller x [] = some d ∨ mosaicCaller x [0] = some d) → 0 < d.disk.filling.1

theorem prefix_size (hr : Rooty x) : ∀ (a : S12.Address) d, mosaicCaller x a = some d → 0 < d.disk.filling.1 →
    ∀ j, ∃ d', mosaicCaller x (a.take j) = some d' ∧ 0 < d'.disk.filling.1 := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro d hd h j; exact ⟨d, by simpa using hd, h⟩
  | append_singleton l s ih =>
    intro d hd h j
    by_cases hj : (l ++ [s]).length ≤ j
    · exact ⟨d, by rw [List.take_of_length_le hj]; exact hd, h⟩
    have hj' : j ≤ l.length := by simp at hj; omega
    rw [List.take_append_of_le_length hj']
    by_cases h0 : l ++ [s] = [0]
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons a t => simp at h0
      have hc : ∃ c, mosaicCaller x [] = some c := by
        unfold mosaicCaller at hd ⊢
        cases hp : embeddedCut (markedLoop x) with
        | none => rw [hp] at hd; simp at hd
        | some pair => exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, by simpa using hc, hr c (.inl hc)⟩
    · obtain ⟨t, ht⟩ := P1596.child_of (b := l ++ [s]) (by simp) h0
      rw [List.dropLast_concat] at ht
      rw [ht] at hd
      obtain ⟨c, i, e, h1, -, h3, -⟩ := P1596.child_exists hd
      exact ih c h1 (trace_size h1 (by intro h; rw [h] at h3; simp at h3)) j

/-- Every request of a good chart has a caller with a boundary. -/
theorem request_size {c : FiniteChartCode} (hr : Rooty x) (hg : Good c P x m) : ∀ r ∈ mosaicRequests c.key.requests,
    ∃ d, mosaicCaller x r.address = some d ∧ 0 < d.disk.filling.1 := by
  have A := alive_of hg
  have key : ∀ r ∈ mosaicRequests c.key.requests, (∀ a, r ≠ .fresh a) → ∃ d, mosaicCaller x r.address = some d ∧ 0 < d.disk.filling.1 := by
    intro r hrm hf
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrm
    have hv := A.valid i r hi
    by_cases hc : P873.IsCentral r
    · obtain ⟨t, u, rfl⟩ := hc
      have hb : ∃ c, mosaicCaller x [] = some c := by
        unfold mosaicCaller
        rw [(P1920.tapes_match P505.ring_law x hg.2.2).choose_spec.1]
        exact ⟨_, rfl⟩
      obtain ⟨d, hd⟩ := hb
      exact ⟨d, hd, hr d (.inl hd)⟩
    obtain ⟨d, hd⟩ := P865.caller_of hv hc
    refine ⟨d, hd, ?_⟩
    by_cases ht : mosaicTrace x r.address = []
    swap
    · exact trace_size hd ht
    obtain ⟨-, -, -, h3⟩ := hv
    rw [P865.request_eq] at h3
    cases r with
    | fresh a => exact absurd rfl (hf a)
    | central t u => exact absurd ⟨t, u, rfl⟩ hc
    | terminal a t =>
      obtain ⟨z, hz, hp⟩ := A.alive i a t hi
      have hz : mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z := hz
      by_contra h0
      generalize requestStep x P (mosaicRequests c.key.requests) m a t = l at hz
      have hd : mosaicCaller x a = some d := hd
      unfold mosaicState at hz
      rw [hd] at hz
      by_cases hl : l = 0
      · simp only [hl, ite_true, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hz
        rw [← hz] at hp; exact h0 hp
      · simp only [hl, ite_false, Option.bind_eq_bind, Option.bind_some,
          caller_trace_zero (P1647.mosaic_valid hd) (by omega)] at hz
        simp at hz
    | sweep a t u =>
      obtain ⟨e, he, -⟩ := A.live i _ hi rfl
      have ht : mosaicTrace x a = [] := ht
      simp [readMosaicPiece, MosaicRequest.address, ht] at he
    | bridge a κ =>
      have ht : mosaicTrace x a = [] := ht
      have h3 : 0 < κ ∧ (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.bridge a κ)).events.length = 1 := h3
      have := h3.2
      simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices, ht] at this
    | face a κ =>
      have ht : mosaicTrace x a = [] := ht
      have h3 : 0 < κ ∧ (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.face a κ)).events.length = 1 := h3
      have := h3.2
      simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices, ht] at this
    | chunk a κ t u =>
      have ht : mosaicTrace x a = [] := ht
      obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := h3
      simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices, ht] at h9
  intro r hrm
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrm
    obtain ⟨-, -, -, -, -, -, -, -, r', h1, h2, h3, -⟩ := A.valid i _ hi
    obtain ⟨d, hd, h⟩ := key r' h1 fun b hb => h3 (by rw [hb] at h2 ⊢; exact congrArg _ h2)
    rw [h2] at hd
    exact ⟨d, hd, h⟩
  · exact key r hrm fun a h => hf ⟨a, h⟩

theorem rooty_of (hb : x.2.2.2 = false) (hs : ∀ s, 0 < (codeDisk (readCode x) s).1) : Rooty x := by
  obtain ⟨D, hD, hf, -⟩ := P1920.tapes_match P505.ring_law x hb
  intro d hd
  unfold mosaicCaller at hd
  rw [hD] at hd
  rcases hd with hd | hd
  · obtain rfl := Option.some.inj hd
    exact (congrArg Sigma.fst (hf false).1).symm ▸ hs false
  · obtain rfl := Option.some.inj hd
    exact (congrArg Sigma.fst (hf true).1).symm ▸ hs true

theorem swap_twin (h : Swap x y) : Nonempty (Twin x y) :=
  twin_exists h.bit.1 h.bit.2 h.disks h.runs h.size (P1920.tapes_match P505.ring_law x h.bit.1)
    (h.tapes ▸ P1920.tapes_match P505.ring_law y h.bit.2)

theorem Reach.of_good {c : FiniteChartCode} (T : Twin x y) (hr : Rooty x) (hg : Good c P x m) : Reach T c.key.requests := by
  intro r hrm j
  obtain ⟨d, hd, h⟩ := request_size hr hg r hrm
  obtain ⟨d', hd', h'⟩ := prefix_size hr _ d hd h j
  have hc := T.code (r.address.take j)
  rw [hd'] at hc
  cases he : mosaicCaller y (r.address.take j) with
  | none => rw [he] at hc; cases hc
  | some e =>
    rw [he] at hc
    cases hc with
    | some hc => exact ⟨d', e, hd', he, hc, h'⟩

end CriticalFK.P2243
