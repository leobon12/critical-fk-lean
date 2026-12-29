import CriticalFK.P1189Sizes
import CriticalFK.P1189Words
import CriticalFK.P1117Final
import CriticalFK.P1311Coords
import CriticalFK.I01StatementsActualDensity

/-! P1189: the discrepancies of a raw key are balances of slices of rings; a key is typical if no ring word is loud and the
rings of the requested callers are not too long. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1189
open I01

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- All chunk discrepancies of a key are the observed ones (inside `P1117.completion_fiber`). -/
theorem key_discrepancy (hc : c.Separable) (hx : c.Realized x P m) (j : Fin c.key.schema.chunks) :
    keyDiscrepancy c (rawChartKey c x P m) j = (chartCoordinates c.key x P m).e j := by
  simp only [keyDiscrepancy, rawChartKey, P1117.local_discrepancy hx]
  by_cases hj : c.chunkRetained j
  · obtain ⟨a, ha⟩ := id hj
    rw [P1117.mem_chunks] at ha
    rw [ite_eq_left hj, zero_add, Finset.sum_eq_single a, ite_eq_left ha]
    · intro a' _ hne
      exact ite_eq_right fun ha' => hne (P1117.chunk_owner hc ha' ha)
    · simp
  · rw [ite_eq_right hj, Finset.sum_eq_zero, add_zero]
    intro a _
    exact ite_eq_right fun ha => hj ⟨a, (P1117.mem_chunks a j).mpr ha⟩

/-- The sample is quiet up to `D`: slices of the central ring and of all rings of the requested callers. -/
structure Quiet (q : MosaicRequests) (D : ℝ) (x : PalmSample) : Prop where
  pos : 0 ≤ D
  central : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue x → |(P1311.centralCount x lo hi : ℝ) - 2 * ((hi : ℝ) - lo)| ≤ D
  face : ∀ r ∈ q, ∀ e ∈ mosaicTrace x r.address, ∀ side runs, e.step = .face side runs →
    ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ D

theorem jump_mem {a : S12.Address} {ε : ℚ} {f : Bool} {r i : ℕ} {e} (h : mosaicJump x a P ε f r = some (i, e)) :
    e ∈ mosaicTrace x a := by
  obtain ⟨i', -, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  cases h4
  exact List.mem_of_getElem? h3

theorem chunk_quiet {q : MosaicRequests} {D : ℝ} (hq : Quiet q D x) {n : ℕ} {r : MosaicRequest} (hr : r ∈ q)
    (hc : r.isChunk = true) (hv : (readMosaicPiece x P q m n r).Valid P q m) :
    |((readMosaicPiece x P q m n r).innerCount : ℝ) - (readMosaicPiece x P q m n r).outerCount| ≤ D := by
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    obtain ⟨-, -, -, -, -, -, -, -, -, h2, h3⟩ := hv
    set p := readMosaicPiece x P q m n (.central t u)
    have h4 := hq.central p.outerStart p.outerStop h2.le h3
    have e1 : p.innerCount = P1311.centralCount x p.outerStart p.outerStop - p.outerCount := rfl
    have e2 : (p.outerCount : ℝ) = (p.outerStop : ℝ) - p.outerStart := Nat.cast_sub h2.le
    rw [e1]
    rw [← e2] at h4
    generalize P1311.centralCount x p.outerStart p.outerStop = N at h4 ⊢
    rcases le_total p.outerCount N with h | h
    · rw [Nat.cast_sub h]
      calc _ = |(N : ℝ) - 2 * p.outerCount| := by congr 1; ring
        _ ≤ D := h4
    · have h' : (N : ℝ) ≤ p.outerCount := by exact_mod_cast h
      have h0 : (0 : ℝ) ≤ p.outerCount := Nat.cast_nonneg _
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h0]
      rw [abs_of_nonpos (by linarith)] at h4
      linarith
  | face b ε =>
    cases hj : mosaicJump x b P ε true (m.2[n]?.getD 0) with
    | none => simpa [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.outerCount, MosaicPiece.innerCount] using hq.pos
    | some ie =>
      obtain ⟨i, e⟩ := ie
      cases hs : e.step with
      | bridge s k =>
        simpa [readMosaicPiece, MosaicRequest.address, hj, hs, MosaicPiece.outerCount, MosaicPiece.innerCount] using hq.pos
      | face s v =>
        have h := hq.face _ hr e (jump_mem hj) s v hs 0 v.length (Nat.zero_le _) le_rfl
        simpa [readMosaicPiece, MosaicRequest.address, hj, hs, MosaicPiece.outerCount, MosaicPiece.innerCount] using h
  | chunk b ε t u =>
    replace hv := hv.2.2.2
    rw [P562.readMosaicPiece_request] at hv
    obtain ⟨-, -, -, -, -, -, -, h5, -, e', he', s, v, h6, h7⟩ := hv
    cases hj : mosaicJump x b P ε true (m.2[n]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at he'
    | some ie =>
      obtain ⟨i, e⟩ := ie
      simp only [readMosaicPiece, MosaicRequest.address, hj, List.mem_singleton] at he' h5 h7
      subst he'
      simp only [h6] at h5 h7
      have h := hq.face _ hr e' (jump_mem hj) s v h6 _ _ h5.le h7
      rw [← Nat.cast_sub h5.le] at h
      simpa [readMosaicPiece, MosaicRequest.address, hj, h6, MosaicPiece.outerCount, MosaicPiece.innerCount] using h

theorem typical_of_quiet (hc : c.Separable) (hx : c.Realized x P m)
    (hq : Quiet (mosaicRequests c.key.requests) (P ^ (3/4 : ℝ)) x) : KeyTypical c P (rawChartKey c x P m) := by
  constructor
  · intro j
    rw [key_discrepancy hc hx]
    obtain ⟨p, hp⟩ := P1117.chunk_exists (x := x) (P := P) (m := m) c.key.requests j
    obtain ⟨hm, hr⟩ := P1117.chunk_mem hp
    have hv := hx.1.2.1 p hm
    obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.mp hm
    have h3 : (chartCoordinates c.key x P m).e j =
        ((readMosaicPiece x P (mosaicRequests c.key.requests) m i r).innerCount : ℤ) -
          (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerCount := by
      change ((Option.map _ _).getD 0 : ℤ) - ((Option.map _ _).getD 0 : ℤ) = _
      rw [hp]
      rfl
    rw [h3]
    push_cast
    exact chunk_quiet hq (List.fst_mem_of_mem_zipIdx hri) (by simpa only [P562.readMosaicPiece_request] using hr) hv
  · intro b i q s runs hs
    have hmem : ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[q]) ∈
        actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i] := List.getElem_mem _
    have hs' : ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[q]).2.1 = F14.Step.face s runs := hs
    generalize (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[q] = y at hmem hs'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[i] with
    | none => rw [hp] at he; simp at he
    | some p =>
      rw [hp] at he
      obtain ⟨hm, hr⟩ := P1117.sweep_mem hp
      obtain ⟨⟨r, n⟩, hri, rfl⟩ := List.mem_map.mp hm
      have hr' : r.isSweep = true := by simpa only [P562.readMosaicPiece_request] using hr
      cases r with
      | sweep a t u =>
        have he' : e ∈ mosaicTrace x a := List.mem_of_mem_drop (List.mem_of_mem_take he)
        have h := hq.face _ (List.fst_mem_of_mem_zipIdx hri) e he' s runs hs' 0 runs.length (Nat.zero_le _) le_rfl
        simpa using h
      | _ => simp [MosaicRequest.isSweep] at hr'

/-- Quiet samples: no loud word, a central ring of at most `B` triangles, and steps of size at most `B/2` at the
requested callers. -/
theorem quiet_of {q : MosaicRequests} {L B D : ℝ} (hL : 0 < L) (hx : x.2.2.2 = false) (hM : ¬ MapLoud L x.2.1.1.1)
    (hB : (palmBlue x : ℝ) + palmRed x ≤ B)
    (hs : ∀ r ∈ q, ∀ e ∈ mosaicTrace x r.address, 2 * (stepSize e.step : ℝ) ≤ B) (hD : 2 * (L * √B) ≤ D) : Quiet q D x := by
  have h0 : 0 ≤ L * √B := by positivity
  refine ⟨by linarith, fun lo hi h1 h2 => ?_, fun r hr e he side runs hst lo hi h1 h2 => ?_⟩
  · refine (central_quiet hx hM h1 h2).le.trans (le_trans ?_ hD)
    have : √((palmBlue x + palmRed x : ℕ) : ℝ) ≤ √B := Real.sqrt_le_sqrt (by push_cast; exact hB)
    gcongr
  · obtain ⟨z, hz, hz'⟩ := mosaic_event hx he
    refine (face_quiet hL hM hz hz' hst h1 h2).le.trans (le_trans ?_ hD)
    have h3 := hs r hr e he
    rw [hst] at h3
    have h4 : ((runs.length + runs.sum : ℕ) : ℝ) ≤ B := by
      refine le_trans ?_ h3
      simp only [stepSize]
      have h5 : runs.length + runs.sum ≤ 2 * max runs.length runs.sum := by omega
      exact_mod_cast h5
    have : √((runs.length + runs.sum : ℕ) : ℝ) ≤ √B := Real.sqrt_le_sqrt h4
    have h6 : L * √((runs.length + runs.sum : ℕ) : ℝ) ≤ L * √B := by gcongr
    linarith

end CriticalFK.P1189
