import CriticalFK.P580Read
import CriticalFK.P580Ring

/-! P580: the helper block and the ring chunks of the buffered record (pp. 185--187). -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 F14 S19 S20

theorem path_zero (q : HelperRun) (tail : List S08.RawMove) (a : Fin 2) : q.path tail 0 a = 0 := by
  unfold HelperRun.path; simp

section Block
variable {e : PassageCase} {D : ℚ} {j : ℕ} (he : e.regime = reg D j) {r P M : ℝ} {q : Charge}
  (hS : Shape j (2*D) M (fun b => b.forward = true) (q.run.path q.tail) 0 r P)
include he hS

theorem helper_osc (hr : 0 < r) (hP : 0 < P) (hD : 0 < D) :
    (((Finset.range (helperInner e r + 1)).sup fun i =>
        (Finset.univ : Finset (Fin 2)).sup fun a => (q.run.path q.tail i a).natAbs : ℕ) : ℝ) <
      (e.regime.v : ℝ)/5 * P ∧ ∀ a, |(q.run.path q.tail (helperInner e r) a : ℝ)| < 2*D/21000 * P := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hDP : 0 < D*P := mul_pos hD' hP
  have hv : (e.regime.v : ℝ) = D/21 := by rw [he]; simp only [reg]; push_cast; rfl
  have key : ∀ i : ℕ, i ≤ helperInner e r → ∀ a, |(q.run.path q.tail i a : ℝ)| < 2*D/21000 * P := by
    intro i hi a
    have h1 : |(i:ℤ)| ≤ ⌈windowInner j * r⌉ := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      rw [helperInner_eq he] at hi
      have h2 := (Nat.floor_le (mul_nonneg (inner_pos j).le hr.le)).trans (Int.le_ceil _)
      have h3 : (i:ℝ) ≤ ⌊windowInner j * r⌋₊ := by exact_mod_cast hi
      exact_mod_cast h3.trans h2
    have h2 := hS.1 i h1 a
    rwa [zero_add, path_zero, sub_zero] at h2
  refine ⟨sup_lt _ _ (by rw [hv]; positivity) fun i hi => sup_lt _ _ (by rw [hv]; positivity) fun a _ => ?_,
    key _ le_rfl⟩
  rw [natAbs_real, hv]
  refine (key i (by simpa [Nat.lt_succ_iff] using hi) a).trans ?_
  nlinarith

/-- The helper clause of a regular record. -/
theorem helper_clause (hr : 0 < r) (hP : 0 < P) (hD : 0 < D) (hD1 : D ≤ 1) (hM : M + 1 ≤ e.bound)
    {w : PassageView} (hh : e.hasHelper = true) (hw : w.charge = some q)
    (hl : helperOuterCut e r ≤ q.run.trace.steps.length)
    (h0 : |(q.anchorDistance w.trace (w.label e + if e.kind = .positive then (seamNear e P : ℤ)
      else -(seamNear e P : ℤ)) true : ℝ) - seamNear e P| ≤ D/21000 * P)
    (h1 : |(q.anchorDistance w.trace (w.label e - if e.kind = .positive then (seamNear e P : ℤ)
      else -(seamNear e P : ℤ)) false : ℝ) - seamNear e P| ≤ D/21000 * P) :
    ∃ B, (passageRecord e r P w).helper = some B ∧ B.first = helperInner e r ∧
      B.moves.length = helperOuterCut e r - helperInner e r ∧
      (∀ a, |((passageRecord e r P w).helperOffsets a : ℝ) - seamNear e P| < (e.regime.v : ℝ)/200 * P) ∧
      ∀ a, (∀ i ≤ B.moves.length,
          |(((passageRecord e r P w).helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ)| <
            (e.bound : ℝ) * P) ∧
        ∃ i ≤ B.moves.length,
          (((passageRecord e r P w).helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ) <
            -10 * (e.regime.D : ℝ) * P := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hD1' : (D:ℝ) ≤ 1 := by exact_mod_cast hD1
  have hDP : 0 < D*P := mul_pos hD' hP
  have hv : (e.regime.v : ℝ) = D/21 := by rw [he]; simp only [reg]; push_cast; rfl
  have hio : helperInner e r ≤ helperOuterCut e r := by
    rw [helperInner_eq he, helperOuter_eq he]; exact inner_le_outer hr j
  have hlen : helperInner e r + (helperOuterCut e r - helperInner e r) ≤ q.run.trace.steps.length := by omega
  obtain ⟨d,hd⟩ : ∃ d : Fin 2 → ℕ, d = fun a => q.anchorDistance w.trace (w.label e + if a = 0 then
    (if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)) else
      -(if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ))) (decide (a = 0)) := ⟨_,rfl⟩
  have hd' : ∀ a, |(d a : ℝ) - seamNear e P| ≤ D/21000 * P := by
    intro a
    rw [hd]
    fin_cases a
    · simpa using h0
    · simpa [sub_eq_add_neg] using h1
  have hoff : ∀ a, (passageRecord e r P w).helperOffsets a = q.run.path q.tail (helperInner e r) a + d a := by
    intro a
    simp only [passageRecord, hh, ite_true, hw, Option.map_some, Option.getD_some, hd]
  have hosc := (helper_osc he hS hr hP hD).2
  have hB : (passageRecord e r P w).helper = some (q.run.trace.block (helperInner e r)
      (helperOuterCut e r - helperInner e r) (helperInner e r)) := by
    simp only [passageRecord, hh, ite_true, hw, Option.map_some]
  have hval : ∀ a, ∀ i ≤ helperOuterCut e r - helperInner e r,
      (((passageRecord e r P w).helperOffsets a - seamNear e P + movesSum ((q.run.trace.block (helperInner e r)
      (helperOuterCut e r - helperInner e r) (helperInner e r)).moves.take i) a : ℤ) : ℝ) =
        incr (q.run.path q.tail) 0 ⟨a,true⟩ (helperInner e r + i) + ((d a : ℝ) - seamNear e P) := by
    intro a i hi
    rw [hoff, movesSum_take _ hi, ← run_path q.run q.tail (by omega), ← run_path q.run q.tail (by omega)]
    unfold incr
    simp only [directionSign, ite_true, one_mul, zero_add, path_zero, sub_zero]
    push_cast; ring
  refine ⟨_,hB,rfl,block_length _ hlen _,fun a => ?_,fun a => ⟨fun i hi => ?_,?_⟩⟩
  · rw [hoff, hv]
    have h2 := abs_lt.1 (hosc a)
    have h3 := abs_le.1 (hd' a)
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith
  · rw [block_length _ hlen] at hi
    rw [hval a i hi]
    have h2 := abs_lt.1 (hS.2.1 ⟨a,true⟩ (helperInner e r + i) (by rw [helperInner_eq he]; omega) (by
      refine le_trans ?_ (Nat.floor_le (mul_nonneg ((zero_lt_one.trans_le (outer_ge_one j)).le) hr.le))
      rw [← helperOuter_eq he]
      exact_mod_cast (by omega : helperInner e r + i ≤ helperOuterCut e r)))
    have h3 := abs_le.1 (hd' a)
    rw [abs_lt]
    constructor <;> nlinarith
  · obtain ⟨m,h2,h3,h4⟩ := hS.2.2 ⟨a,true⟩ rfl
    have h5 : m ≤ helperOuterCut e r := by rw [helperOuter_eq he]; exact Nat.le_floor h3
    rw [← helperInner_eq he] at h2
    refine ⟨m - helperInner e r, by rw [block_length _ hlen]; omega, ?_⟩
    rw [hval a _ (by omega), show helperInner e r + (m - helperInner e r) = m by omega]
    have h6 := abs_le.1 (hd' a)
    have h7 : (e.regime.D : ℝ) = D := by rw [he]; rfl
    rw [h7]
    nlinarith

end Block

/-- Sums of consecutive runs of a good ring, in either order. -/
theorem good_chunk {runs l : List ℕ} {K ε P : ℝ} (hl : l = runs ∨ l = runs.reverse)
    (h : runs ∉ P394.badChunks K ε P) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ l.length) (hK : ((y-x : ℕ):ℝ) ≤ K*P) :
    |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ ε*P := by
  rcases hl with rfl | rfl
  · by_contra h0
    exact h ⟨x,y,hxy,hy,hK,not_le.1 h0⟩
  · rw [List.length_reverse] at hy
    by_contra h0
    refine h ⟨runs.length-y,runs.length-x,by omega,by omega,?_,?_⟩
    · rw [show runs.length - x - (runs.length - y) = y - x by omega]; exact hK
    · have key : ∀ i ≤ runs.length, ((runs.reverse.take i).sum : ℝ) = runs.sum - (runs.take (runs.length-i)).sum := by
        intro i hi
        rw [List.take_reverse, List.sum_reverse]
        have := congrArg List.sum (List.take_append_drop (runs.length-i) runs)
        rw [List.sum_append] at this
        have h2 : ((runs.take (runs.length-i)).sum : ℝ) + (runs.drop (runs.length-i)).sum = runs.sum := by
          exact_mod_cast this
        linarith
      rw [key y hy, key x (by omega)] at h0
      rw [show runs.length - x - (runs.length - y) = y - x by omega]
      refine (not_le.1 h0).trans_eq ?_
      congr 1; ring

/-- The two ring chunks of a regular record. -/
theorem seam_clause {e : PassageCase} {r P : ℝ} {w : PassageView} (hk : e.kind = .positive)
    {l : List ℕ} {m : ℕ} (hs : w.trace.seam w.aperture.step (w.label e) = (l,m))
    (hnf : seamNear e P ≤ seamFar e P) (hn0 : 0 < seamNear e P)
    (hm : seamFar e P ≤ m) (hm' : m + seamFar e P + 1 ≤ l.length)
    {ε : ℝ} (hε : ε < (e.regime.v : ℝ)/1000 * P)
    (h : ∀ x y : ℕ, x ≤ y → y ≤ l.length → y - x ≤ seamFar e P + 1 →
      |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ ε) :
    ∃ x y, (passageRecord e r P w).seam = some (x,y) ∧
      ∀ g ∈ [x,y], g = seamChunk g.runs 0 (seamFar e P - seamNear e P + 1)
          (if g = x then -(seamFar e P : ℤ) else seamNear e P) ∧
        g.runs.length = seamFar e P - seamNear e P + 1 ∧
        ∀ i ≤ g.runs.length, |((g.runs.take i).sum : ℝ) - i| < (e.regime.v : ℝ)/1000 * P := by
  have key : ∀ (lo : ℕ) (s : ℤ), lo + (seamFar e P - seamNear e P + 1) ≤ l.length →
      seamChunk l lo (seamFar e P - seamNear e P + 1) s = seamChunk (seamChunk l lo
        (seamFar e P - seamNear e P + 1) s).runs 0 (seamFar e P - seamNear e P + 1) s ∧
      (seamChunk l lo (seamFar e P - seamNear e P + 1) s).runs.length = seamFar e P - seamNear e P + 1 ∧
      ∀ i ≤ (seamChunk l lo (seamFar e P - seamNear e P + 1) s).runs.length,
        |(((seamChunk l lo (seamFar e P - seamNear e P + 1) s).runs.take i).sum : ℝ) - i| <
          (e.regime.v : ℝ)/1000 * P := by
    intro lo s hlo
    have h1 : (seamChunk l lo (seamFar e P - seamNear e P + 1) s).runs.length =
        seamFar e P - seamNear e P + 1 := by
      simp only [seamChunk, List.length_take, List.length_drop]; omega
    refine ⟨?_,h1,fun i hi => ?_⟩
    · simp only [seamChunk, List.drop_zero, List.take_take, min_self]
    · rw [h1] at hi
      have h2 := h lo (lo+i) (by omega) (by omega) (by omega)
      rw [List.take_add, List.sum_append, Nat.cast_add, add_sub_cancel_left, Nat.add_sub_cancel_left] at h2
      simp only [seamChunk, List.take_take, min_eq_left hi]
      exact h2.trans_lt hε
  refine ⟨_,_,by simp only [passageRecord, hk, ite_true, hs]; rfl,?_⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rw [ite_eq_left rfl]; exact key _ _ (by omega)
  · rw [ite_eq_right]
    · exact key _ _ (by omega)
    · intro h0
      have := congrArg S20.SeamChunk.outerAnchor h0
      simp only [seamChunk] at this
      omega

end CriticalFK.P580
