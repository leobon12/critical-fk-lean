import CriticalFK.P1598Item

/-! P1598: the weight of a designated jump. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

/-- **A designated jump.** -/
theorem jump_step_sum (hK : 1 ≤ K) {D₀ P₀ : ℝ} (hD : 0 < D₀) (hP₀ : 1 < P₀)
    (hJ : ∀ P ≥ P₀, ∀ j : ℕ, P / K ≤ j → j ≤ K * P → S03.cStar⁻¹ ^ 2 * S03.f j ≤ D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹))
    (hP : P ≥ P₀) (hx : x ∈ Cls c K P m k s κ) {a : S12.Address} {t : ℕ} (h : AtJump c x P m a t) (E : Prop) :
    ∑' z, (Lam c (Cls c K P m k s κ) a t).indicator (fun z => mark z * deco E z) z ≤
      ENNReal.ofReal (2 * (D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹))) * ∏ j ∈ ringAt c x P m a t, cv c x K P m j := by
  have hP0 : 0 < P := by linarith
  obtain ⟨i, r, hi, hr, ha, ht⟩ := h
  set q := D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹) with hq
  have hq0 : 0 ≤ q := by
    have := P1302.peelingTime_pos (P := P) (by linarith)
    positivity
  have h2q : ENNReal.ofReal q + ENNReal.ofReal q = ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_add hq0 hq0]; congr 1; ring
  -- the step of another chart of the class
  have step : ∀ y ∈ Cls c K P m k s κ, ∃ e, (pc c y P m i r).events = [e] ∧ (mosaicTrace y a)[t]? = some e ∧ (stepAt c y a t).1 = e.step ∧
      P / K ≤ (e.step.child : ℝ) ∧ (e.step.child : ℝ) ≤ K * P := by
    intro y hy
    obtain ⟨e, h1, h2, -⟩ := hy.1.jump_data hi hr
    have h4 := jump_child hy.1 hi hr h2
    rw [ha, ← (cls_piece hx hy hi).1, ht] at h2
    exact ⟨e, h1, h2, by rw [stepAt_eq h2]; rfl, h4⟩
  by_cases hc : r.isChunk = true
  · obtain ⟨j₀, hj₀, hj₀'⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hc
    have hmem : j₀ ∈ ringAt c x P m a t :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj₀']; exact hr, by rw [hj₀']; exact ha, by rw [hj₀]; exact ht⟩
    obtain ⟨e₀, sd₀, runs₀, h1, h2, h3, h4, h5⟩ := face_ring hx.1 hmem
    set A : List ℕ → ℝ≥0∞ := fun r => if r.length = runs₀.length ∧ ∀ j ∈ ringAt c x P m a t,
      cut r (sl c x P m j).outerStart (sl c x P m j).outerStop ∈ Sli c P m (Cls c K P m k s κ) j then geo r else 0 with hA
    have hsum := ring_cost hK hP0 hx (ringAt c x P m a t) runs₀.length (fun j hj => (h3 j hj).2) h4 h5
    set F : F14.Step → ℝ≥0∞ := fun st => match st with
      | .bridge _ _ => 0
      | .face _ r => ENNReal.ofReal q * A r with hF
    have hle : ∀ z, (Lam c (Cls c K P m k s κ) a t).indicator (fun z => mark z * deco E z) z ≤ F z.1 * deco E z := by
      intro z
      by_cases hz : z ∈ Lam c (Cls c K P m k s κ) a t
      · rw [indicator_of_mem hz]
        refine mul_le_mul_left ?_ _
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨e, h6, h7, h8, h9, h10⟩ := step y hy
        obtain ⟨e', sd, runs, h1', h2', h3', -⟩ := chunk_face hy.1.real.1 hi hc hr
        rw [h6, List.singleton_inj] at h1'
        subst h1'
        unfold mark
        rw [h8, h2']
        refine (mark_face sd runs).trans ?_
        rw [h2'] at h9 h10
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hJ P hP _ h9 h10)) ?_
        rw [hA]; dsimp only
        have hr0 : ∀ j ∈ ringAt c x P m a t, ringRuns (sl c y P m j) = runs := by
          intro j hj
          have hjy : j ∈ ringAt c y P m a t := by
            obtain ⟨-, q1, q2, q3⟩ := Finset.mem_filter.1 hj
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, q1, q2, ?_⟩
            rw [← q3]; exact ((cls_piece hx hy (c_spec j).1).1).symm
          obtain ⟨e₁, s₁, runs₁, g1, g2, g3, -⟩ := face_ring hy.1 hjy
          rw [h7] at g1; cases g1
          rw [h2'] at g2; cases g2
          exact (g3 j hjy).1
        rw [ite_eq_left]
        refine ⟨?_, fun j hj => ⟨y, hy, ?_⟩⟩
        · rw [← hr0 j₀ hmem, ← (h3 j₀ hmem).1]
          exact (share_ring (cls_key hx hy) (cls_places hx hy) hx.1.real hy.1.real j₀).2.2.symm
        · obtain ⟨g1, g2, -⟩ := share_ring (cls_key hx hy) (cls_places hx hy) hx.1.real hy.1.real j
          rw [(slice_runs hy.1.real.1 j).1, hr0 j hj, g1, g2]
      · rw [indicator_of_notMem hz]; exact zero_le
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [item_sum F E, P160.tsum_step]
    simp only [hF, tsum_zero, zero_add, add_zero]
    rw [ENNReal.tsum_mul_left, ← add_mul, h2q]
    exact mul_le_mul_right hsum _
  · -- a designated bridge
    have hb : ∃ ε, r = .bridge a ε := by
      cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk, MosaicRequest.address]
    obtain ⟨ε, rfl⟩ := hb
    have hempty : ringAt c x P m a t = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨e₁, s₁, runs₁, g1, g2, -⟩ := face_ring hx.1 hj
      obtain ⟨e, -, g3, -⟩ := step x hx
      rw [g1] at g3; cases g3
      obtain ⟨e', s', j', g4, g5, -, g6⟩ := P865.bridge_kind (hx.1.adm.valid i _ hi)
      change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = some e' at g6
      rw [ht, g1] at g6; cases g6
      rw [g2] at g5; cases g5
    rw [hempty, Finset.prod_empty, mul_one]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ y ∈ Cls c K P m k s κ, ∃ sd, (stepAt c y a t).1 = .bridge sd j₀ := by
      have key : ∀ y ∈ Cls c K P m k s κ, ∃ sd j, (stepAt c y a t).1 = .bridge sd j ∧
          mosaicFirstValue y P c.key.requests m (.bridge i) = j := by
        intro y hy
        obtain ⟨e, h6, h7, h8, -⟩ := step y hy
        obtain ⟨e', s', j', g4, g5, -, g6⟩ := P865.bridge_kind (hy.1.adm.valid i _ hi)
        change (pc c y P m i (.bridge a ε)).events = [e'] at g4
        rw [h6, List.singleton_inj] at g4
        subst g4
        refine ⟨s', j', by rw [h8, g5], ?_⟩
        simp only [mosaicFirstValue, pc_get hi, Option.bind_some, h6, List.head?_cons, Option.map_some, g5]
      obtain ⟨-, j, -, hj⟩ := key x hx
      refine ⟨j, fun y hy => ?_⟩
      obtain ⟨sd', j', h1, h2⟩ := key y hy
      have h3 := share_bridge (cls_key hx hy) hi
      rw [hj, h2] at h3
      exact ⟨sd', by rw [h1]; congr 1; exact_mod_cast h3.symm⟩
    set F : F14.Step → ℝ≥0∞ := fun st => match st with
      | .bridge _ j => if j = j₀ then ENNReal.ofReal q else 0
      | .face _ _ => 0 with hF
    have hle : ∀ z, (Lam c (Cls c K P m k s κ) a t).indicator (fun z => mark z * deco E z) z ≤ F z.1 * deco E z := by
      intro z
      by_cases hz : z ∈ Lam c (Cls c K P m k s κ) a t
      · rw [indicator_of_mem hz]
        refine mul_le_mul_left ?_ _
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨sd, h6⟩ := hj₀ y hy
        obtain ⟨e, -, -, h8, h9, h10⟩ := step y hy
        rw [← h8, h6] at h9 h10
        unfold mark
        rw [h6]
        simp only [hF, ite_true]
        exact ENNReal.ofReal_le_ofReal (hJ P hP _ h9 h10)
      · rw [indicator_of_notMem hz]; exact zero_le
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [item_sum F E, P160.tsum_step]
    simp only [hF, tsum_zero, add_zero, tsum_ite_eq, h2q, le_refl]

end CriticalFK.P1598
