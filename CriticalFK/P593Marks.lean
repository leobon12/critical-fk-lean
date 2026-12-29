import CriticalFK.P593Runs
import CriticalFK.P593Bridge
import CriticalFK.P593Slices

/-! P593: `SameMarks`: two runs with one limit tree and equal axes have the same used marks and the same ranks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {u u' : MosaicMarks}

/-- A named caller stands at one address in both runs. -/
theorem spots (h : MarkedRun c P x m t C u) (h' : MarkedRun c P' x' m' t C' u') {e : S12.Address} (he : e ∈ names c) :
    ∃ a v, Spot c P x m t C e a v ∧ Spot c P' x' m' t C' e a v := by
  obtain ⟨a, v, h1, h2, h3⟩ := P1694.common h.run.run h'.run.run he
  exact ⟨a, v, ⟨h.run, he, h2, h1⟩, ⟨h'.run, he, h3, h1⟩⟩

theorem seed_eq {lo hi : ℚ} {k : ℕ} (h : lo < hi) (e : mosaicTime u (.mark lo hi k) = mosaicTime u' (.mark lo hi k)) :
    u.1 (4, [], k) = u'.1 (4, [], k) := by
  have h' : (0 : ℝ) < hi - lo := sub_pos.2 (by exact_mod_cast h)
  exact mul_left_cancel₀ h'.ne' (add_left_cancel e)

/-- The marks on the clock of a caller. -/
theorem clock_seed (h : MarkedRun c P x m t C u) (h' : MarkedRun c P' x' m' t C' u') (hC : C.1 = C'.1) {e : S12.Address} (he : e ∈ names c)
    {lo hi : ℚ} {k : ℕ} (hy : Uses (reqs c) e (.mark lo hi k)) : u.1 (4, [], k) = u'.1 (4, [], k) := by
  obtain ⟨a, v, S, S'⟩ := spots h h' he
  obtain ⟨-, val, val', -, -, -, -, T, T', -, -, hv⟩ := run_times S S' hC
  obtain ⟨h1, h2⟩ := mark_time S T h.marks hy
  obtain ⟨h3, -⟩ := mark_time S' T' h'.marks hy
  exact seed_eq h2 (h1.symm.trans ((congrArg NNReal.toReal (hv _ hy)).trans h3))

/-- The marks on a ring. -/
theorem ring_seed {R : Finset ℕ} {L L' : ℕ → ℕ} {Λ : ℝ} {ax : ℕ → ℝ} (A : Rings x P m t u (reqs c) R L Λ ax)
    (A' : Rings x' P' m' t u' (reqs c) R L' Λ ax) {i : ℕ} (hi : i ∈ R) {y z : MosaicTime} (hy : lc (reqs c) i = y) (hz : rc (reqs c) i = z)
    {lo hi' : ℚ} {k : ℕ} (h : .mark lo hi' k ∈ [y, z]) : u.1 (4, [], k) = u'.1 (4, [], k) := by
  obtain ⟨h1, h2⟩ := cuts_eq A A' i hi
  obtain ⟨n, hn⟩ := A.sliced.exists
  obtain ⟨k1, k2, -⟩ := hn i hi
  rw [hy] at h1 k1; rw [hz] at h2 k2
  rcases List.mem_cons.1 h with h | h
  · rw [← h] at h1 k1; exact seed_eq k1 h1
  · rw [← List.mem_singleton.1 h] at h2 k2; exact seed_eq k2 h2

theorem bridge_only {r : MosaicRequest} (h : r.isJump = true) (h' : ¬ holds r = true) : ∃ e κ, r = .bridge e κ := by
  cases r with
  | bridge e κ => exact ⟨e, κ, rfl⟩
  | face | chunk => exact absurd rfl h'
  | _ => cases h

/-- **`SameMarks` is proved.** -/
theorem sameMarks_of : SameMarks := by
  intro c _ P x m P' x' m' t C C' u u' h h' hC
  have axes : P1790.axis c C = P1790.axis c C' := by funext i; unfold P1790.axis; rw [hC]
  have seeds : ∀ r ∈ reqs c, ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → u.1 (4, [], k) = u'.1 (4, [], k) := by
    intro r hr lo hi k hy
    obtain ⟨i, hi'⟩ := List.getElem?_of_mem hr
    cases r with
    | fresh | bridge | face => simp [MosaicRequest.times] at hy
    | sweep e y z =>
      refine clock_seed h h' hC (P1578.names_of hr rfl .refl : e ∈ names c) (lo := lo) (hi := hi) ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl ⟨z, hr⟩
      · obtain rfl := List.mem_singleton.1 hy; exact .inr (.inl ⟨y, hr⟩)
    | terminal e y =>
      obtain rfl := List.mem_singleton.1 hy
      exact clock_seed h h' hC (P1578.names_of hr rfl .refl : e ∈ names c) (lo := lo) (hi := hi) (.inr (.inr hr))
    | chunk e κ y z =>
      obtain ⟨a, v, S, S'⟩ := spots h h' (P1578.names_of hr rfl .refl : e ∈ names c)
      have hm : i ∈ P865.rings (reqs c) e := P865.mem_rings.2 ⟨_, hi', rfl, rfl⟩
      obtain ⟨L, A⟩ := face_rings S h.marks h.tame hm
      obtain ⟨L', A'⟩ := face_rings S' h'.marks h'.tame hm
      have hR : ((P865.rings (reqs c) e).filter fun i' => OneJump c P' x' m' e i i') = (P865.rings (reqs c) e).filter fun i' => OneJump c P x m e i i' :=
        Finset.filter_congr fun i' _ => ⟨one_jump S' S, one_jump S S'⟩
      rw [hR, ← axes] at A'
      have self : OneJump c P x m e i i := .of_forall fun n => by
        have := desig (x := x n) (P := P n) (m := m n) hi' rfl rfl (P1159.valid_at h.run.run.real hi' n)
        exact ⟨_, this, this⟩
      exact ring_seed A A' (Finset.mem_filter.2 ⟨hm, self⟩) (lc_eq hi').1 (lc_eq hi').2 hy
    | central y z =>
      have A := central_rings h.run.run h.marks h.tame
      have A' := central_rings h'.run.run h'.marks h'.tame
      rw [← axes] at A'
      exact ring_seed A A' (P865.mem_centrals.2 ⟨y, z, hi'⟩) (lc_eq hi').1 (lc_eq hi').2 hy
  refine Prod.ext (funext fun k => ?_) ?_
  · change (if k ∈ usedKeys c then u.1 k else 0) = if k ∈ usedKeys c then u'.1 k else 0
    by_cases hk : k ∈ usedKeys c
    swap
    · rw [ite_eq_right hk, ite_eq_right hk]
    rw [ite_eq_left hk, ite_eq_left hk]
    obtain ⟨y, hy, hky⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hk)
    obtain ⟨r, hr, hyr⟩ := List.mem_flatMap.1 hy
    cases y with
    | mark lo hi j => cases hky; exact seeds r hr lo hi j hyr
    | _ => cases hky
  · change u.2 = u'.2
    have shape : ∀ {P x m C u}, MarkedRun c P x m t C u → u.2.length = (reqs c).length ∧
        ∀ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r → r.isJump = false → u.2[i]? = some 0 := fun h => by
      obtain ⟨n, hn⟩ := h.ranks.exists
      have := (h.run.run.real n).1.1
      rw [← hn]
      exact ⟨this.1, this.2.1⟩
    obtain ⟨l1, z1⟩ := shape h
    obtain ⟨l2, z2⟩ := shape h'
    refine List.ext_getElem? fun i => ?_
    cases hr : (reqs c)[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 hr
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    | some r =>
      cases hj : r.isJump with
      | false => rw [z1 i r hr hj, z2 i r hr hj]
      | true =>
        have hi := (List.getElem?_eq_some_iff.1 hr).1
        have := show u.2[i]?.getD 0 = u'.2[i]?.getD 0 by
          by_cases hh : holds r = true
          · obtain ⟨a, v, S, S'⟩ := spots h h' (P1578.names_of (List.mem_of_getElem? hr) hh .refl : r.address ∈ names c)
            exact same_rank S S' hC h.ranks h'.ranks hr hj rfl
          · obtain ⟨e, κ, rfl⟩ : ∃ e κ, r = .bridge e κ := bridge_only hj hh
            obtain ⟨a, v, S, S'⟩ := sites h.run.run h'.run.run hr (by rintro ⟨_, _, h⟩; cases h)
            exact bridge_rank S S' hC h.ranks h'.ranks hr
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this ⊢
        exact congrArg some this

end CriticalFK.P593
#print axioms CriticalFK.P593.sameMarks_of
