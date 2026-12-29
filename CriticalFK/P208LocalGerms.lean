import CriticalFK.P208Systems
import CriticalFK.P206Geometry
import SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.Barrier

noncomputable section
open MeasureTheory Set Topology
open IGBlueprint hiding Wall
open scoped Function
namespace CriticalFK.P208
open S10

theorem loop_trace_closed (W : Wall) : IsClosed W.loop.trace :=
  (isCompact_range (Quot.out W.loop : ST3.ParametrizedLoop).continuous).isClosed

/-- In an admissible system, a point belongs to at most one listed wall. -/
theorem wall_eq_of_common_point {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {W V : Wall} (hW : Occurs S W) (hV : Occurs S V)
    {z : Sph} (hzW : z ∈ W.loop.trace) (hzV : z ∈ V.loop.trace) : W = V := by
  have he : W.loop = V.loop := by
    by_contra hne
    exact Set.disjoint_left.mp (hS.2.2.2 W V hW hV hne) hzW hzV
  obtain ⟨n, hn⟩ := hW
  obtain ⟨m, hm⟩ := hV
  have hnm := hS.2.1 n m W V hn hm he
  subst m
  exact Option.some.inj (hn.symm.trans hm)

/-- Countable disjoint closed walls cannot partition a continuous open arc.
The endpoints follow by closure. No local finiteness assertion is needed. -/
theorem curve_in_one_wall {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (a : Curve) (hc : ∀ z ∈ a.openTrace, ∃ W, Occurs S W ∧ z ∈ W.loop.trace) :
    ∃ W, Occurs S W ∧ a.trace ⊆ W.loop.trace := by
  classical
  let F : ℕ → Set ℝ := fun n => match S n with
    | none => ∅
    | some W => a.run ⁻¹' W.loop.trace
  have hF : ∀ n, IsClosed (F n) := by
    intro n
    cases hn : S n with
    | none => simpa [F, hn] using isClosed_empty (X := ℝ)
    | some W => simpa [F, hn] using
        (loop_trace_closed W).preimage (Lib.N17_2Window.continuous_run a)
  have hd : Pairwise (Disjoint on F) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro t htn htm
    cases hn : S n with
    | none => simpa [F, hn] using htn
    | some W =>
      cases hm : S m with
      | none => simpa [F, hm] using htm
      | some V =>
        have hWV := wall_eq_of_common_point hS ⟨n, hn⟩ ⟨m, hm⟩
          (show a.run t ∈ W.loop.trace from by simpa [F, hn] using htn)
          (show a.run t ∈ V.loop.trace from by simpa [F, hm] using htm)
        exact hnm (hS.2.1 n m W V hn hm (congrArg Wall.loop hWV))
  have hcov : Ioo (0 : ℝ) 1 ⊆ ⋃ n, F n := by
    intro t ht
    obtain ⟨W, ⟨n, hn⟩, hz⟩ := hc (a.run t) ⟨t, ht, rfl⟩
    exact mem_iUnion.mpr ⟨n, by simpa [F, hn] using hz⟩
  obtain ⟨W, hW, hmid⟩ := hc (a.run (1 / 2)) ⟨1 / 2, by norm_num, rfl⟩
  have hopen : a.openTrace ⊆ W.loop.trace := by
    rintro z ⟨t, ht, rfl⟩
    have hsub : Icc (min t (1 / 2)) (max t (1 / 2)) ⊆ Ioo (0 : ℝ) 1 := by
      intro u hu
      exact ⟨lt_of_lt_of_le (lt_min ht.1 (by norm_num)) hu.1,
        lt_of_le_of_lt hu.2 (max_lt ht.2 (by norm_num))⟩
    obtain ⟨n, hn⟩ :=
      SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.sierpinski_Icc
        F hF hd (hsub.trans hcov)
    have hhalf := hn (show (1 / 2 : ℝ) ∈ Icc (min t (1 / 2)) (max t (1 / 2)) from
      ⟨min_le_right _ _, le_max_right _ _⟩)
    have htime := hn (show t ∈ Icc (min t (1 / 2)) (max t (1 / 2)) from
      ⟨min_le_left _ _, le_max_left _ _⟩)
    cases he : S n with
    | none => simpa [F, he] using hhalf
    | some V =>
      have hV : a.run (1 / 2) ∈ V.loop.trace := by simpa [F, he] using hhalf
      have hVW := wall_eq_of_common_point hS ⟨n, he⟩ hW hV hmid
      simpa [F, he, hVW] using htime
  exact ⟨W, hW, (P206.trace_subset_closure_openTrace a).trans
    (closure_minimal hopen (loop_trace_closed W))⟩

/-- Pointwise matching retains the physical side in an open neighborhood.
It is a deterministic interface, not an assumed wall reconstruction theorem. -/
def MatchesGerms (U : Region) (S T : WallSystem) : Prop :=
  ∀ W, Occurs S W → ∀ z ∈ W.loop.trace ∩ U,
    ∃ V, Occurs T V ∧ z ∈ V.loop.trace ∧ W.level = V.level ∧
      ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ U ∧ W.left ∩ N = V.left ∩ N

theorem localPortion_of_matchesGerms {p : Bool} {U : Region} {S T : WallSystem}
    (hT : ValidSystem p T) (h : MatchesGerms U S T)
    {a : Curve} {c : ℤ} {left : Region} (ha : LocalPortion U S a c left) :
    LocalPortion U T a c left := by
  obtain ⟨ha, hU, W, hW, htrace, hc, hleft⟩ := ha
  have hopen : a.openTrace ⊆ W.loop.trace :=
    (image_mono Ioo_subset_Icc_self).trans htrace
  have hg : ∀ z ∈ a.openTrace, ∃ V, Occurs T V ∧ z ∈ V.loop.trace ∧
      W.level = V.level ∧ ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ U ∧
        W.left ∩ N = V.left ∩ N := fun z hz => h W hW z ⟨hopen hz, hU hz⟩
  obtain ⟨V, hV, hVtrace⟩ := curve_in_one_wall hT a (fun z hz => by
    obtain ⟨V, hV, hzV, _⟩ := hg z hz
    exact ⟨V, hV, hzV⟩)
  have hopenV : a.openTrace ⊆ V.loop.trace :=
    (image_mono Ioo_subset_Icc_self).trans hVtrace
  have hlevels : W.level = V.level := by
    have hz : a.run (1 / 2) ∈ a.openTrace := ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨V', hV', hzV', he, _⟩ := hg _ hz
    exact he.trans (congrArg Wall.level (wall_eq_of_common_point hT hV' hV hzV' (hopenV hz)))
  refine ⟨ha, hU, V, hV, hVtrace, hc.trans hlevels, ?_⟩
  intro z hz
  obtain ⟨V', hV', hzV', _, N, hN, hzN, hNU, hNV⟩ := hg z hz
  have hVV := wall_eq_of_common_point hT hV' hV hzV' (hopenV hz)
  subst V'
  obtain ⟨M, hM, hzM, hMU, hMW⟩ := hleft z hz
  refine ⟨M ∩ N, hM.inter hN, ⟨hzM, hzN⟩, inter_subset_left.trans hMU, ?_⟩
  calc
    left ∩ (M ∩ N) = (left ∩ M) ∩ N := (inter_assoc _ _ _).symm
    _ = (W.left ∩ M) ∩ N := by rw [hMW]
    _ = (W.left ∩ N) ∩ M := by ext x; simp only [mem_inter_iff]; tauto
    _ = (V.left ∩ N) ∩ M := by rw [hNV]
    _ = V.left ∩ (M ∩ N) := by ext x; simp only [mem_inter_iff]; tauto

theorem sameLocalWalls_of_matchesGerms {p q : Bool} {U : Region} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T)
    (hST : MatchesGerms U S T) (hTS : MatchesGerms U T S) : SameLocalWalls U S T := by
  intro a c left
  exact ⟨localPortion_of_matchesGerms hT hST, localPortion_of_matchesGerms hS hTS⟩

end CriticalFK.P208
