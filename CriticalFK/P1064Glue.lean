import CriticalFK.P1064Transfer
import CriticalFK.P208Traces

/-! P1064: one real lift for all balls. On each ball the chosen lift differs
from the local one by one integer period, which moves all heights together. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1064
open S10 P801 P203

theorem isActualLevel_actual {h : PlaneField} {W : S10.Wall} (hW : W.Valid)
    (hl : ∃ c, FullLevel h W c) : IsActualLevel h W (actualLevel h W) :=
  Classical.epsilon_spec (hl.imp fun _ hc => isActualLevel_of_full hW hc)

theorem sideHeight_add (c d : ℝ) (s : Side) : sideHeight (c + d) s = sideHeight c s + d := by
  unfold sideHeight
  ring

theorem fullTrace_move {n : ℕ} {h k : PlaneField} {d : ℝ}
    (he : restrictField (fieldBall n) k = restrictField (fieldBall n) (shift h d))
    {W : S10.Wall} (hW : W.Valid) (ht : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {s : Side} {c : ℝ} (hc : FullTrace h (W.side s) c) : FullTrace k (W.side s) (c + d) := by
  intro f hf hi
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  have hU : frontier (W.side s) ⊆ onSphere (fieldBall n) := by
    rw [hB.frontierA]
    change W.loop.trace ⊆ IGBlueprint.pt '' points (fieldBall n)
    rw [points_fieldBall]
    exact ht
  apply (P1085.angularTrace_restrict_iff hf _ hU k _).mp
  rw [he]
  exact (P1085.angularTrace_restrict_iff hf _ hU _ _).mpr
    (P208.angularTrace_shift hf (hc f hf hi) d)

theorem fullLevel_move {n : ℕ} {h k : PlaneField} {j : ℤ}
    (he : restrictField (fieldBall n) k =
      restrictField (fieldBall n) (shift h ((j : ℝ) * commonPeriod)))
    {W : S10.Wall} (hW : W.Valid) (ht : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {c : ℝ}
    (hc : FullLevel h W c) : FullLevel k W (c + (j : ℝ) * commonPeriod) := by
  obtain ⟨⟨m, hm⟩, hs⟩ := hc
  refine ⟨⟨m + j, by rw [hm]; push_cast; ring⟩, fun s => ?_⟩
  rw [sideHeight_add]
  exact fullTrace_move he hW ht (hs s)

theorem realSideMean_move {n : ℕ} {h k : PlaneField} {j : ℤ}
    (he : restrictField (fieldBall n) k =
      restrictField (fieldBall n) (shift h ((j : ℝ) * commonPeriod)))
    {W : S10.Wall} (hW : W.Valid) (ht : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    (hl : ∃ c, FullLevel h W c) (s : Side) :
    realSideMean k W s = realSideMean h W s + (j : ℝ) * commonPeriod := by
  obtain ⟨c, hc⟩ := hl
  have h1 := P205.level_unique (isActualLevel_actual hW ⟨c, hc⟩) (isActualLevel_of_full hW hc)
  have hc' := fullLevel_move he hW ht hc
  have h2 := P205.level_unique (isActualLevel_actual hW ⟨_, hc'⟩) (isActualLevel_of_full hW hc')
  unfold realSideMean
  rw [h1, h2, sideHeight_add]

/-- The same tree, all heights raised by one constant. -/
def raise (D : JordanHierarchy) (d : ℝ) : JordanHierarchy where
  tree := D.tree
  height a := D.height a + d
  root_active := D.root_active
  jordan := D.jordan
  steps i s h := (D.steps i s h).imp (fun e => by rw [e]; ring) (fun e => by rw [e]; ring)
  finite_large := D.finite_large
  dense_children := D.dense_children
  shrink := D.shrink

theorem forest_of_local {p : Bool} {J : AuxiliaryField} {S : WallSystem}
    (hS : ValidSystem p S) (hp : Avoids pole S)
    (hl : ∀ n, LocalForest n (localField (fieldBall n) J) S) :
    ∃ h : PlaneField, IsRealLift J h ∧ Forest pole h S := by
  have key : ∀ W, Occurs S W → (∃ c, FullLevel J.rep W c) ∧
      ∀ s, pole ∉ W.side s → SideForest J.rep S W s := by
    intro W hW
    obtain ⟨n, ht⟩ := trace_in_ball hp hW
    obtain ⟨h, hr, hw⟩ := hl n
    have hr' : reduceField commonPeriod (restrictField (fieldBall n) h) =
        reduceField commonPeriod (restrictField (fieldBall n) J.rep) := hr
    obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hr'
    have he : restrictField (fieldBall n) J.rep =
        restrictField (fieldBall n) (shift h ((j : ℝ) * commonPeriod)) := by
      rw [Lib.N21_2.restrict_shift le_top]
      exact hj
    have hv := (hS.1 W hW).1
    obtain ⟨⟨c, hc⟩, hs⟩ := hw W hW ht
    refine ⟨⟨_, fullLevel_move he hv ht hc⟩, fun s hps => ?_⟩
    obtain ⟨D, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := hs s hps
    refine ⟨raise D ((j : ℝ) * commonPeriod), ⟨h1, ?_, ?_, h4⟩, h5, ?_⟩
    · change D.height [] + _ = _
      rw [realSideMean_move he hv ht ⟨c, hc⟩, h2]
    · intro a ha hact
      obtain ⟨V, t, hV, hVt, hm⟩ := h3 a ha hact
      have hVv := (hS.1 V hV).1
      have hVd := descendant_trace hv ht hps h1 hact hVv hVt
      refine ⟨V, t, hV, hVt, ?_⟩
      rw [realSideMean_move he hVv hVd (hw V hV hVd).1, hm]
      rfl
    · intro a ha σ hσ
      refine (h6 a ha σ hσ).mono fun i hi => ⟨hi.1, ?_⟩
      change D.height (i :: a) + _ = D.height a + _ + _
      rw [hi.2]
      ring
  exact ⟨J.rep, Lib.N21_2.reduce_rep commonPeriod_pos J,
    fun W hW => (key W hW).1, fun W hW => (key W hW).2⟩

end CriticalFK.P1064
