import CriticalFK.P220Routes

/-! The deterministic two inequalities in (6.4). All infima are in ℕ∞;
finite reachability is kept separate from the same-wall separator. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem graphDepth_le_distance {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (x y : WallPoint)
    (hx : x.2 ∈ wallTrace S x.1) (hy : y.2 ∈ wallTrace S y.1) :
    d S root y.1 ≤ d S root x.1 + localWallDistance S univ x y := by
  rw [hd S root x.1]
  simp_rw [ENat.iInf_add]
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  have hz := fullWallDistance_zero S x.1 q.val x.2 q.property hx
  have hl := localWallDistance_triangle S univ (root, p.val) (x.1, q.val) x
  rw [hz, add_zero] at hl
  calc
    d S root y.1 ≤ localWallDistance S univ (root, p.val) y := by
      rw [hd]
      exact (iInf_le _ p).trans (iInf_le _ (⟨y.2, hy⟩ :
        {z : Sph // z ∈ wallTrace S y.1}))
    _ ≤ localWallDistance S univ (root, p.val) x +
        localWallDistance S univ x y := localWallDistance_triangle S univ _ _ _
    _ ≤ _ := add_le_add hl le_rfl

theorem depth_le_shieldMinimum {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (H : Shield) (hH : H.Valid S)
    (w : WallPoint) (hw : w.2 ∈ wallTrace S w.1) :
    d S root w.1 ≤ shieldMinimum S (d S root) H w := by
  apply le_iInf
  intro i
  rw [shieldDistance, ENat.add_iInf]
  apply le_iInf
  intro z
  exact (graphDepth_le_distance hd S root ((H.arcs i).vertex, z.val) w
    ((hH.2 i).1.1 z.property) hw).trans
      (add_le_add le_rfl (localWallDistance_mono (subset_univ H.comparison)))

theorem shieldMinimum_le_depth (S : S10.WallSystem) (depth : ℕ → ℕ∞)
    (H : Shield) (h : SameWallInterception S depth H)
    (w : WallPoint) (hw : w.2 ∈ H.inside ∩ wallTrace S w.1) :
    shieldMinimum S depth H w ≤ depth w.1 := by
  obtain ⟨i, hi⟩ := h w hw
  exact (iInf_le _ i).trans hi

theorem depth_eq_shieldMinimum {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (H : Shield) (hH : H.Valid S)
    (h : SameWallInterception S (d S root) H)
    (w : WallPoint) (hw : w.2 ∈ H.inside ∩ wallTrace S w.1) :
    d S root w.1 = shieldMinimum S (d S root) H w :=
  le_antisymm (depth_le_shieldMinimum hd S root H hH w hw.2)
    (shieldMinimum_le_depth S _ H h w hw)

theorem depthFormula_of_reachable {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (H : Shield) (hH : H.Valid S)
    (h : SameWallInterception S (d S root) H)
    (hf : ∀ i, (S i).isSome → d S root i < ⊤) :
    DepthFormula S (d S root) H := by
  intro w hw
  have he := depth_eq_shieldMinimum hd S root H hH h w hw
  refine ⟨he, he ▸ hf w.1 ?_⟩
  cases hs : S w.1 with
  | none => simpa [wallTrace, hs] using hw.2
  | some W => simp

theorem shieldMinimum_finite_term (S : S10.WallSystem) (depth : ℕ → ℕ∞)
    (H : Shield) (w : WallPoint) (h : shieldMinimum S depth H w < ⊤) :
    ∃ i, depth (H.arcs i).vertex < ⊤ ∧ shieldDistance S H i w < ⊤ := by
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf
    (fun i => depth (H.arcs i).vertex + shieldDistance S H i w)
  have hs : depth (H.arcs i).vertex + shieldDistance S H i w < ⊤ := hi ▸ h
  exact ⟨i, (le_add_right le_rfl).trans_lt hs, (le_add_left le_rfl).trans_lt hs⟩

end CriticalFK.P220
