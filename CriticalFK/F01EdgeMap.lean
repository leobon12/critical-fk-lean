import CriticalFK.F01Sectors

/-! A continuous injective unfolding of each paired pair of side sectors. -/

noncomputable section
open Set Topology

namespace CriticalFK.F01

def sheetTriangle (j : Fin 3) (z : edgeDiamond) : Triangle :=
  (sideReparam j).symm (diamondTriangle z)

theorem sheetTriangle_continuous (j : Fin 3) : Continuous (sheetTriangle j) :=
  (sideReparam j).symm.continuous.comp diamondTriangle_continuous

theorem sheetTriangle_sector (j : Fin 3) (z : edgeDiamond) :
    SideSector j (sheetTriangle j z) := by
  simpa [SideSector, sheetTriangle] using diamondTriangle_sector z

theorem sheetTriangle_coord (j : Fin 3) (z : edgeDiamond) :
    triangleCoord (sideReparam j (sheetTriangle j z)) = foldUpper z.val := by
  simpa [sheetTriangle] using diamondTriangle_coord z

theorem sheetTriangle_real (j : Fin 3) (z : edgeDiamond) (t : Interval)
    (hz : z.val = (t.val : ℂ)) : sheetTriangle j z = edge j t := by
  apply (sideReparam j).injective
  apply triangleCoord_injective
  rw [sheetTriangle_coord, triangleCoord_sideReparam_edge, hz,
    foldUpper_eq (by simp : 0 ≤ (t.val : ℂ).im)]

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

def edgeSheet (s : Fin n × Fin 3) (z : edgeDiamond) : P.Space :=
  P.face s.1 (sheetTriangle s.2 z)

theorem edgeSheet_continuous (s : Fin n × Fin 3) : Continuous (P.edgeSheet s) :=
  (P.face_continuous s.1).comp (sheetTriangle_continuous s.2)

theorem edgeSheet_boundary (s : Fin n × Fin 3) (z : edgeDiamond) (hz : z.val.im = 0) :
    P.edgeSheet s z = P.edgeSheet (P.pair s) (diamondFlip z) := by
  have hd : 0 < z.val.re ∧ z.val.re < 1 := by
    have h := z.property
    simpa [edgeDiamond, hz] using h
  let t : Interval := ⟨z.val.re, hd.1.le, hd.2.le⟩
  have he : z.val = (t.val : ℂ) := Complex.ext rfl (by simpa using hz)
  have he' : (diamondFlip z).val = ((reverseParam t).val : ℂ) := by
    change 1 - z.val = ((1 - t.val : ℝ) : ℂ)
    rw [he]
    simp
  unfold edgeSheet
  rw [sheetTriangle_real _ _ t he, sheetTriangle_real _ _ (reverseParam t) he']
  exact P.paired_edges_eq s t

open scoped Classical in
def edgeMap (s : Fin n × Fin 3) (z : edgeDiamond) : P.Space :=
  if 0 ≤ z.val.im then P.edgeSheet s z else P.edgeSheet (P.pair s) (diamondFlip z)

theorem edgeMap_continuous (s : Fin n × Fin 3) : Continuous (P.edgeMap s) := by
  apply (P.edgeSheet_continuous s).if_le
    ((P.edgeSheet_continuous (P.pair s)).comp diamondFlip.continuous)
    continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  intro z hz
  exact P.edgeSheet_boundary s z hz.symm

theorem edgeSheet_injective_upper (s : Fin n × Fin 3) {z w : edgeDiamond}
    (hz : 0 ≤ z.val.im) (hw : 0 ≤ w.val.im) (he : P.edgeSheet s z = P.edgeSheet s w) : z = w := by
  rcases P.sector_face_eq (sheetTriangle_sector s.2 z) (sheetTriangle_sector s.2 w) he with
    ⟨_, h⟩ | ⟨hs, _⟩
  · apply Subtype.ext
    have he' := congrArg (fun p => triangleCoord (sideReparam s.2 p)) h
    simpa only [sheetTriangle_coord, foldUpper_eq hz, foldUpper_eq hw] using he'
  · exact (P.no_fixed s hs).elim

theorem edgeSheet_paired_upper (s : Fin n × Fin 3) {z w : edgeDiamond}
    (hz : 0 ≤ z.val.im) (hw : 0 ≤ w.val.im)
    (he : P.edgeSheet s z = P.edgeSheet (P.pair s) w) : z.val = 1 - w.val := by
  rcases P.sector_face_eq (sheetTriangle_sector s.2 z)
    (sheetTriangle_sector (P.pair s).2 w) he with ⟨hs, _⟩ | ⟨_, h⟩
  · exact (P.no_fixed s hs.symm).elim
  · simpa only [sheetTriangle_coord, foldUpper_eq hz, foldUpper_eq hw] using h

theorem edgeMap_upper (s : Fin n × Fin 3) {z : edgeDiamond} (hz : 0 ≤ z.val.im) :
    P.edgeMap s z = P.edgeSheet s z := by simp only [edgeMap, if_pos hz]

theorem edgeMap_lower (s : Fin n × Fin 3) {z : edgeDiamond} (hz : z.val.im ≤ 0) :
    P.edgeMap s z = P.edgeSheet (P.pair s) (diamondFlip z) := by
  by_cases h : 0 ≤ z.val.im
  · rw [P.edgeMap_upper s h]
    exact P.edgeSheet_boundary s z (le_antisymm hz h)
  · simp only [edgeMap, if_neg h]

theorem edgeMap_injective (s : Fin n × Fin 3) : Function.Injective (P.edgeMap s) := by
  intro z w he
  have flip_nonneg : ∀ v : edgeDiamond, v.val.im ≤ 0 → 0 ≤ (diamondFlip v).val.im := by
    intro v hv
    simpa [diamondFlip] using hv
  by_cases hz : 0 ≤ z.val.im <;> by_cases hw : 0 ≤ w.val.im
  · rw [P.edgeMap_upper s hz, P.edgeMap_upper s hw] at he
    exact P.edgeSheet_injective_upper s hz hw he
  · rw [P.edgeMap_upper s hz, P.edgeMap_lower s (le_of_not_ge hw)] at he
    have h := P.edgeSheet_paired_upper s hz (flip_nonneg w (le_of_not_ge hw)) he
    apply Subtype.ext
    simpa [diamondFlip] using h
  · rw [P.edgeMap_lower s (le_of_not_ge hz), P.edgeMap_upper s hw] at he
    have h := P.edgeSheet_paired_upper s hw (flip_nonneg z (le_of_not_ge hz)) he.symm
    apply Subtype.ext
    simpa [diamondFlip] using h.symm
  · rw [P.edgeMap_lower s (le_of_not_ge hz), P.edgeMap_lower s (le_of_not_ge hw)] at he
    exact diamondFlip.injective (P.edgeSheet_injective_upper (P.pair s)
      (flip_nonneg z (le_of_not_ge hz)) (flip_nonneg w (le_of_not_ge hw)) he)

theorem edgeMap_pair_flip (s : Fin n × Fin 3) (z : edgeDiamond) :
    P.edgeMap (P.pair s) (diamondFlip z) = P.edgeMap s z := by
  by_cases hz : 0 ≤ z.val.im
  · have hf : (diamondFlip z).val.im ≤ 0 := by simpa [diamondFlip] using hz
    rw [P.edgeMap_lower _ hf, P.edgeMap_upper _ hz, P.involutive]
    congr 1
    apply Subtype.ext
    simp [diamondFlip]
  · have hf : 0 ≤ (diamondFlip z).val.im := by
      simpa [diamondFlip] using (le_of_not_ge hz)
    rw [P.edgeMap_upper _ hf, P.edgeMap_lower _ (le_of_not_ge hz)]

theorem edgeMap_not_vertex (s : Fin n × Fin 3) (z : edgeDiamond) :
    P.edgeMap s z ∉ P.vertices := by
  unfold edgeMap
  split_ifs
  all_goals
    exact (P.face_mem_vertices_iff _ _).not.mpr (sideSector_not_corner (sheetTriangle_sector _ _))

theorem face_eq_sector_cases {s : Fin n × Fin 3} {q p : Triangle} {i : Fin n}
    (hq : SideSector s.2 q) (he : P.face s.1 q = P.face i p) :
    (i = s.1 ∧ SideSector s.2 p) ∨
      (i = (P.pair s).1 ∧ SideSector (P.pair s).2 p) := by
  rcases (P.face_eq_iff_of_regular (sideSector_not_corner hq)).mp he with h | h
  · obtain ⟨hi, hqp⟩ := Prod.mk.inj h
    exact Or.inl ⟨hi.symm, hqp ▸ hq⟩
  · obtain ⟨a, t, hx, hy⟩ := h
    have hqi : s.1 = a.1 := (Prod.mk.inj hx).1
    have hqe : q = edge a.2 t := (Prod.mk.inj hx).2
    have hpi : i = (P.pair a).1 := (Prod.mk.inj hy).1
    have hpe : p = edge (P.pair a).2 (reverseParam t) := (Prod.mk.inj hy).2
    have hs : s = a := Prod.ext hqi (sideSector_edge_side (hqe ▸ hq))
    have ht : 0 < t.val ∧ t.val < 1 := by
      apply (sideSector_edge_iff a.2 t).mp
      simpa only [hs, hqe] using hq
    refine Or.inr ⟨by rwa [hs], ?_⟩
    rw [hs, hpe, sideSector_edge_iff]
    change 0 < 1 - t.val ∧ 1 - t.val < 1
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem edgeMap_face_cases (s : Fin n × Fin 3) (z : edgeDiamond) {i : Fin n} {p : Triangle}
    (he : P.edgeMap s z = P.face i p) :
    (i = s.1 ∧ SideSector s.2 p) ∨
      (i = (P.pair s).1 ∧ SideSector (P.pair s).2 p) := by
  by_cases hz : 0 ≤ z.val.im
  · rw [P.edgeMap_upper s hz] at he
    exact P.face_eq_sector_cases (sheetTriangle_sector _ _) he
  · rw [P.edgeMap_lower s (le_of_not_ge hz)] at he
    have h := P.face_eq_sector_cases (sheetTriangle_sector _ _) he
    rw [P.involutive] at h
    exact h.symm

theorem edgeMap_coord_sector (s : Fin n × Fin 3) (p : Triangle) (hp : SideSector s.2 p) :
    P.edgeMap s ⟨triangleCoord (sideReparam s.2 p), (triangleCoord_mem_diamond _).mpr hp⟩ =
      P.face s.1 p := by
  rw [P.edgeMap_upper s (triangleCoord_im_nonneg _)]
  unfold edgeSheet
  congr 1
  apply (sideReparam s.2).injective
  apply triangleCoord_injective
  rw [sheetTriangle_coord, foldUpper_eq (triangleCoord_im_nonneg _)]

theorem edgeMap_coord_paired (s : Fin n × Fin 3) (p : Triangle)
    (hp : SideSector (P.pair s).2 p) :
    P.edgeMap s
      (diamondFlip ⟨triangleCoord (sideReparam (P.pair s).2 p),
        (triangleCoord_mem_diamond _).mpr hp⟩) = P.face (P.pair s).1 p := by
  rw [← P.edgeMap_pair_flip]
  have hflip : ∀ z : edgeDiamond, diamondFlip (diamondFlip z) = z := by
    intro z
    apply Subtype.ext
    simp [diamondFlip]
  rw [hflip]
  exact P.edgeMap_coord_sector _ p hp

end SidePairing
end CriticalFK.F01
