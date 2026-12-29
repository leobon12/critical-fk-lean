import CriticalFK.P2053Pair
import CriticalFK.P1314Walk

/-! P2053: a walk of S whose drawing is the set X is carried to a walk of S' with the same number of edges, and its drawing is the drawing in S moved by `push`. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P2053
open I01 P1856

namespace Pairing
variable {S S' : Scene} {δ : ℝ} {Z : Set ℂ} {X : Set ST1.Sphere} {τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)}

/-- The new name of an edge. -/
def code (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) (d : DartCode) : DartCode :=
  if h : ∃ j : Close S δ X, j.1 = (dartOf S.real.sample.1 d, false) then P1314.dartCode (τ' h.choose).1 else (0,false)

theorem code_lt (d : DartCode) : (code τ' d).1 < S'.real.sample.1 + 1 := by
  unfold code; split_ifs
  · exact P1314.dartCode_lt _
  · exact Nat.succ_pos _

/-- Both flags of the edge are near X. -/
def Seen (S : Scene) (δ : ℝ) (X : Set ST1.Sphere) (d : DartCode) : Prop :=
  (∃ j : Close S δ X, j.1 = (dartOf S.real.sample.1 d, false)) ∧ ∃ j : Close S δ X, j.1 = ST1.across S.map.1.val 0 (dartOf S.real.sample.1 d, false)

theorem seen_of {S : Scene} {δ : ℝ} {X : Set ST1.Sphere} (hδ : 0 < δ) (hf : S.Fine δ) {d : DartCode} {p : ST1.Triangle}
    (h : Scene.at S (dartOf S.real.sample.1 d, false) p ∈ X) : Seen S δ X d := by
  have h1 := hf _ _ (at_mem S (dartOf S.real.sample.1 d, false) p) _ (at_mem S (dartOf S.real.sample.1 d, false) (edgeTriangle 1))
  have h2 : Scene.at S (ST1.across S.map.1.val 0 (dartOf S.real.sample.1 d, false)) (edgeTriangle 1) = Scene.at S (dartOf S.real.sample.1 d, false) (edgeTriangle 1) :=
    congrArg S.real.placement (P368.side _ 0 _ _ (by simp [ST1.barycentric, edgeTriangle]))
  exact ⟨⟨⟨_, _, at_mem S _ (edgeTriangle 1), _, h, by linarith⟩, rfl⟩, ⟨⟨_, _, at_mem S _ (edgeTriangle 1), _, h, h2.symm ▸ h1.trans (by linarith)⟩, rfl⟩⟩

theorem code_spec {d : DartCode} (h : Seen S δ X d) : ∃ j : Close S δ X, j.1 = (dartOf S.real.sample.1 d, false) ∧
    dartOf S'.real.sample.1 (code τ' d) = (τ' j).1 := by
  refine ⟨h.1.choose, h.1.choose_spec, ?_⟩
  rw [code, dite_eq_left h.1, P1314.dartOf_code]

/-- The edge in S' is the moved edge. -/
theorem edge_push (H : Pairing S S' δ Z X τ') {d : DartCode} (h : Seen S δ X d) (u : ℝ) :
    edgeSpherePoint S'.real.sample.2.1 (code τ' d) u = lift τ' (edgeSpherePoint S.real.sample.2.1 d u) := by
  obtain ⟨j, hj, hc⟩ := code_spec (τ' := τ') h
  obtain ⟨k, hk⟩ := h.2
  have hjk := H.across j k 0 (by rw [hk, hj])
  unfold edgeSpherePoint
  by_cases hu : u ≤ 1/2
  · rw [ite_eq_left hu, ite_eq_left hu]
    refine Eq.trans ?_ (congrArg (lift τ') (congrArg (fun t => ST1.flagInclusion S.map.1.val t (edgeTriangle (2*u))) hj))
    exact (P1314.half_same _ _ _ hc _).trans (P1315.move_apply H.keeps j _).symm
  · rw [ite_eq_right hu, ite_eq_right hu]
    refine Eq.trans ?_ (congrArg (lift τ') (congrArg (fun t => ST1.flagInclusion S.map.1.val t (edgeTriangle (2-2*u))) hk))
    refine Eq.trans ?_ (P1315.move_apply H.keeps k _).symm
    exact P1314.half_same _ _ _ (by rw [hjk]; simp only [ST1.across, ite_true]; exact congrArg _ hc) _

theorem edge_flip {k : ℕ} (x : FiniteSample k) (d : DartCode) : edgeSpherePoint x (flipCode d) 0 = edgeSpherePoint x d 1 :=
  ((P502.liftEdge_zero x.1.1 (flipCode d)).trans (P502.liftEdge_one x.1.1 d).symm)

/-- The end of the edge in S'. -/
theorem flip_push (H : Pairing S S' δ Z X τ') {d : DartCode} (h : Seen S δ X d) :
    edgeSpherePoint S'.real.sample.2.1 (flipCode (code τ' d)) 0 = lift τ' (edgeSpherePoint S.real.sample.2.1 (flipCode d) 0) := by
  rw [edge_flip, edge_flip]; exact H.edge_push h 1

/-- The carried walk. -/
def walk (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) (w : WalkCode) : WalkCode := ⟨code τ' (w.at 0),w.steps.map (code τ')⟩

theorem at_lt {w : WalkCode} {i : ℕ} (h : i < w.steps.length) : w.at i = w.steps[i] := by
  simp [WalkCode.at, List.getElem?_eq_getElem h]

theorem walk_at {w : WalkCode} {i : ℕ} (h : i < w.steps.length) : (walk τ' w).at i = code τ' (w.at i) := by
  rw [at_lt h, at_lt (w := walk τ' w) (by simpa [walk] using h)]
  simp [walk]

theorem at_end {w : WalkCode} {n : ℕ} (h : w.steps.length = n + 1) : w.at w.steps.length = flipCode (w.at n) := by
  have h1 : w.steps ≠ [] := by intro e; simp [e] at h
  have h2 : w.at n = w.steps.getLast h1 := by
    rw [at_lt (by omega), List.getLast_eq_getElem]; congr 1; omega
  rw [h2]
  simp [WalkCode.at, List.getLast?_eq_getLast_of_ne_nil h1]

theorem walk_push (H : Pairing S S' δ Z X τ') (hδ : 0 < δ) (hf : S.Fine δ) {w : WalkCode} (hw : w.Valid S.real.sample.2.1)
    (hX : ∀ t ∈ Icc (0:ℝ) 1, S.real.placement (walkSpherePoint S.real.sample.2.1 w t) ∈ X) :
    (walk τ' w).Valid S'.real.sample.2.1 ∧
      ∀ t, S'.real.placement (walkSpherePoint S'.real.sample.2.1 (walk τ' w) t) = push τ' (S.real.placement (walkSpherePoint S.real.sample.2.1 w t)) := by
  have hl : (walk τ' w).steps.length = w.steps.length := by simp [walk]
  have hs : ∀ i, i < w.steps.length → Seen S δ X (w.at i) := fun i hi => by
    obtain ⟨h1, h2⟩ := P1314.walk_at (x := S.real.sample.2.1) w hi (u := 1/2) (by norm_num) (by norm_num)
    have h3 := hX _ h1
    rw [h2] at h3
    refine seen_of hδ hf (p := edgeTriangle (2*(1/2))) ?_
    rw [edgeSpherePoint, ite_eq_left le_rfl] at h3; exact h3
  have h0 : Seen S δ X (w.at 0) := by
    rcases Nat.eq_zero_or_pos w.steps.length with h | h
    · have h3 := hX 0 ⟨le_rfl, zero_le_one⟩
      have e : walkSpherePoint S.real.sample.2.1 w 0 = edgeSpherePoint S.real.sample.2.1 (w.at 0) 0 := by simp [walkSpherePoint]
      rw [e] at h3
      refine seen_of hδ hf (p := edgeTriangle (2*0)) ?_
      rw [edgeSpherePoint, ite_eq_left (by norm_num : (0:ℝ) ≤ 1/2)] at h3; exact h3
    · exact hs 0 h
  have hstart : (walk τ' w).at 0 = code τ' (w.at 0) := by
    rcases Nat.eq_zero_or_pos w.steps.length with h | h
    · have : w.steps = [] := List.eq_nil_of_length_eq_zero h
      simp [walk, WalkCode.at, this]
    · exact walk_at h
  -- the vertices
  have hv : ∀ i, i ≤ w.steps.length → edgeSpherePoint S'.real.sample.2.1 ((walk τ' w).at i) 0 = lift τ' (edgeSpherePoint S.real.sample.2.1 (w.at i) 0) := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · rw [walk_at h]; exact H.edge_push (hs i h) 0
    · rcases Nat.eq_zero_or_pos w.steps.length with h | h
      · rw [h, hstart]; exact H.edge_push h0 0
      · obtain ⟨n, hn⟩ : ∃ n, w.steps.length = n + 1 := ⟨w.steps.length - 1, by omega⟩
        have e1 := at_end (w := walk τ' w) (hl.trans hn)
        rw [hl] at e1
        rw [e1, at_end hn, walk_at (by omega)]
        exact H.flip_push (hs n (by omega))
  refine ⟨⟨code_lt _, ?_, ?_, ?_⟩, fun t => ?_⟩
  · intro d hd
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    exact code_lt _
  · rw [hstart]; rfl
  · intro i hi
    rw [hl] at hi
    apply P1314.vertex_component
    rw [← P1314.sphere_zero, ← P1314.sphere_zero, hv (i+1) hi, walk_at hi, H.flip_push (hs i hi)]
    have h1 := hw.2.2.2 i hi
    exact congrArg (lift τ') (((P502.liftEdge_zero S.real.sample.2.1.1.1 _).trans (congrArg (ST1.vertexPoint S.map.1.val) h1)).trans
      (P502.liftEdge_zero S.real.sample.2.1.1.1 _).symm)
  · rw [push, Homeomorph.symm_apply_apply]
    refine congrArg S'.real.placement ?_
    have he : (walk τ' w).steps.isEmpty = w.steps.isEmpty := by simp [walk]
    unfold walkSpherePoint
    rw [he, hl]
    by_cases h2 : w.steps.isEmpty = true ∨ t ≤ 0
    · rw [ite_eq_left h2, ite_eq_left h2]; exact hv 0 (Nat.zero_le _)
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : 1 ≤ t
      · rw [ite_eq_left h3, ite_eq_left h3]; exact hv _ le_rfl
      · rw [ite_eq_right h3, ite_eq_right h3]
        push Not at h2 h3
        have hN : (0:ℝ) < w.steps.length := by
          have : w.steps ≠ [] := by simpa [List.isEmpty_iff] using h2.1
          exact_mod_cast List.length_pos_iff.mpr this
        have hi : ⌊t * w.steps.length⌋₊ < w.steps.length := (Nat.floor_lt (by nlinarith [h2.2])).mpr (by nlinarith)
        rw [walk_at hi]; exact H.edge_push (hs _ hi) _

end Pairing
end CriticalFK.P2053
