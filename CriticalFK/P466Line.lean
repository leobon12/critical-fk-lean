import CriticalFK.S44StatementsMap
import CriticalFK.P431Coupling
import CriticalFK.P213Field
import CriticalFK.P227NearTarget
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N7_4FinI

/-! P466: the level lines of one field towards two targets, in the half-plane: `target_ready` for the trunk word and the targets `±1`; and the
passage from "beginnings of curves" to changes of the clock. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
attribute [-instance] IGBlueprint.curveTopology
open S44
open P431 (trunk trunk_legal trunk_ready ord4)

theorem retarget_one : trunk.retarget 4 1 = ⟨[(0, -1), (-1, 0)], [(0, -1)]⟩ := by
  have hr : trunk.right = [(0, -1)] := rfl
  have hl : trunk.left = [(0, -1)] := rfl
  have t1 : trunk.total .left = -1 := N7_1.total_adj_left _ _
  have t2 : trunk.total .right = -1 := N7_1.total_adj_right _ _
  have f1 : (([(0, -1)] : Marks).filter fun x => (1 : ℝ) < x.1) = [] := by
    rw [List.filter_singleton, decide_eq_false (by norm_num)]; rfl
  have f2 : (([(0, -1)] : Marks).filter fun x => x.1 < (1 : ℝ)) = [(0, -1)] := by
    rw [List.filter_singleton, decide_eq_true (by norm_num)]; rfl
  unfold Word.retarget Word.positiveTarget
  rw [ite_eq_left (by norm_num), hr, hl, f1, f2]
  unfold Word.balance
  rw [t1, t2]
  norm_num

theorem retarget_one_legal : (trunk.retarget 4 1).legal ∧ ∀ (s : Side) (r : ℝ), 0 ≤ r → (trunk.retarget 4 1).cum s r = trunk.cum s r := by
  rw [retarget_one]
  have hr (r : ℝ) (hr : 0 ≤ r) : (⟨[(0, -1), (-1, 0)], [(0, -1)]⟩ : Word).cum .right r = -1 := by
    show (∑ i : Fin 1, if |(([(0, -1)] : Marks).get i).1| ≤ r then (([(0, -1)] : Marks).get i).2 else 0) = _
    rw [Fin.sum_univ_one]; simp [hr]
  have hl (r : ℝ) (hr : 0 ≤ r) : (⟨[(0, -1), (-1, 0)], [(0, -1)]⟩ : Word).cum .left r = -1 := by
    show (∑ i : Fin 2, if |(([(0, -1), (-1, 0)] : Marks).get i).1| ≤ r then (([(0, -1), (-1, 0)] : Marks).get i).2 else 0) = _
    rw [Fin.sum_univ_two]; simp [hr]
  refine ⟨⟨⟨fun (i j : Fin 2) h => ?_, fun (i : Fin 2) => ?_, fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_⟩, fun s r h => ?_⟩, fun s r h => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact le_refl (0 : ℝ)
    · exact (by norm_num : (-1 : ℝ) ≤ 0)
    · exact absurd h (Nat.not_succ_le_zero 0)
    · exact le_refl (-1 : ℝ)
  · fin_cases i
    · exact le_refl (0 : ℝ)
    · exact (by norm_num : (-1 : ℝ) ≤ 0)
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)
  · cases s
    · rw [hl r h]; norm_num
    · rw [hr r h]; norm_num
  · rw [N3_2.cum_adjacent_side _ _ s h]
    cases s
    · exact hl r h
    · exact hr r h

/-- The targets `1`, `-1`. -/
theorem retarget_good {e : ℝ} (he : e = 1 ∨ e = -1) : (trunk.retarget 4 e).legal ∧
    ∀ (s : Side) (r : ℝ), 0 ≤ r → (trunk.retarget 4 e).cum s r = trunk.cum s r := by
  rcases he with rfl | rfl
  · exact retarget_one_legal
  · exact P431.retarget_legal

/-- The line depends only on the heights. -/
theorem graph_retarget {e : ℝ} (he : e = 1 ∨ e = -1) : graphPath 4 (trunk.retarget 4 e) = line := by
  have hk : (0 : ℝ) < 4 := by norm_num
  obtain ⟨h1, h2⟩ := retarget_good he
  have e1 := N14_1.heights_eq_of_cum (k := 4) h1.1 trunk_legal.1 h2
  have e2 : N7_4Fin.can 4 (trunk.retarget 4 e) = N7_4Fin.can 4 trunk := by rw [N7_4Fin.can_eq, N7_4Fin.can_eq, e1]
  calc graphPath 4 (trunk.retarget 4 e) = graphPath 4 (N7_4Fin.can 4 (trunk.retarget 4 e)) := (N72_2Fin.Leg.can_graph hk h1.1).symm
    _ = graphPath 4 trunk := by rw [e2, N72_2Fin.Leg.can_graph hk trunk_legal.1]
    _ = line := rfl

theorem law_target {e : ℝ} (he : e = 1 ∨ e = -1) : zeroLaw.map (targetField 4 e) = zeroLaw := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have h0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := retarget_good he
  have e1 := N14_1.heights_eq_of_cum (k := 4) h1.1 trunk_legal.1 h2
  have e2 : N7_4Fin.can 4 (trunk.retarget 4 e) = N7_4Fin.can 4 trunk := by rw [N7_4Fin.can_eq, N7_4Fin.can_eq, e1]
  have h := N49_3Fin.target_law hk trunk_legal.1 h0
  rw [← N72_2Fin.Leg.can_field hk h1.1, e2, N72_2Fin.Leg.can_field hk trunk_legal.1, show trunk.field 4 = zeroLaw from P213.lineWord_field] at h
  exact h

/-- **The line of `h` seen from the target `e` begins like the line of `h`.** -/
theorem ae_target {e : ℝ} (he : e = 1 ∨ e = -1) : ∀ᵐ h ∂zeroLaw, ∀ T ∈ unitInterval,
    (∀ t ∈ Icc 0 T, (line (targetField 4 e h)).run t ≠ pole ∧ ∀ y : ℝ, (line (targetField 4 e h)).run t = realPt y → 0 < e * (y + e)) →
      (((line (targetField 4 e h)).part 0 T).map (targetMap e)).Prefix (line h) := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have h0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have h := N72_7Fin.Fot.target_ready hk trunk_ready h0 (N5_2.ready_of_legal (retarget_good he).1)
  rw [graph_retarget he, show trunk.field 4 = zeroLaw from P213.lineWord_field] at h
  exact h

/-! ## Clocks -/

/-- On `[0,S]` the path `B` runs through the image of `A`, with a change of time. -/
def Fw (A B : ℝ → Sph) (f : Sph → Sph) (S : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 S) ∧ θ '' Icc 0 S = Icc 0 (θ S) ∧ θ S ∈ Icc (0 : ℝ) 1 ∧ ∀ t ∈ Icc 0 S, B (θ t) = f (A t)

theorem fw_of_part {A B : Curve} {f : SphereMap} {S : ℝ} (hS : S ∈ Icc (0 : ℝ) 1) (hA : A.Simple) (hB : B.Simple) (hf : Continuous f)
    (hi : InjOn f (A.run '' Icc 0 S)) (h : ∀ T ∈ Icc 0 S, ((A.part 0 T).map f).Prefix B) : Fw A.run B.run f S := by
  choose! θ hθ e using h
  have hSS : ∀ T ∈ Icc 0 S, T ∈ Icc (0 : ℝ) 1 := fun T hT => ⟨hT.1, hT.2.trans hS.2⟩
  have e1 : ∀ T ∈ Icc 0 S, B.run (θ T) = f (A.run T) := fun T hT => by
    rw [← N1_1J.part_finish B 0 (θ T), e T hT, N6_3Fin.map_finish_of hf, N1_1J.part_finish]
  have e2 : ∀ T ∈ Icc 0 S, B.run '' Icc 0 (θ T) = f '' (A.run '' Icc 0 T) := fun T hT => by
    rw [← N49_3Fin.trace_part B (hθ T hT), e T hT, N6_3Fin.map_trace_of hf, N49_3Fin.trace_part A (hSS T hT)]
  have hm : StrictMonoOn θ (Icc 0 S) := by
    intro s hs t ht hst
    have h1 : B.run (θ s) ∈ B.run '' Icc 0 (θ t) := by
      rw [e2 t ht, e1 s hs]; exact ⟨_, ⟨s, ⟨hs.1, hst.le⟩, rfl⟩, rfl⟩
    obtain ⟨r, hr, e3⟩ := h1
    have h2 : r = θ s := hB ⟨hr.1, hr.2.trans (hθ t ht).2⟩ (hθ s hs) e3
    refine lt_of_le_of_ne (h2 ▸ hr.2) fun k => ?_
    have h3 : f (A.run s) = f (A.run t) := by rw [← e1 s hs, ← e1 t ht, k]
    exact hst.ne (hA (hSS s hs) (hSS t ht) (hi ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ h3))
  have hSm : S ∈ Icc 0 S := ⟨hS.1, le_rfl⟩
  refine ⟨θ, hm, Subset.antisymm ?_ fun t ht => ?_, hθ S hSm, e1⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hθ t ht).1, hm.monotoneOn ht hSm ht.2⟩
  · have h1 : B.run t ∈ B.run '' Icc 0 (θ S) := ⟨t, ht, rfl⟩
    rw [e2 S hSm] at h1
    obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := h1
    exact ⟨r, hr, hB (hθ r hr) ⟨ht.1, ht.2.trans (hθ S hSm).2⟩ ((e1 r hr).trans h2)⟩

/-- The image of a whole curve. -/
theorem fw_map {A : Curve} {f : SphereMap} (hA : A.Simple) (hB : (A.map f).Simple) (hf : Continuous f) (hi : Function.Injective f) {S : ℝ}
    (hS : S ∈ Icc (0 : ℝ) 1) : Fw A.run (A.map f).run f S := by
  refine fw_of_part hS hA hB hf hi.injOn fun T hT => ?_
  obtain ⟨φ, -, h2, -, -, -, h6⟩ := N77_3Fin.Sup.map_clock (c := A) hf.continuousOn
  have hT' : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1, hT.2.trans hS.2⟩
  exact ⟨φ T, h2 hT', (h6 T hT').symm⟩

theorem Fw.comp {A B C : ℝ → Sph} {f g : Sph → Sph} {S : ℝ} {θ : ℝ → ℝ} (hm : StrictMonoOn θ (Icc 0 S)) (hi : θ '' Icc 0 S = Icc 0 (θ S))
    (e : ∀ t ∈ Icc 0 S, B (θ t) = f (A t)) (h : Fw B C g (θ S)) : Fw A C (g ∘ f) S := by
  obtain ⟨η, n1, n2, n3, n4⟩ := h
  have hmt : MapsTo θ (Icc 0 S) (Icc 0 (θ S)) := fun t ht => hi ▸ mem_image_of_mem θ ht
  refine ⟨η ∘ θ, n1.comp hm hmt, by rw [image_comp, hi, n2]; rfl, n3, fun t ht => ?_⟩
  show C (η (θ t)) = g (f (A t))
  rw [n4 _ (hmt ht), e t ht]

end CriticalFK.P466
