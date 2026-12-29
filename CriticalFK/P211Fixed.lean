import CriticalFK.P211Prop
import CriticalFK.P211Crosscuts
import CriticalFK.P212Final

/-! P211: almost every field in a bounded Jordan domain has the facts of `Nice`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical NNReal
namespace CriticalFK.P211
open S10

theorem closure_hit {S : Set ℂ} (n : ℕ) :
    (closure S ∩ (P201.bl n : Set ℂ)).Nonempty ↔ (S ∩ (P201.bl n : Set ℂ)).Nonempty := by
  constructor
  · rintro ⟨z, hz, hn⟩
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (P201.bl n).isOpen hn
    exact ⟨w, hw', hw⟩
  · rintro ⟨z, hz, hn⟩; exact ⟨z, subset_closure hz, hn⟩

theorem sg_cases (b : Bool) : sg b = -1 ∨ sg b = 1 := by cases b <;> simp [sg]

theorem dw_of {V : Window} (hV : IsJordanWindow V) : DW V := ⟨P212.isDirichlet_of_jordan hV, hV.2⟩

theorem ae_two (h1 : U6_1a) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Two (rootNode V d k) := by
  have h0 := P202.heightGap_pos'
  have hD := dw_of hV
  filter_upwards [good_of_map hD (h1.1.1 V hD.1 (d * heightGap) _ _ h0 h0 (by linarith)),
    good_of_map hD (h1.1.1 V hD.1 (d * heightGap) (2 * heightGap) (2 * heightGap) (by linarith)
      (by linarith) (by linarith))] with k h2 h3
  exact ⟨h2, h3⟩

theorem ae_sel (h2 : U6_2a) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Sel (rootNode V d k) := by
  have h0 := P202.heightGap_pos'
  filter_upwards [h2 V hV d _ Measure.AbsolutelyContinuous.rfl] with k hk b n
  have h3 := hk.1 (sg b) (sg_cases b)
  show ((asymmetricLayer V d (sg b) k).trace ∩ _).Nonempty ↔ _
  rw [← h3]
  unfold selectiveFullTrace filledTrace
  rw [closure_hit]
  constructor
  · rintro ⟨z, hz | hz, hn⟩
    · exact Or.inl ⟨z, hz, hn⟩
    · obtain ⟨j, ⟨hj, hl⟩, hz⟩ := mem_iUnion₂.1 hz
      have hm : (ch (rootNode V d k) j).mean = d + sg b := by
        show (halfLayer V d k).label j / heightGap = _
        rw [hl]; field_simp
      refine Or.inr ⟨j, hj, hm, z, ?_, hn⟩
      show z ∈ (fullLayer _ (ch (rootNode V d k) j).mean _).trace
      rw [hm]; exact hz
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, hm, z, hz, hn⟩)
    · exact ⟨z, Or.inl hz, hn⟩
    · have hm' : (halfLayer V d k).label j / heightGap = d + sg b := hm
      refine ⟨z, Or.inr (mem_iUnion₂.2 ⟨j, ⟨hj, ?_⟩, ?_⟩), hn⟩
      · rw [← hm']; field_simp
      · have hz' : z ∈ (fullLayer (ch (rootNode V d k) j).domain (ch (rootNode V d k) j).mean
          (ch (rootNode V d k) j).field).trace := hz
        rw [hm] at hz'; exact hz'

theorem ae_comp (h1 : U6_1a) (h2 : U6_2a) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Comp2 (rootNode V d k) := by
  filter_upwards [h2 V hV d _ Measure.AbsolutelyContinuous.rfl, (D6_6_kernel_of h1 h2 V hV d).2, ae_two h1 hV d]
    with k hk hD hT n
  have h3 := hk.2.1 1
  show ((fullLayer V d k).trace ∩ _).Nonempty ↔ _
  rw [← h3]
  unfold completedHalfLayers drawnHalfLayers
  have hroot : (sweepNode V d k []).present = true ∧ (sweepNode V d k []).active = true := ⟨rfl, rfl⟩
  have hlive1 : ∀ j, CellIndex V (halfLayer V d k) j →
      (sweepNode V d k [j]).present = true ∧ (sweepNode V d k [j]).active = true := fun j hj => by
    have hp : (sweepNode V d k [j]).present = true := decide_eq_true ⟨rfl, rfl, hj⟩
    have hm : (sweepNode V d k [j]).mean = d - 1 ∨ (sweepNode V d k [j]).mean = d + 1 := hD.1 [] j hp
    refine ⟨hp, decide_eq_true ⟨⟨rfl, rfl, hj⟩, fun h => ?_, fun h => ?_⟩⟩
    · have h' : (sweepNode V d k [j]).mean = d - 2 := h
      rw [h'] at hm; rcases hm with h | h <;> linarith
    · have h' : (sweepNode V d k [j]).mean = d + 2 := h
      rw [h'] at hm; rcases hm with h | h <;> linarith
  rw [closure_hit]
  constructor
  · rintro ⟨z, hz | hz, hn⟩
    · obtain ⟨z, hz, hn⟩ := (closure_hit n).1 ⟨z, hz, hn⟩
      rcases hz with hz | hz
      · exact Or.inl ⟨z, hT.A.frontier hz, hn⟩
      · obtain ⟨a, ha, hl, hz⟩ := by simpa only [mem_iUnion] using hz
        match a, ha with
        | [], _ => exact Or.inl ⟨z, hz, hn⟩
        | [j], _ =>
          have hj : CellIndex V (halfLayer V d k) j := (of_decide_eq_true hl.1 : _ ∧ _ ∧ _).2.2
          exact Or.inr ⟨j, hj, Or.inl ⟨z, hz, hn⟩⟩
    · obtain ⟨a, ha, hl, hz⟩ := by simpa only [mem_iUnion] using hz
      match a, ha with
      | [j, i], _ =>
        have h5 := (of_decide_eq_true hl.1 : _ ∧ _ ∧ _)
        have hj : CellIndex V (halfLayer V d k) j := (of_decide_eq_true h5.1 : _ ∧ _ ∧ _).2.2
        exact Or.inr ⟨j, hj, Or.inr ⟨i, h5.2.2, hD.2.2 [j, i] ⟨1, rfl⟩ hl.1 hl.2, z, hz, hn⟩⟩
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, ⟨z, hz, hn⟩ | ⟨i, hi, hm, z, hz, hn⟩⟩)
    · refine ⟨z, Or.inl (subset_closure (Or.inr ?_)), hn⟩
      simp only [mem_iUnion]
      exact ⟨[], by simp, hroot, hz⟩
    · refine ⟨z, Or.inl (subset_closure (Or.inr ?_)), hn⟩
      simp only [mem_iUnion]
      exact ⟨[j], by simp, hlive1 j hj, hz⟩
    · refine ⟨z, Or.inr ?_, hn⟩
      simp only [mem_iUnion]
      have hl := hlive1 j hj
      have hm' : (sweepNode V d k [j, i]).mean = d := hm
      refine ⟨[j, i], by simp, ⟨decide_eq_true ⟨hl.1, hl.2, hi⟩, decide_eq_true ⟨⟨hl.1, hl.2, hi⟩, ?_, ?_⟩⟩, hz⟩
      · show (sweepNode V d k [j, i]).mean ≠ _
        rw [hm']; intro h; linarith
      · show (sweepNode V d k [j, i]).mean ≠ _
        rw [hm']; intro h; linarith

theorem not_sub_of {V E : Window} {u : ℂ} (hu : u ∈ closure (points E)) (hV : u ∉ points V) {k : ℕ}
    (hk : u ∈ (P201.bl k : Set ℂ)) : ¬ closure (points (E ⊓ P201.bl k)) ⊆ points V := fun hs => by
  refine hV (hs ?_)
  have := (P201.bl k).isOpen.inter_closure ⟨hk, hu⟩
  rwa [inter_comm] at this

theorem ae_fan (h3 : L6_5) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Reach (rootNode V d k) ∧ Link (rootNode V d k) := by
  have h0 := P202.heightGap_pos'
  obtain ⟨x, y, hxy⟩ := P212.exists_ordinary hV
  filter_upwards [h3.1.fixed hV d (fun _ => x) (fun _ => y) fun _ => hxy,
    h3.2.1.fixed hV d (fun _ => x) (fun _ => y) fun _ => hxy] with k hc hi
  have F := family_of_fan (hc 0).1
  have hT : total (onSphere V) (fanExcursions V (fan V d x y k)) = pt '' (halfLayer V d k).trace := hi.1 0
  refine ⟨fun n hn hs => ?_, fun b n hbn hz => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := (hi.2.2.1 n hn).2
    exact (P212.mem_fr.1 hz').2 (hs hz)
  · obtain ⟨z, hz, hzn⟩ := hz
    obtain ⟨a, ha, hza⟩ := F.mem_openTrace ⟨z, hbn hzn, rfl⟩ (hT ▸ ⟨z, hz, rfl⟩)
    obtain ⟨i, hi1, hl, hfr⟩ := hi.2.2.2 0 a ha (sg b) (sg_cases b)
    have hcr := F.cross a ha
    have hne : a.start ≠ a.finish := fun e => by
      have := hcr.1 (by simp : (0 : ℝ) ∈ unitInterval) (by simp : (1 : ℝ) ∈ unitInterval) e
      norm_num at this
    obtain ⟨u, hu, eu⟩ := hfr (start_mem a)
    obtain ⟨w, hw, ew⟩ := hfr (finish_mem a)
    have huV : u ∉ points V := fun h => disjoint_left.1 (off_frontier F.isOpen) ⟨u, h, rfl⟩ (eu ▸ hcr.2.2.1)
    have hwV : w ∉ points V := fun h => disjoint_left.1 (off_frontier F.isOpen) ⟨w, h, rfl⟩ (ew ▸ hcr.2.2.2)
    have huw : 0 < dist u w := dist_pos.2 fun e => hne (by rw [← eu, ← ew, e])
    obtain ⟨p, hp1, hp2⟩ := P201.exists_bl (isOpen_ball (x := u) (ε := dist u w / 3)) (mem_ball_self (by positivity))
    obtain ⟨q, hq1, hq2⟩ := P201.exists_bl (isOpen_ball (x := w) (ε := dist u w / 3)) (mem_ball_self (by positivity))
    refine ⟨i, p, q, hi1, ?_, ?_, ?_, not_sub_of hu.1 huV hp1, not_sub_of hw.1 hwV hq1⟩
    · show (halfLayer V d k).label i / heightGap = _
      rw [hl]; show _ = d + sg b; field_simp
    · obtain ⟨z', hz', e⟩ := hfr (openTrace_subset a hza)
      have : z' = z := P202.pt_inj e
      subst this
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hz'.1 _ (P201.bl n).isOpen hzn
      obtain ⟨m, hm⟩ := exists_rat_mem ((P201.bl n).isOpen.inter (cell V (halfLayer V d k) i).isOpen) ⟨v, hv, hv'⟩
      exact ⟨m, hm.2, hm.1⟩
    · refine disjoint_left.2 fun v hv hv' => ?_
      have h4 := closure_ball_subset_closedBall (closure_mono hp2 hv)
      have h5 := closure_ball_subset_closedBall (closure_mono hq2 hv')
      rw [mem_closedBall] at h4 h5
      have := dist_triangle_left u w v
      linarith

theorem ae_kids (h1 : U6_1a) (h3 : L6_5) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Kids (rootNode V d k) := by
  have h0 := P202.heightGap_pos'
  have hn := ae_all_iff.2 fun a : List ℕ => P212.nodes_all h1 (P212.jordan_cells h3) d Two
    (fun Ω _ V h N hh _ hN => meas_two h1.1 hh hN) (fun V hV d => ae_two h1 hV d) a V hV d
  filter_upwards [hn, ae_two h1 hV d] with k hk hT j hj
  have hl := hT.A.lab j hj
  have hm : (nextHalf d (rootNode V d k) j).mean ≠ d - 2 ∧ (nextHalf d (rootNode V d k) j).mean ≠ d + 2 := by
    have e : (nextHalf d (rootNode V d k) j).mean * heightGap = (HL (rootNode V d k)).label j :=
      div_mul_cancel₀ _ h0.ne'
    have e2 : (rootNode V d k).mean = d := rfl
    rw [e2] at hl
    constructor <;> intro h <;> rw [h] at e <;> rcases hl with h' | h' <;> rw [h'] at e <;> nlinarith
  have hp : (nextHalf d (rootNode V d k) j).present = true := decide_eq_true ⟨rfl, rfl, hj⟩
  have ha : (nextHalf d (rootNode V d k) j).active = true := decide_eq_true ⟨⟨rfl, rfl, hj⟩, hm⟩
  have h5 := hk [j] hp ha
  refine ⟨⟨h5.1, h5.2⟩, fun i hi hmi => ?_⟩
  have hmi' : (nextHalf d (nextHalf d (rootNode V d k) j) i).mean = d := hmi
  have hp' : (nextHalf d (nextHalf d (rootNode V d k) j) i).present = true := decide_eq_true ⟨hp, ha, hi⟩
  have ha' : (nextHalf d (nextHalf d (rootNode V d k) j) i).active = true :=
    decide_eq_true ⟨⟨hp, ha, hi⟩, fun h => by
      have h' : (nextHalf d (nextHalf d (rootNode V d k) j) i).mean = d - 2 := h
      rw [hmi'] at h'; linarith, fun h => by
      have h' : (nextHalf d (nextHalf d (rootNode V d k) j) i).mean = d + 2 := h
      rw [hmi'] at h'; linarith⟩
  have h6 := hk [j, i] hp' ha'
  exact ⟨h6.1, h6.2⟩

theorem ae_nice (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) {V : Window}
    (hV : IsJordanWindow V) (d : ℝ) : ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Nice (rootNode V d k) := by
  have hD := P212.isDirichlet_of_jordan hV
  filter_upwards [ae_two h1 hV d, P212.rimAvoidance_of h1 h2 h3 V hV d, ae_fan h3 hV d, ae_comp h1 h2 hV d, ae_sel h2 hV d,
    ae_all_iff.2 fun z : ℤ => fullLayer_shift h1 hD d (4 * z),
    ae_reads (P202.admissible_of_dirichlet hD) (d * heightGap), ae_kids h1 h3 hV d] with k a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨a1, a2, a3.1, a3.2, a4, a5, fun z n => ?_, a7, a8⟩
  have := a6 z
  unfold Hit
  show ((fullLayer V (d + 4 * z) (shift k (4 * z * heightGap))).trace ∩ _).Nonempty ↔ _
  rw [this]; rfl

end CriticalFK.P211
