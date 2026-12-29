import CriticalFK.P1761Final
import CriticalFK.P1587Measurable
import CriticalFK.P1855Geo

/-! P1855: **almost every exploration of a free surface lies in a good set** (`goodSet_of`): places are codes, positive disks have a rim and a fresh source
(read from the discrete surface by `P1761`), cells are nested (`nest_of`), and sizes and branches are read locally. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 S10 S11 P1864 P1832
open K13 (IsExploration Input Data Realizes Met caller rootCaller placed nodeAt sourceOf OnSphere)

/-- The part of `Typical` which is a property of the input. -/
def Sane (v : Input) : Prop := (∀ a i, v.2.2 a i = decide (placed v a ∩ K13.ballUnion i).Nonempty) ∧
  ∀ a p, a ≠ [] → a ≠ [0] → nodeAt v a = some p → p.2.1 = true → 0 < P598.perimOf p ∧ sourceOf p ≠ 0

theorem coded_measurable : MeasurableSet {v : Input | ∀ a i, v.2.2 a i = decide (placed v a ∩ K13.ballUnion i).Nonempty} := by
  have m := P1602.chartCells_measurable .sphere
  have e : {v : Input | ∀ a i, v.2.2 a i = decide (placed v a ∩ K13.ballUnion i).Nonempty} = {v : Input | v.2.2 = chartCells .sphere v} := by
    ext v
    have h : chartCells .sphere v = fun a i => decide (placed v a ∩ K13.ballUnion i).Nonempty := by
      funext a i
      unfold chartCells
      have : (gaugeMap .sphere v.2.1.1.1 '' cellSet v a) = placed v a := by simp [gaugeMap, cellSet, placed]; rfl
      rw [this]; rfl
    rw [mem_ofPred_eq, mem_ofPred_eq, h]
    exact ⟨fun g => funext fun a => funext fun i => g a i, fun g a i => congrFun (congrFun g a) i⟩
  rw [e]
  exact measurableSet_eq_fun measurable_snd.snd m

/-- Positive nodes without a rim, or with the source in the touching point. -/
def poor : Set S12.PrimaryNode := {p | p.2.1 = true ∧ ¬(0 < P598.perimOf p ∧ sourceOf p ≠ 0)}

theorem source_measurable : Measurable fun p : S12.PrimaryNode => sourceOf p := measurable_snd.snd.snd.fst

theorem poor_measurable : MeasurableSet poor :=
  (measurable_snd.fst (measurableSet_singleton true)).inter
    ((measurableSet_lt measurable_const P1587.perim_measurable).inter (source_measurable (measurableSet_singleton 0)).compl).compl

theorem poor_iff (v : Input) (a : S12.Address) : v.1 a ∈ (Sum.inr '' poor)ᶜ ↔ ∀ p, nodeAt v a = some p → p.2.1 = true → 0 < P598.perimOf p ∧ sourceOf p ≠ 0 := by
  constructor
  · intro h p h3 h4
    by_contra hn
    refine h ⟨p, ⟨h4, hn⟩, ?_⟩
    unfold nodeAt at h3
    cases h5 : v.1 a with
    | inl u => rw [h5] at h3; simp at h3
    | inr u => rw [h5] at h3; simp only [Option.some.injEq] at h3; rw [h3]
  · rintro h ⟨p, ⟨hp, hn⟩, e⟩
    exact hn (h p (by unfold nodeAt; rw [← e]) hp)

theorem sane_measurable : MeasurableSet {v : Input | Sane v} := by
  refine coded_measurable.inter ?_
  have e : {v : Input | ∀ a p, a ≠ [] → a ≠ [0] → nodeAt v a = some p → p.2.1 = true → 0 < P598.perimOf p ∧ sourceOf p ≠ 0} =
      ⋂ a : S12.Address, {v : Input | a ≠ [] → a ≠ [0] → v.1 a ∈ (Sum.inr '' poor)ᶜ} := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq, poor_iff]
    exact forall_congr' fun a => ⟨fun h h1 h2 p => h p h1 h2, fun h p h1 h2 => h h1 h2 p⟩
  change MeasurableSet {v : Input | ∀ a p, a ≠ [] → a ≠ [0] → nodeAt v a = some p → p.2.1 = true → 0 < P598.perimOf p ∧ sourceOf p ≠ 0}
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  by_cases h1 : a = []
  · simp [h1]
  by_cases h2 : a = [0]
  · simp [h2]
  simp only [ne_eq, h1, h2, not_false_eq_true, forall_const]
  exact ((measurable_pi_apply a).comp measurable_fst) (measurableSet_inr_image.2 poor_measurable).compl

theorem sane_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hC : S02.T1_1) (h9 : S08.P5_9) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface .free x) : ∀ᵐ v ∂inputLaw x, Sane v := by
  refine (ae_map_iff (K13.surface_input hx).2 sane_measurable).2 ?_
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [P1761.sound_ae h1 h3 hC h9 hx, P1761.gap_ae (.inl hp)] with ω H hg
  refine ⟨fun a i => ?_, fun a p ha ha' hn hs => ?_⟩
  · refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff]
    constructor
    · intro h
      obtain ⟨z, hz, hz'⟩ := of_decide_eq_true h
      exact ⟨z, fun k hk => decide_eq_true ⟨z, hz, hk⟩, hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact hz i hz'
  · have hv : (x.primary.limit ω).tree a = .inr p := by
      have h : nodeAt (surfaceInput x ω) a = some p := hn
      unfold nodeAt at h
      change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some p at h
      revert h
      cases (x.primary.limit ω).tree a <;> simp
    exact ⟨P1761.perim_pos H.fine hv, P1761.source_ne H.fine hg ha ha' hv hs⟩

/-! ### The good set -/

theorem goodSet_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hT : S02.T1_1) (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1)
    (hs : S43.U6_1a_signs) (h5 : S44.P5_3) (hl : S44.Q13_loops) (hm : S44.Q13_meet) (hd : S44.Q13_dense) (hc : S44.Q17_clock)
    (hJ : S44.R_jumpNodes) (hy : S44.Q13_layer) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) : ∃ S, GoodSet S ∧ ∀ᵐ r ∂(inputLaw x ⊗ₘ q), r ∈ S := by
  have hP := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  have hK := hq.markov
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  obtain ⟨A, a1, a2⟩ := SizesLocal_of h5 hl hm hd hc _ q hP hΛ hq
  obtain ⟨B, b1, b2⟩ := BranchLocal_of hC h9 h6 hJ hy hs _ q hP hΛ hq
  have hf : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n k, Met r.2.1 n → P1863.Fair (P1863.seen r.2.1 n k) := ae_all_iff.2 fun n => ae_all_iff.2 fun k => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n k (P1863.ae_fair h5 hl hm hd hc)
    exact hY.mono fun r h m => (h m).2
  have hv : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Sane r.1 := by
    have h := sane_ae h1 h3 hT h9 hx
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
    change ∀ᵐ v ∂(inputLaw x ⊗ₘ q).fst, Sane v
    rwa [Measure.fst_compProd]
  refine ⟨A ∩ B ∩ {r | Seen r ∧ Typical r}, ⟨fun r h => h.2.2, fun r h r' h' => a2 r h.1.1 r' h'.1.1, fun r h r' h' => b2 r h.1.2 r' h'.1.2, fun r h n hn h0 => ?_⟩, ?_⟩
  · obtain ⟨-, V, t, -, -, -, hV, e, -⟩ := region_side h.2.1 hn h0
    have hS := P209.sides hV t
    rw [e]
    exact (P1761.interior_side hS).antisymm (interior_maximal subset_closure hS.openA)
  · filter_upwards [a1, b1, seen_ae hC h6 hΛ hq, P1889.good_draw H h9 hΛ hq, hf, hv] with r a b s g f v
    refine ⟨⟨a, b⟩, s, g.shown, fun V hV hcore => ?_, v.1, v.2⟩
    obtain ⟨w, hw, hP⟩ := g.painted
    exact nest_of s ⟨g.shown, f⟩ (root_side s g.shown hw hP g.marked) hV hcore

end CriticalFK.P1855
