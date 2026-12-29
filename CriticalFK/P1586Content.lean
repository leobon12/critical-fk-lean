import CriticalFK.P1432Plan
import CriticalFK.P1602Frame
import CriticalFK.P591Reading
import GMCTilings.Skorokhod.Discretize

/-! P1586: what an input shows below one caller: its tree and the places of its cells. Two inputs which show the same
below two isolated disks share a child in the sense of `P1432.SharedChild`. All readings are Borel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1586
open I01 P1432

/-- Tree below a caller, and which unions of balls the true cells below it meet. -/
abbrev Content := S12.PrimaryInput × Placements

/-- Code of the true cell b (`P598.core`, not the possibly larger limit cell) in the chart `marks`. -/
def coreCode (v : SurfaceInput) : Placements := fun b i => decide (P598.core .marks v b ∩ ballUnion i).Nonempty

def content (v : SurfaceInput) (a : S12.Address) : Content :=
  (P598.treeBelow a v.1,fun e => coreCode v (P598.below' a e))

/-! ### Closed sets and their codes -/

theorem core_closed (g : ReadChart) (v : SurfaceInput) (a : S12.Address) : IsClosed (P598.core g v a) :=
  (gaugeMap g v.2.1.1.1).isClosedMap _ (isClosed_iInter fun _ => isClosed_closure)

theorem mem_of_code {C : Set ST1.Sphere} (hC : IsClosed C) (z : ST1.Sphere) :
    z ∈ C ↔ ∀ i, z ∈ ballUnion i → (C ∩ ballUnion i).Nonempty := by
  refine ⟨fun h i hi => ⟨z,h,hi⟩, fun h => ?_⟩
  by_contra hz
  obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hC.isOpen_compl (singleton_subset_iff.2 hz)
  obtain ⟨w,hw,hw'⟩ := h i (h1 rfl)
  exact h2 hw' hw

theorem core_eq_of_code {v w : SurfaceInput} {b c : S12.Address} (h : coreCode v b = coreCode w c) :
    P598.core .marks v b = P598.core .marks w c := by
  ext z
  rw [mem_of_code (core_closed _ _ _), mem_of_code (core_closed _ _ _)]
  exact forall_congr' fun i => imp_congr_right fun _ => decide_eq_decide.1 (congrFun h i)

/-- **Equal contents and equal colours give a common child.** The colour (K45) is seen outside of the disk, so it is a hypothesis of its own. -/
theorem shared_of_content {K : Set ℂ} {U : Window} {v w : SurfaceInput} {a b : S12.Address}
    (ha : DiskAround K U v a) (hb : DiskAround K U w b) (h : content v a = content w b)
    (hc : P598.blueAt v a = P598.blueAt w b) : SharedChild K U v w := by
  refine ⟨a,b,ha,hb,?_,hc⟩
  obtain ⟨ha0,-,p,hp,-,-,hps,-⟩ := ha
  obtain ⟨hb0,-,q,hq,-,-,hqs,-⟩ := hb
  have h1 : P598.treeBelow a v.1 = P598.treeBelow b w.1 := congrArg Prod.fst h
  have node {u : SurfaceInput} {c : S12.Address} (hc : c ≠ []) {r} (hr : P598.nodeAt u c = some r) :
      P598.treeBelow c u.1 [] = .inr (Encodable.encode ([] : S12.Address),r.2) := by
    have e : P598.below' c [] = c := by simp [P598.below',hc]
    unfold P598.treeBelow
    rw [e]
    unfold P598.nodeAt at hr
    cases hu : u.1 c with
    | inl _ => simp [hu] at hr
    | inr s => simp only [hu, Option.some.injEq] at hr; subst hr; rfl
  have h2 : p.2 = q.2 := by
    have := (node ha0 hp).symm.trans ((congrFun h1 []).trans (node hb0 hq))
    exact (Prod.mk.inj (Sum.inr_injective this)).2
  have mode {r : S12.PrimaryNode} (hr : P598.sourceOf r ≠ 0) :
      P598.modeOf r = (true,P598.signOf r,freshMode.2.2) := by simp [P598.modeOf,hr]
  have fresh {r : S12.PrimaryNode} (hr : P598.sourceOf r ≠ 0) : (P598.modeOf r).1 = true := by rw [mode hr]
  have hm : P598.modeOf p = P598.modeOf q := by
    rw [mode hps, mode hqs]
    simp only [P598.signOf, h2]
  refine ⟨p,q,hp,hq,congrArg normalMode hm,?_,fun e => core_eq_of_code (congrFun (congrArg Prod.snd h) e)⟩
  rw [normalTree_fresh _ (fresh hps), normalTree_fresh _ (fresh hqs), h1]

/-! ### Measurability -/

theorem core_eq (g : ReadChart) (v : SurfaceInput) (a : S12.Address) :
    P598.core g v a = ⋂ n : ℕ, closure (⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
      (P598.nodeAt v (P598.below' a e)).isSome = true}, gaugeMap g v.2.1.1.1 '' P598.placed v (P598.below' a e)) := by
  unfold P598.core
  rw [image_iInter (gaugeMap g v.2.1.1.1).bijective]
  refine iInter_congr fun n => ?_
  rw [(gaugeMap g v.2.1.1.1).image_closure, image_iUnion₂]

theorem closure_meets {S F : Set ST1.Sphere} (hF : IsClosed F) :
    (closure S ∩ F).Nonempty ↔ ∀ k : ℕ, (S ∩ Metric.thickening (1 / ((k : ℝ) + 1)) F).Nonempty := by
  constructor
  · rintro ⟨z,hz,hzF⟩ k
    rw [inter_comm]
    exact mem_closure_iff.1 hz _ Metric.isOpen_thickening (Metric.self_subset_thickening (by positivity) F hzF)
  · intro h
    by_contra hn
    obtain ⟨δ,hδ,hd⟩ := (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)).exists_thickenings
      isClosed_closure.isCompact hF
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨z,hz,hz'⟩ := h k
    exact disjoint_left.1 hd (Metric.self_subset_thickening hδ _ (subset_closure hz))
      (Metric.thickening_mono hk.le F hz')

theorem nodeSome_measurable (b : S12.Address) : MeasurableSet {v : SurfaceInput | (P598.nodeAt v b).isSome = true} := by
  have h : Measurable fun v : SurfaceInput => v.1 b := by fun_prop
  convert h measurableSet_range_inr using 1
  ext v
  simp only [mem_ofPred_eq, mem_preimage, mem_range, P598.nodeAt]
  cases v.1 b <;> simp

theorem core_meets_measurable (a : S12.Address) {B : Set ST1.Sphere} (hB : IsOpen B) :
    MeasurableSet {v : SurfaceInput | (P598.core .marks v a ∩ B).Nonempty} := by
  obtain ⟨F,hF,-,hU,-⟩ := hB.exists_iUnion_isClosed
  have key : {v : SurfaceInput | (P598.core .marks v a ∩ B).Nonempty} = ⋃ m, ⋂ n : ℕ, ⋂ k : ℕ,
      ⋃ e : S12.Address, ⋃ (_ : n ≤ Encodable.encode e),
        {v | (P598.nodeAt v (P598.below' a e)).isSome = true} ∩
        {v | (gaugeMap .marks v.2.1.1.1 '' P598.placed v (P598.below' a e) ∩
          Metric.thickening (1 / ((k : ℝ) + 1)) (F m)).Nonempty} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
    rw [← hU, inter_iUnion, nonempty_iUnion]
    refine exists_congr fun m => ?_
    let S : ℕ → Set ST1.Sphere := fun n => ⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
      (P598.nodeAt v (P598.below' a e)).isSome = true}, gaugeMap .marks v.2.1.1.1 '' P598.placed v (P598.below' a e)
    have hanti : Antitone S := fun n n' h => biUnion_subset_biUnion_left fun e he => ⟨h.trans he.1,he.2⟩
    have h1 : (P598.core .marks v a ∩ F m).Nonempty ↔ ∀ n, (closure (S n) ∩ F m).Nonempty := by
      rw [core_eq, iInter_inter]
      refine ⟨fun h n => h.mono (iInter_subset _ n), fun h => ?_⟩
      exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
        (fun n => inter_subset_inter_left _ (closure_mono (hanti n.le_succ))) h
        (isClosed_closure.inter (hF m)).isCompact fun n => isClosed_closure.inter (hF m)
    rw [h1]
    refine forall_congr' fun n => (closure_meets (hF m)).trans (forall_congr' fun k => ?_)
    simp only [S, iUnion_inter, nonempty_iUnion, mem_ofPred_eq, exists_prop, and_assoc]
  rw [key]
  refine .iUnion fun m => .iInter fun n => .iInter fun k => .iUnion fun e => .iUnion fun _ =>
    (nodeSome_measurable _).inter ?_
  have h := P1602.image_meets_measurable
    ((P1602.gaugeCode_measurable .marks).comp (by fun_prop : Measurable fun v : SurfaceInput => v.2.1.1))
    (p := fun v : SurfaceInput => v.2.2 (P598.below' a e)) (by fun_prop)
    (Metric.isOpen_thickening (δ := 1 / ((k : ℝ) + 1)) (E := F m))
  exact h

theorem coreCode_measurable : Measurable coreCode := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  convert core_meets_measurable a (P1602.ballUnion_open i) using 1
  ext v
  simp [coreCode]

theorem treeBelow_measurable (a : S12.Address) : Measurable (P598.treeBelow a) := by
  refine measurable_pi_iff.2 fun b => ?_
  unfold P598.treeBelow
  exact (Measurable.sumMap measurable_id (measurable_const.prodMk measurable_snd)).comp
    (measurable_pi_apply (P598.below' a b))

theorem content_measurable (a : S12.Address) : Measurable fun v => content v a :=
  ((treeBelow_measurable a).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun e => (measurable_pi_apply (P598.below' a e)).comp coreCode_measurable)

/-- A buffer around K, read from the code. -/
theorem buffer_iff {K : Set ℂ} (hK : IsCompact K) {C : Set ST1.Sphere} :
    (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, pt '' Metric.closedBall z δ ⊆ C) ↔ ∃ i, pt '' K ⊆ ballUnion i ∧ ballUnion i ⊆ C := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    have ho : IsOpen (pt '' ⋃ z ∈ K, Metric.ball z δ) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
    obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion (hK.image OnePoint.continuous_coe) ho
      (image_mono fun z hz => mem_biUnion hz (Metric.mem_ball_self hδ))
    refine ⟨i,h1,h2.trans ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hz,hw⟩ := mem_iUnion₂.1 hw
    exact h z hz ⟨w,Metric.ball_subset_closedBall hw,rfl⟩
  · rintro ⟨i,h1,h2⟩
    have ho : IsOpen (pt ⁻¹' ballUnion i) := (P1602.ballUnion_open i).preimage OnePoint.continuous_coe
    obtain ⟨δ,hδ,h⟩ := hK.exists_cthickening_subset_open ho (image_subset_iff.1 h1)
    refine ⟨δ,hδ,fun z hz => ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact h2 (h (Metric.closedBall_subset_cthickening hz δ hw))

theorem disk_measurable {K : Set ℂ} (hK : IsCompact K) (U : Window) (a : S12.Address) :
    MeasurableSet {v : SurfaceInput | DiskAround K U v a} := by
  let N : Set (Unit ⊕ S12.PrimaryNode) := Sum.inr '' {p | p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0}
  have side (k : Fin 2) : Measurable fun p : S12.PrimaryNode => P598.sideOf p k 0 := by
    have h : Measurable fun p : S12.PrimaryNode => p.2.2.2.2.2.2.1 := by fun_prop
    have h1 := (GMCTilings.CadlagPath.measurable_eval (d := 2) 0).comp h
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp h1
  have hN : MeasurableSet N := by
    refine measurableSet_inr_image.2 ?_
    refine (measurable_snd.fst (measurableSet_singleton true)).inter ((measurableSet_lt measurable_const
      ((side 0).add (side 1))).inter ?_)
    exact (measurable_snd.snd.snd.fst (measurableSet_singleton (0:ℝ))).compl
  have hin (i : ℕ) : MeasurableSet {v : SurfaceInput | ballUnion i ⊆ P598.core .marks v a} := by
    have e : {v : SurfaceInput | ballUnion i ⊆ P598.core .marks v a} =
        ⋂ j : ℕ, ⋂ (_ : (ballUnion i ∩ ballUnion j).Nonempty), {v | (P598.core .marks v a ∩ ballUnion j).Nonempty} := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h j ⟨z,h1,h2⟩ => ⟨z,h h1,h2⟩, fun h z hz => (mem_of_code (core_closed _ _ _) z).2 fun j hj =>
        h j ⟨z,hz,hj⟩⟩
    rw [e]
    exact .iInter fun j => .iInter fun _ => core_meets_measurable a (P1602.ballUnion_open j)
  have hout : MeasurableSet {v : SurfaceInput | P598.core .marks v a ⊆ pt '' (U : Set ℂ)} := by
    have ho : IsOpen (pt '' (U : Set ℂ)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
    have e : {v : SurfaceInput | P598.core .marks v a ⊆ pt '' (U : Set ℂ)} =
        ⋃ i : ℕ, ⋃ (_ : (pt '' (U : Set ℂ))ᶜ ⊆ ballUnion i), {v | (P598.core .marks v a ∩ ballUnion i).Nonempty}ᶜ := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, exists_prop]
      constructor
      · intro h
        obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion ho.isClosed_compl.isCompact
          (core_closed .marks v a).isOpen_compl fun z hz hz' => hz (h hz')
        exact ⟨i,h1,fun ⟨z,hz,hz'⟩ => h2 hz' hz⟩
      · rintro ⟨i,h1,h2⟩ z hz
        by_contra hc
        exact h2 ⟨z,hz,h1 hc⟩
    rw [e]
    exact .iUnion fun i => .iUnion fun _ => (core_meets_measurable a (P1602.ballUnion_open i)).compl
  have e : {v : SurfaceInput | DiskAround K U v a} = {_v | a ≠ [] ∧ a ≠ [0]} ∩ ((fun v : SurfaceInput => v.1 a) ⁻¹' N ∩
      ({v | P598.core .marks v a ⊆ pt '' (U : Set ℂ)} ∩
        ⋃ i : ℕ, ⋃ (_ : pt '' K ⊆ ballUnion i), {v | ballUnion i ⊆ P598.core .marks v a})) := by
    ext v
    have hn : (∃ p, P598.nodeAt v a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0) ↔ v.1 a ∈ N := by
      unfold P598.nodeAt
      cases v.1 a <;> simp [N]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, ← hn, mem_iUnion, exists_prop, ← buffer_iff hK, DiskAround]
    tauto
  rw [e]
  refine (MeasurableSet.const _).inter ((((by fun_prop : Measurable fun v : SurfaceInput => v.1 a)) hN).inter (hout.inter ?_))
  exact .iUnion fun i => .iUnion fun _ => hin i

end CriticalFK.P1586
