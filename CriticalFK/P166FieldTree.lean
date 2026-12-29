import CriticalFK.P166Fork

/-! **The branches of one field have the law of the target tree.** -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08

variable {k : ℕ}

/-- The leaders at the forks of a path. -/
def IsLead (q : Fin k → RealRequest) (v : S07.CornerPath) (l : Fin k) : Prop :=
  realLeader v q l = l ∧ (realForkKey v (q l)).isSome

/-- The paths with a given set of leaders. -/
def leadSet (q : Fin k → RealRequest) (L : Finset (Fin k)) : Set S07.CornerPath :=
  {v | ∀ l, IsLead q v l ↔ l ∈ L}

lemma measurableSet_lead (q : Fin k → RealRequest) (l : Fin k) : MeasurableSet {v | IsLead q v l} := by
  have hq : Measurable fun v : S07.CornerPath => (v, q) := measurable_id.prodMk measurable_const
  have hql : Measurable fun v : S07.CornerPath => (v, q l) := measurable_id.prodMk measurable_const
  refine (((P165.measurable_leader l).comp hq) (measurableSet_singleton l)).inter ?_
  simp only [P165.key_isSome_iff]
  exact ((P165.measurable_keyCode.comp hql).fst (measurableSet_singleton 0)).compl

lemma measurableSet_leadSet (q : Fin k → RealRequest) (L : Finset (Fin k)) :
    MeasurableSet (leadSet q L) := by
  unfold leadSet
  simp only [ofPred_forall]
  refine .iInter fun l => ?_
  by_cases hl : l ∈ L
  · simp only [hl, iff_true]; exact measurableSet_lead q l
  · simp only [hl, iff_false]; exact (measurableSet_lead q l).compl

lemma leadSet_disjoint (q : Fin k → RealRequest) : Pairwise (Function.onFun Disjoint (leadSet q)) := by
  intro L L' h
  refine Set.disjoint_left.2 fun v h1 h2 => h ?_
  ext l; exact (h1 l).symm.trans (h2 l)

lemma leadSet_union (q : Fin k → RealRequest) : ⋃ L, leadSet q L = univ :=
  eq_univ_of_forall fun v => mem_iUnion.2 ⟨Finset.univ.filter (IsLead q v), fun l => by simp⟩

/-! ### Data for the continuation theorem -/

def pickL (q : Fin k → RealRequest) (L : Finset (Fin k)) (v : S07.CornerPath) (l : {l // l ∈ L}) :
    ℝ≥0 × S07.Side := if v ∈ leadSet q L then pickOf v (q l) else ((((l : Fin k) : ℕ) : ℝ≥0), S07.Side.left)
def labL (q : Fin k → RealRequest) (L : Finset (Fin k)) (v : S07.CornerPath) (l : {l // l ∈ L})
    (i : Fin k) : ℝ := if v ∈ leadSet q L then labOf q v l i else 1 / 2

lemma measurable_pickL (q : Fin k → RealRequest) (L : Finset (Fin k)) : Measurable (pickL q L) := by
  refine Measurable.of_eval fun l => Measurable.ite (measurableSet_leadSet q L) ?_ measurable_const
  cases h : q l with
  | none => exact measurable_const
  | some x => exact (((P165.measurable_swallow (continuumSide x.1)).comp
      (measurable_id.prodMk measurable_const)).ennreal_toNNReal).prodMk measurable_const

lemma measurable_position : Measurable fun p : (ℝ × ℝ) × RealRequest => position p.1 p.2 := by
  refine P165.measurable_request _ ?_ fun a => ?_
  · exact measurable_fst.div (measurable_fst.add measurable_snd)
  · cases a
    · exact (measurable_fst.fst.sub measurable_snd).div (measurable_fst.fst.add measurable_fst.snd)
    · exact (measurable_fst.fst.add measurable_snd).div (measurable_fst.fst.add measurable_fst.snd)

lemma measurable_labL (q : Fin k → RealRequest) (L : Finset (Fin k)) : Measurable (labL q L) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_leadSet q L) ?_ measurable_const
  have hq : Measurable fun v : S07.CornerPath => (v, q) := measurable_id.prodMk measurable_const
  have hql : Measurable fun v : S07.CornerPath => (v, q l) := measurable_id.prodMk measurable_const
  exact measurable_position.comp ((P165.measurable_childStart'.comp hql).prodMk
    ((measurable_pi_apply i).comp ((P165.measurable_childRequests l.1).comp hq)))

lemma pickL_injective (q : Fin k → RealRequest) (L : Finset (Fin k)) (v : S07.CornerPath) :
    Function.Injective (pickL q L v) := by
  intro l l' h
  unfold pickL at h
  split_ifs at h with hv
  · have h1 := (hv l).2 l.2
    have h2 := (hv l').2 l'.2
    obtain ⟨a, u, e, hS⟩ := strict_of_key h1.2
    obtain ⟨a', u', e', hS'⟩ := strict_of_key h2.2
    rw [e, e'] at h
    obtain ⟨g1, g2⟩ := Prod.mk.inj h
    have ha : a = a' := by cases a <;> cases a' <;> simp_all [continuumSide]
    subst ha
    have ht : swallowingTime v (continuumSide a) u = swallowingTime v (continuumSide a) u' :=
      (ENNReal.toNNReal_eq_toNNReal_iff' (hS.1.trans_le le_top).ne (hS'.1.trans_le le_top).ne).1 g1
    have hk : realForkKey v (q l) = realForkKey v (q l') := by
      rw [e, e', key_real hS, key_real hS', ht]
    have := leader_congr v q hk
    rw [h1.1, h2.1] at this
    exact Subtype.ext this
  · have := (Prod.mk.inj h).1
    exact Subtype.ext (Fin.ext (by exact_mod_cast this))

/-- Fill the places which are no leaders. -/
def fill (L : Finset (Fin k)) (c : {l // l ∈ L} → Fin k → S07.CornerPath) (l : Fin k) :
    Fin k → S07.CornerPath := if h : l ∈ L then c ⟨l, h⟩ else deadR

lemma measurable_fill (L : Finset (Fin k)) : Measurable (fill (k := k) L) := by
  refine Measurable.of_eval fun l => ?_
  by_cases h : l ∈ L
  · simp only [fill, h, dite_true]; exact measurable_pi_apply _
  · simp only [fill, h, dite_false]; exact measurable_const

/-- The gluing reads the leaders only. -/
lemma glue_fill {q : Fin k → RealRequest} {v : S07.CornerPath} (hv : GoodParent q v)
    {L : Finset (Fin k)} (hL : v ∈ leadSet q L) {c : {l // l ∈ L} → Fin k → S07.CornerPath}
    {c' : Fin k → Fin k → S07.CornerPath} (h : ∀ l : {l // l ∈ L}, c l = c' l) :
    realGlue q (v, fill L c) = realGlue q (v, c') := by
  funext i
  unfold realGlue
  cases hqi : q i with
  | none => rfl
  | some x =>
    have hS := hv.strict i x.1 x.2 hqi
    have hk : (realForkKey v (q i)).isSome := by rw [hqi, key_real hS]; rfl
    have hl : realLeader v q i ∈ L :=
      (hL _).1 ⟨leader_idem v q i, by rw [leader_key]; exact hk⟩
    simp only [fill, hl, dite_true, h]

/-! ### Projection of a product -/
lemma pi_project {E : Type} [MeasurableSpace E] (μ : Fin k → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (L : Finset (Fin k)) :
    (Measure.pi μ).map (fun c (l : {l // l ∈ L}) => c l) = Measure.pi fun l : {l // l ∈ L} => μ l := by
  have h := measurePreserving_piEquivPiSubtypeProd μ (fun l => l ∈ L)
  have h1 := congrArg (Measure.map Prod.fst) h.map_eq
  rw [Measure.map_map measurable_fst h.measurable, Measure.map_fst_prod, measure_univ, one_smul] at h1
  convert h1
  rfl

section
variable (h51 : S07.L5_1) (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
  (hL : S04.L4_4_limit) (hF : ∀ z ∈ F04.positiveQuadrant, ForkContinuation z 0)
include h51 h57 hL hF

/-- Every branch from the reference branch and the branches in the cut disks. -/
theorem field_glue {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {q : Fin k → RealRequest}
    (hq : ValidRequests z q) : ∀ᵐ w ∂S07.signedInputLaw z 0, GoodParent q (path w) ∧
      fieldFamily z q w = realGlue q (path w, fun l =>
        childPaths 0 w (pickOf (path w) (q l)) (labOf q (path w) l)) := by
  obtain ⟨pm, pl⟩ := path_facts hF hz
  have a1 : ∀ᵐ w ∂S07.signedInputLaw z 0, GoodParent q (path w) := by
    refine ae_of_ae_map (p := GoodParent q) pm ?_
    rw [pl]; exact good_ae h51 hz hq
  have a2 : ∀ᵐ w ∂S07.signedInputLaw z 0, ∀ i, ∀ a u, q i = some (a, u) →
      S07.branchPath (S07.branchInField
        (S07.freshMarked w.1.1 (sideLabel z (continuumSide a) u)) 0 w.2) =
      redirectCorner (path w) (childPaths (m := 1) 0 w (pickOf (path w) (some (a, u)))
        (fun _ => cutLabel (continuumSide a)
          (S07.sideLeft (path w) (continuumSide a) (pickOf (path w) (some (a, u))).1)
          (S07.sidePath (path w) (continuumSide a) (pickOf (path w) (some (a, u))).1) u) 0) a u := by
    refine ae_all_iff.2 fun i => ?_
    cases hi : q i with
    | none => exact .of_forall fun w a u e => by simp at e
    | some x =>
      obtain ⟨h0, h1⟩ := hq i x.1 x.2 hi
      filter_upwards [one_redirect h51 h57 hL hF hz h0 h1] with w hw a u e
      obtain rfl := Option.some.inj e
      exact hw
  filter_upwards [a1, a2, good_input hL hz 0] with w hv H D
  refine ⟨hv, ?_⟩
  rw [field_eq hz hq D]
  funext i
  unfold realGlue
  cases hqi : q i with
  | none =>
    change _ = path w
    unfold path; rw [path_eq hz D 0]
    have e : position z (q i) = z.1 / (z.1 + z.2) := by rw [hqi]; rfl
    exact congrArg (fun t => S07.branchPath (S07.branchInField (S07.freshMarked w.1.1 t) 0 w.2)) e
  | some x =>
    obtain ⟨a, u⟩ := x
    have hS := hv.strict i a u hqi
    have h1 : familyPaths w.1.1 0 w.2 (fun i => position z (q i)) i = S07.branchPath
        (S07.branchInField (S07.freshMarked w.1.1 (sideLabel z (continuumSide a) u)) 0 w.2) := by
      have e : position z (q i) = sideLabel z (continuumSide a) u := by rw [hqi]; rfl
      exact congrArg (fun t => S07.branchPath (S07.branchInField (S07.freshMarked w.1.1 t) 0 w.2)) e
    rw [h1, H i a u hqi]
    set l := realLeader (path w) q i with hl
    have hk : realForkKey (path w) (q l) = realForkKey (path w) (q i) := leader_key _ q i
    obtain ⟨a', u', hql, hS'⟩ := strict_of_key (v := path w) (r := q l) (by
      rw [hk, hqi, key_real hS]; rfl)
    obtain ⟨rfl, -, ht⟩ := same_key hS (by rw [← hql, ← hqi]; exact hk)
    change _ = redirectCorner (path w) _ a' u
    congr 1
    simp only
    rw [childPaths_entry w _ _ i]
    have hp : pickOf (path w) (q l) = pickOf (path w) (some (a', u)) := by
      rw [hql]; simp only [pickOf, ht]
    have hlab : labOf q (path w) l i = cutLabel (continuumSide a')
        (S07.sideLeft (path w) (continuumSide a') (pickOf (path w) (some (a', u))).1)
        (S07.sidePath (path w) (continuumSide a') (pickOf (path w) (some (a', u))).1) u := by
      unfold labOf
      rw [child_position hql hqi hS' hk.symm, ht]; rfl
    rw [hp, hlab]

/-- One piece: the paths with a given set of leaders. -/
theorem piece_law {fuel : ℕ} (ih : ∀ z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest,
      ValidRequests z q → reqCount q < fuel → realTargetTreeLaw fuel z q = sameFieldFamilyLaw z q)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {q : Fin k → RealRequest} (hq : ValidRequests z q)
    (hc : reqCount q < fuel + 1) (L : Finset (Fin k)) :
    ((S07.signedInputLaw z 0).restrict (path ⁻¹' leadSet q L)).map (fieldFamily z q) =
      ((S07.cornerLaw z).restrict (leadSet q L)).bind fun v =>
        (Measure.pi fun l => realChild fuel q l v).map fun c => realGlue q (v, c) := by
  have hA := measurableSet_leadSet q L
  obtain ⟨pm, pl⟩ := path_facts hF hz
  obtain ⟨m1, m2⟩ := (hF z hz).1 {l // l ∈ L} k (pickL q L) (labL q L) (measurable_pickL q L)
    (measurable_labL q L) (pickL_injective q L) (fun v l i => by
      unfold labL
      split_ifs with hv
      · exact lab_mem ((hv l).2 l.2).2 i
      · norm_num) (leadSet q L) hA (fun v hv l => by
      obtain ⟨a, u, e, hS⟩ := strict_of_key ((hv l).2 l.2).2
      simp only [pickL, hv, ite_true, e]
      exact pick_jump hS)
  have hΨ : Measurable fun x : S07.CornerPath × ({l // l ∈ L} → Fin k → S07.CornerPath) =>
      realGlue q (x.1, fill L x.2) :=
    (measurable_realGlue q).comp (measurable_fst.prodMk ((measurable_fill L).comp measurable_snd))
  have hrest : Measurable fun (c : Fin k → Fin k → S07.CornerPath) (l : {l // l ∈ L}) => c l :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  -- the left side as an image of the reference branch and the children
  have e1 : ((S07.signedInputLaw z 0).restrict (path ⁻¹' leadSet q L)).map (fieldFamily z q) =
      (((S07.signedInputLaw z 0).restrict (path ⁻¹' leadSet q L)).map (fun w =>
        (path w, fun l => childPaths 0 w (pickL q L (path w) l) (labL q L (path w) l)))).map
          fun x => realGlue q (x.1, fill L x.2) := by
    refine Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable m1).symm
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_of_ae (field_glue h51 h57 hL hF hz hq),
      ae_restrict_mem₀ (pm.nullMeasurable hA)] with w ⟨hv, hw⟩ hmem
    have hmem : path w ∈ leadSet q L := hmem
    rw [hw]
    refine (glue_fill hv hmem fun l => ?_).symm
    funext i
    change childPaths 0 w (pickL q L (path w) l) (labL q L (path w) l) i = _
    have g1 : pickL q L (path w) l = pickOf (path w) (q l) := ite_eq_left hmem
    have g2 : labL q L (path w) l = labOf q (path w) l := by
      funext j; exact ite_eq_left hmem
    rw [g1, g2]
  have hgood : ∀ᵐ v ∂(S07.cornerLaw z).restrict (leadSet q L), GoodParent q v ∧
      (∀ l, IsProbabilityMeasure (realChild fuel q l v)) ∧ v ∈ leadSet q L := by
    filter_upwards [ae_restrict_of_ae (good_ae h51 hz hq),
      ae_restrict_of_ae (realKernel_ae h51 fuel hz hq), ae_restrict_mem hA] with v a1 a2 a3
    exact ⟨a1, a2, a3⟩
  -- the laws of the children
  have e2 : (((S07.cornerLaw z).restrict (leadSet q L)).bind fun v =>
      (Measure.pi fun i => familyLaw |S07.sideJump v (pickL q L v i).2 (pickL q L v i).1| 0
        (labL q L v i)).map (Prod.mk v)) = ((S07.cornerLaw z).restrict (leadSet q L)).bind fun v =>
      (Measure.pi fun l => realChild fuel q l v).map
        fun c => (v, fun l : {l // l ∈ L} => c l) := by
    refine bind_congr' ?_
    filter_upwards [hgood] with v ⟨hv, hpr, hmem⟩
    have hch : ∀ l : {l // l ∈ L}, familyLaw |S07.sideJump v (pickL q L v l).2 (pickL q L v l).1| 0
        (labL q L v l) = realChild fuel q l v := fun l => by
      have hl := (hmem l).2 l.2
      obtain ⟨a, u, e, hS⟩ := strict_of_key hl.2
      have hval := child_valid hv.strict (l := (l : Fin k)) (by rw [e]; simp)
      have hcard : reqCount (childRealRequests v q l) < fuel :=
        lt_of_lt_of_le (child_card (v := v) (q := q) (l := (l : Fin k)) (by rw [e]; simp))
          (Nat.lt_succ_iff.1 hc)
      unfold realChild
      rw [ite_eq_left (show realLeader v q l = l ∧ (realForkKey v (q l)).isSome from hl), ih _ hval.1 _ hval.2 hcard, sameField_law h57 hL hval.1 hval.2]
      have hlen : |S07.sideJump v (pickL q L v l).2 (pickL q L v l).1| =
          (childRealStart v (q l)).1 + (childRealStart v (q l)).2 := by
        simp only [pickL, hmem, ite_true, e, childRealStart, split_sum]
        rw [abs_of_neg (pick_jump hS).2]
        simp only [S07.sideJump, pickOf]; ring
      rw [hlen]
      congr 1
      funext i
      simp only [labL, hmem, ite_true]; rfl
    simp only [hch]
    rw [← pi_project (fun l => realChild fuel q l v) L,
      Measure.map_map measurable_prodMk_left hrest]
    rfl
  rw [e1]
  refine (congrArg (Measure.map fun x : S07.CornerPath × ({l // l ∈ L} → Fin k → S07.CornerPath) =>
    realGlue q (x.1, fill L x.2)) (m2.trans e2)).trans ?_
  have h1 : ∀ v l, realChild fuel q l v univ ≤ 1 := fun v l => by
    unfold realChild
    split_ifs
    · exact (P165.tree_measurable (P165.measurable_cornerLaw h51) (P165.cornerLaw_mass h51) fuel).2 _ _
    · simp
  have hB : Measurable fun v => (Measure.pi fun l => realChild fuel q l v).map
      fun c => (v, fun l : {l // l ∈ L} => c l) :=
    P165.measurable_map_param (P165.measurable_pi_param (fun l => measurable_realChild h51 fuel q l) h1)
      (fun v => P165.pi_mass (h1 v)) (Ψ := fun x : S07.CornerPath × (Fin k → Fin k → S07.CornerPath) =>
        (x.1, fun l : {l // l ∈ L} => x.2 l)) (measurable_fst.prodMk (hrest.comp measurable_snd))
  rw [map_bind' _ hB.aemeasurable hΨ]
  refine bind_congr' ?_
  filter_upwards [hgood] with v ⟨hv, hpr, hmem⟩
  have hvc : Measurable fun c : Fin k → Fin k → S07.CornerPath =>
      (v, fun l : {l // l ∈ L} => c l) := measurable_const.prodMk hrest
  rw [Measure.map_map hΨ hvc]
  congr 1
  funext c
  exact glue_fill hv hmem fun l => rfl

/-- **The branches in one field have the law of the target tree.** -/
theorem field_tree (fuel : ℕ) : ∀ z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest,
    ValidRequests z q → reqCount q < fuel → realTargetTreeLaw fuel z q = sameFieldFamilyLaw z q := by
  induction fuel with
  | zero => intro z _ q _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro z hz q hq hc
    obtain ⟨pm, pl⟩ := path_facts hF hz
    have hFM := fieldMeasurable_of h57 hL k z hz q hq
    have s1 : S07.signedInputLaw z 0 = Measure.sum fun L =>
        (S07.signedInputLaw z 0).restrict (path ⁻¹' leadSet q L) := by
      rw [← Measure.restrict_iUnion_ae
        (fun L L' h => ((leadSet_disjoint q h).preimage path).aedisjoint)
        fun L => pm.nullMeasurable (measurableSet_leadSet q L)]
      rw [← preimage_iUnion, leadSet_union, preimage_univ, Measure.restrict_univ]
    have s2 : S07.cornerLaw z = Measure.sum fun L => (S07.cornerLaw z).restrict (leadSet q L) := by
      rw [← Measure.restrict_iUnion (leadSet_disjoint q) (measurableSet_leadSet q), leadSet_union,
        Measure.restrict_univ]
    have hG := measurable_realKernel h51 fuel q
    rw [real_succ, sameField_eq]
    ext S hS
    rw [Measure.bind_apply hS hG.aemeasurable, Measure.map_apply_of_aemeasurable hFM hS]
    conv_lhs => rw [s2]
    conv_rhs => rw [s1]
    rw [lintegral_sum_measure, Measure.sum_apply_of_countable]
    refine tsum_congr fun L => ?_
    have := piece_law h51 h57 hL hF ih hz hq hc L
    rw [← Measure.map_apply_of_aemeasurable (hFM.mono_measure Measure.restrict_le_self) hS, this,
      Measure.bind_apply hS hG.aemeasurable]

theorem sameField_of : SameField := fun k z hz q hq =>
  field_tree h51 h57 hL hF (k + 1) z hz q hq (reqCount_lt q)
end

end CriticalFK.P166
