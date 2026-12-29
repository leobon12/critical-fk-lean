import CriticalFK.P1823Defs
import CriticalFK.P495CountingSelection
import CriticalFK.P170Loops
import CriticalFK.P170Count
import CriticalFK.P1311Law
import CriticalFK.P142Enumeration
import CriticalFK.P594Key
import CriticalFK.P1163Parts

/-! P1823: the places of the set of a shape are a Borel function of the view and the shape. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1823
open I01 P701 P1621
open P560 (labelAt Present Inherits)
open P594 (perimOf nodeArea)
open P591 (placesOf ballUnion_open exists_ballUnion)

variable {X : Type*} [MeasurableSpace X]

/-! Reading of nodes. -/

theorem labelAt_measurable (a : S12.Address) (n : ℕ) : Measurable fun t : S12.PrimaryInput => labelAt t a n := by
  have h1 : Measurable fun v : S12.PrimaryNode => (v.2.2.2.2.2.2.2.1 n).elim (fun _ => (1 : ℝ)) id :=
    (measurable_const.sumElim measurable_id).comp ((measurable_pi_apply n).comp measurable_snd.snd.snd.snd.snd.snd.snd.fst)
  exact (measurable_const.sumElim h1).comp (measurable_pi_apply a)

theorem lifeAt_measurable (a : S12.Address) : Measurable fun t : S12.PrimaryInput => lifeAt t a := by
  have h1 : Measurable fun v : S12.PrimaryNode => (P1153.life v).toReal :=
    measurable_snd.snd.snd.snd.fst.ennreal_toReal
  exact (measurable_const.sumElim h1).comp (measurable_pi_apply a)

theorem present_measurable (a : S12.Address) (n : ℕ) : MeasurableSet {t : S12.PrimaryInput | Present t a n} :=
  measurableSet_lt (labelAt_measurable a n) measurable_const

theorem inherits_measurable (a : S12.Address) : MeasurableSet {t : S12.PrimaryInput | Inherits t a} := by
  have h1 : Measurable fun v : Unit ⊕ S12.PrimaryNode => P560.sourceOf v :=
    measurable_const.sumElim measurable_snd.snd.snd.fst
  have h2 : MeasurableSet {v : Unit ⊕ S12.PrimaryNode | v.isRight = true} := by
    have : {v : Unit ⊕ S12.PrimaryNode | v.isRight = true} = range Sum.inr := by
      ext v; cases v <;> simp
    rw [this]; exact measurableSet_range_inr
  exact (show Measurable fun t : S12.PrimaryInput => t a from measurable_pi_apply a) (h2.inter (h1 (measurableSet_singleton 0)))

theorem sign_measurable (a : S12.Address) : MeasurableSet {t : S12.PrimaryInput | SignAt t a} := by
  have h1 : MeasurableSet {v : Unit ⊕ S12.PrimaryNode | v.elim (fun _ => False) fun v => v.2.1 = true} := by
    have : {v : Unit ⊕ S12.PrimaryNode | v.elim (fun _ => False) fun v => v.2.1 = true} =
        Sum.inr '' {v : S12.PrimaryNode | v.2.1 = true} := by
      ext v; cases v <;> simp
    rw [this]
    exact (measurable_snd.fst (measurableSet_singleton true)).inr_image
  exact (measurable_pi_apply a) h1

theorem rest_measurable (b : S12.Address) (n : ℕ) (d : S12.Address) : MeasurableSet {t : S12.PrimaryInput | IsRest t b n d} := by
  have h1 : MeasurableSet {t : S12.PrimaryInput | ∀ d', b <+: d' → d' <+: d → d' ≠ b → Inherits t d'} := by
    simp only [ofPred_forall]
    exact .iInter fun d' => .iInter fun _ => .iInter fun _ => .iInter fun _ => inherits_measurable d'
  have h2 : MeasurableSet {t : S12.PrimaryInput | ∀ j < n, ¬ Present t d j} := by
    simp only [ofPred_forall]
    exact .iInter fun j => .iInter fun _ => (present_measurable d j).compl
  exact (MeasurableSet.const _).inter (h1.inter ((present_measurable d n).inter h2))

/-! Jumps of a node, through the Borel enumeration of the jumps of a path. -/

/-- The sum of the sides as a path which never ends. -/
def corner (x : S12.SidePath) : S07.CornerPath := (⊤, P1311.rawTot x)

theorem corner_measurable : Measurable corner :=
  measurable_const.prodMk (Measurable.of_eval fun t => (P1311.tot_measurable t).prodMk measurable_const).subtype_mk

theorem corner_jump (x : S12.SidePath) (σ : ℝ≥0) : P1153.G x σ ≠ 0 ↔ S07.IsJump (corner x) (σ, .left) := by
  constructor
  · intro h
    refine ⟨pos_iff_ne_zero.2 ?_, ENNReal.coe_lt_top, h⟩
    rintro rfl
    exact h (P1153.G_zero x)
  · exact fun h => h.2.2

/-- The time of jump number k of the sum of the sides. -/
def jumpTime (k : ℕ) (x : S12.SidePath) : ℝ≥0 := ((S07.jumpEnumeration (corner x) k).getD (0, .left)).1

theorem jumpTime_measurable (k : ℕ) : Measurable (jumpTime k) := by
  have h1 : Measurable fun o : Option (ℝ≥0 × S07.Side) => o.getD (0, .left) :=
    measurable_snd.comp (comap_measurable fun o : Option (ℝ≥0 × S07.Side) => ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)))
  exact measurable_fst.comp (h1.comp ((measurable_pi_apply k).comp (P142.isJumpEnumeration.1.comp corner_measurable)))

theorem jump_enum {x : S12.SidePath} {σ : ℝ≥0} (h : P1153.G x σ ≠ 0) : ∃ k, jumpTime k x = σ := by
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 (corner x)).1 _).1 ((corner_jump x σ).1 h)
  exact ⟨k, by simp [jumpTime, hk]⟩

theorem jumpAt_measurable (a : S12.Address) : Measurable fun q : S12.PrimaryInput × ℝ≥0 => jumpAt q.1 a q.2 := by
  have h1 : Measurable fun q : (Unit ⊕ S12.PrimaryNode) × ℝ≥0 => q.1.elim (fun _ => (0 : ℝ)) fun v => P1153.G (P1153.path v) q.2 := by
    have h2 : Measurable fun q : (Unit × ℝ≥0) ⊕ (S12.PrimaryNode × ℝ≥0) =>
        q.elim (fun _ => (0 : ℝ)) fun u => P1153.G (P1153.path u.1) u.2 :=
      measurable_const.sumElim (P1311.G_measurable.comp ((P661.path_measurable.comp measurable_fst).prodMk measurable_snd))
    have h3 := h2.comp (MeasurableEquiv.sumProdDistrib Unit S12.PrimaryNode ℝ≥0).measurable
    convert h3 using 1
    funext q; rcases q with ⟨_ | v, σ⟩ <;> rfl
  have h4 : Measurable fun q : S12.PrimaryInput × ℝ≥0 => (q.1 a, q.2) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
  exact h1.comp h4

theorem exists_jump_measurable (a : S12.Address) {T : X → S12.PrimaryInput} (hT : Measurable T) {R : Set (X × ℝ≥0)}
    (hR : MeasurableSet R) : MeasurableSet {x | ∃ σ : ℝ≥0, jumpAt (T x) a σ ≠ 0 ∧ (x, σ) ∈ R} := by
  let tm : ℕ → S12.PrimaryInput → ℝ≥0 := fun k t => (t a).elim (fun _ => 0) fun v => jumpTime k (P1153.path v)
  have htm : ∀ k, Measurable (tm k) := fun k =>
    (measurable_const.sumElim ((jumpTime_measurable k).comp P661.path_measurable)).comp (measurable_pi_apply a)
  have hj := jumpAt_measurable a
  have e : {x | ∃ σ : ℝ≥0, jumpAt (T x) a σ ≠ 0 ∧ (x, σ) ∈ R} =
      ⋃ k, ({x | jumpAt (T x) a (tm k (T x)) ≠ 0} ∩ {x | (x, tm k (T x)) ∈ R}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨σ, h1, h2⟩
      obtain ⟨k, hk⟩ : ∃ k, tm k (T x) = σ := by
        unfold jumpAt at h1
        cases hv : T x a with
        | inl u => simp [hv] at h1
        | inr v =>
          simp only [hv, Sum.elim_inr] at h1
          obtain ⟨k, hk⟩ := jump_enum h1
          exact ⟨k, by simp [tm, hv, hk]⟩
      exact ⟨k, hk.symm ▸ h1, hk.symm ▸ h2⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨_, h1, h2⟩
  rw [e]
  refine .iUnion fun k => .inter ?_ ((measurable_id.prodMk ((htm k).comp hT)) hR)
  exact (measurableSet_eq_fun (hj.comp (hT.prodMk ((htm k).comp hT))) measurable_const).compl

theorem cut_measurable (a : S12.Address) (n : ℕ) {T : X → S12.PrimaryInput} (hT : Measurable T) {J : Set (X × ℝ)}
    (hJ : MeasurableSet J) : MeasurableSet {x | CutIn (T x) a n {r | (x, r) ∈ J}} := by
  let tm : Set (X × ℝ≥0) := {q | (q.1, (q.2 : ℝ)) ∈ J ∧ |jumpAt (T q.1) a q.2| = perimOf (T q.1 (childAddress a n))}
  have hj := jumpAt_measurable a
  have hR : MeasurableSet tm := by
    refine .inter ((measurable_fst.prodMk measurable_snd.coe_nnreal_real) hJ) (measurableSet_eq_fun ?_ ?_)
    · exact (hj.comp ((hT.comp measurable_fst).prodMk measurable_snd)).abs
    · exact P594.measurable_perimOf.comp ((measurable_pi_apply _).comp (hT.comp measurable_fst))
  convert exists_jump_measurable a hT hR using 1
  ext x
  simp only [CutIn, mem_ofPred_eq, tm]
  exact exists_congr fun σ => by tauto

/-! Loops. -/

theorem meets_measurable {U : Set ST1.Sphere} (hU : IsOpen U) : MeasurableSet {η : ST3.Loop | (η.trace ∩ U).Nonempty} := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have e : {η : ST3.Loop | (η.trace ∩ U).Nonempty} = ⋃ n, {η : ST3.Loop | Disjoint η.trace (F n)}ᶜ := by
    ext η
    rw [← hFU]
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_disjoint_iff_nonempty_inter, inter_iUnion, nonempty_iUnion]
  rw [e]
  exact .iUnion fun n => (P170.isOpen_miss (hF n).isCompact).measurableSet.compl

theorem bounds_measurable (a : S12.Address) : MeasurableSet {q : TreeView × ST3.Loop | Bounds q.1 a q.2} := by
  let κ : Kernel (TreeView × ST3.Loop) ST3.Sphere :=
    ⟨fun x => (x.1.1.1.1.2 : Measure ST3.Sphere), P48.measurable_probability_coe.comp
      ((show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable).comp measurable_fst.fst.fst.fst)⟩
  have : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (x.1.1.1.1.2 : Measure ST3.Sphere))⟩
  have h1 : ∀ s : Bool, Measurable fun q : TreeView × ST3.Loop => (q.1.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain q.2 s) := fun s =>
    Kernel.measurable_kernel_prodMk_left (κ := κ) (t := {x : (TreeView × ST3.Loop) × ST3.Sphere | x.2 ∈ S08.sideDomain x.1.2 s})
      (P170.measurableSet_side.preimage (by fun_prop : Measurable fun x : (TreeView × ST3.Loop) × ST3.Sphere => ((x.1.2, s), x.2)))
  have h2 : Measurable fun q : TreeView × ST3.Loop => q.1.2 := measurable_fst.snd
  have h3 : Measurable fun q : TreeView × ST3.Loop => ENNReal.ofReal (Real.exp (2 * q.1.1.2.2)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst.fst.snd.snd))).ennreal_ofReal
  have h4 : {q : TreeView × ST3.Loop | Bounds q.1 a q.2} = {q | SignAt q.1.2 a} ∩ ⋃ s : Bool,
      {q | ENNReal.ofReal (Real.exp (2 * q.1.1.2.2)) * (q.1.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain q.2 s) = nodeArea (q.1.2 a)} := by
    ext q; simp [Bounds]
  rw [h4]
  exact (h2 (sign_measurable a)).inter (.iUnion fun s => measurableSet_eq_fun (h3.mul (h1 s))
    (P1163.measurable_nodeArea.comp ((measurable_pi_apply a).comp h2)))

theorem born_measurable (a : S12.Address) {V : X → TreeView} (hV : Measurable V) {U : Set ST1.Sphere} (hU : IsOpen U) :
    MeasurableSet {x | (born (V x) a ∩ U).Nonempty} := by
  have hR : MeasurableSet {q : X × ST3.Loop | Bounds (V q.1) a q.2 ∧ (q.2.trace ∩ U).Nonempty} :=
    (((hV.comp measurable_fst).prodMk measurable_snd) (bounds_measurable a)).inter (measurable_snd (meets_measurable hU))
  convert P495.measurableSet_exists_occurrence (hV.fst.fst.snd) hR using 1
  ext x
  simp only [born, mem_ofPred_eq, iUnion_inter, nonempty_iUnion, exists_prop]

/-! The sets of a shape. -/

theorem window_meets (v : TreeView) (a : S12.Address) (I : Set ℝ) {U : Set ST1.Sphere} (hU : IsOpen U) :
    (window v a I ∩ U).Nonempty ↔ ∃ n, CutIn v.2 a n I ∧ ∃ b, (born v (childAddress a n ++ b) ∩ U).Nonempty := by
  rw [window, closure_inter_open_nonempty_iff hU]
  simp only [windowRaw, iUnion_inter, nonempty_iUnion, exists_prop]

theorem window_measurable (a : S12.Address) {V : X → TreeView} (hV : Measurable V) {J : Set (X × ℝ)} (hJ : MeasurableSet J)
    {U : Set ST1.Sphere} (hU : IsOpen U) : MeasurableSet {x | (window (V x) a {r | (x, r) ∈ J} ∩ U).Nonempty} := by
  simp only [window_meets _ _ _ hU, ofPred_exists, ofPred_and]
  exact .iUnion fun n => (cut_measurable a n hV.snd hJ).inter (.iUnion fun b => born_measurable _ hV hU)

theorem window_mono (v : TreeView) (a : S12.Address) {I I' : Set ℝ} (h : I ⊆ I') : window v a I ⊆ window v a I' := by
  refine closure_mono (iUnion_mono fun n => iUnion_subset fun hn => ?_)
  obtain ⟨σ, h1, h2⟩ := hn
  exact subset_iUnion_of_subset ⟨σ, h h1, h2⟩ Subset.rfl

theorem germ_meets (v : TreeView) (a : S12.Address) (τ : ℝ) {U : Set ST1.Sphere} (hU : IsOpen U) :
    (germ v a τ ∩ U).Nonempty ↔ ∃ k, closure (ballUnion k) ⊆ U ∧
      ∀ m : ℕ, (window v a (Ioo (τ - 1 / ((m : ℝ) + 1)) τ) ∩ ballUnion k).Nonempty := by
  constructor
  · rintro ⟨z, hz, hzU⟩
    obtain ⟨W, hW, hWc, hWU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hzU)
    obtain ⟨k, h1, h2⟩ := exists_ballUnion isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hW))
    exact ⟨k, (closure_minimal (h2.trans interior_subset) hWc).trans hWU, fun m => ⟨z, mem_iInter.1 hz m, h1 rfl⟩⟩
  · rintro ⟨k, hk, h⟩
    have hne : (⋂ m : ℕ, window v a (Ioo (τ - 1 / ((m : ℝ) + 1)) τ) ∩ closure (ballUnion k)).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
      · intro m
        refine inter_subset_inter_left _ (window_mono v a (Ioo_subset_Ioo_left ?_))
        have h1 : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        linarith
      · exact fun m => (h m).mono (inter_subset_inter_right _ subset_closure)
      · exact (isClosed_closure.inter isClosed_closure).isCompact
      · exact fun m => isClosed_closure.inter isClosed_closure
    obtain ⟨z, hz⟩ := hne
    rw [mem_iInter] at hz
    exact ⟨z, mem_iInter.2 fun m => (hz m).1, hk (hz 0).2⟩

theorem germ_measurable (a : S12.Address) {V : X → TreeView} (hV : Measurable V) {τ : X → ℝ} (hτ : Measurable τ)
    {U : Set ST1.Sphere} (hU : IsOpen U) : MeasurableSet {x | (germ (V x) a (τ x) ∩ U).Nonempty} := by
  simp only [germ_meets _ _ _ hU, ofPred_exists, ofPred_and, ofPred_forall]
  refine .iUnion fun k => (MeasurableSet.const _).inter (.iInter fun m => ?_)
  have hJ : MeasurableSet {q : X × ℝ | q.2 ∈ Ioo (τ q.1 - 1 / ((m : ℝ) + 1)) (τ q.1)} :=
    (measurableSet_lt ((hτ.comp measurable_fst).sub measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd (hτ.comp measurable_fst))
  exact window_measurable a hV hJ (ballUnion_open k)

theorem arc_measurable (b : S12.Address) {V : X → TreeView} (hV : Measurable V) {α β : X → ℝ} (hα : Measurable α) (hβ : Measurable β)
    {U : Set ST1.Sphere} (hU : IsOpen U) : MeasurableSet {x | (closure (arcRaw (V x) b (α x) (β x)) ∩ U).Nonempty} := by
  simp only [closure_inter_open_nonempty_iff hU, arcRaw, iUnion_inter, nonempty_iUnion, exists_prop, ofPred_exists, ofPred_and]
  have hl := fun n => (labelAt_measurable b n).comp hV.snd
  exact .iUnion fun n => ((measurableSet_lt hα (hl n)).inter (measurableSet_lt (hl n) hβ)).inter
    (.iUnion fun d => (hV.snd (rest_measurable b n d)).inter (germ_measurable d hV ((lifeAt_measurable d).comp hV.snd) hU))

/-- **The places of the set of a shape are a Borel function of view and shape.** -/
theorem places_measurable : Measurable fun w : TreeView × Shape => placesOf (shapeSet w.1 w.2) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have hU := ballUnion_open i
  have hk : Measurable fun w : TreeView × Shape => w.2.1 := measurable_snd.fst
  have ha : Measurable fun w : TreeView × Shape => w.2.2.1 := measurable_snd.snd.fst
  have hl : Measurable fun w : TreeView × Shape => w.2.2.2.1 := measurable_snd.snd.snd.fst
  have hh : Measurable fun w : TreeView × Shape => w.2.2.2.2 := measurable_snd.snd.snd.snd
  have hv : Measurable fun w : TreeView × Shape => w.1 := measurable_fst
  have e : (fun w : TreeView × Shape => placesOf (shapeSet w.1 w.2) i) ⁻¹' {true} =
      ⋃ a : S12.Address, {w | w.2.2.1 = a} ∩
        (({w | w.2.1 = 1} ∩ {w | (window w.1 a (Ioo w.2.2.2.1 w.2.2.2.2) ∩ ballUnion i).Nonempty}) ∪
        ({w | w.2.1 = 2} ∩ {w | (window w.1 a (Ioi w.2.2.2.1) ∩ ballUnion i).Nonempty}) ∪
        ({w | w.2.1 = 3} ∩ {w | (germ w.1 a w.2.2.2.1 ∩ ballUnion i).Nonempty}) ∪
        ({w | w.2.1 = 4} ∩ {w | (closure (arcRaw w.1 a w.2.2.2.1 w.2.2.2.2) ∩ ballUnion i).Nonempty})) := by
    ext ⟨v, k, a, l, h⟩
    simp only [mem_preimage, mem_singleton_iff, placesOf, decide_eq_true_eq, shapeSet, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_union,
      exists_eq_left']
    split_ifs with h1 h2 h3 h4 <;> simp_all
  rw [e]
  refine .iUnion fun a => (ha (measurableSet_singleton a)).inter (.union (.union (.union ?_ ?_) ?_) ?_)
  · exact (hk (measurableSet_singleton 1)).inter (window_measurable a hv (J := {q | q.2 ∈ Ioo q.1.2.2.2.1 q.1.2.2.2.2})
      ((measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter (measurableSet_lt measurable_snd (hh.comp measurable_fst))) hU)
  · exact (hk (measurableSet_singleton 2)).inter (window_measurable a hv (J := {q | q.2 ∈ Ioi q.1.2.2.2.1})
      (measurableSet_lt (hl.comp measurable_fst) measurable_snd) hU)
  · exact (hk (measurableSet_singleton 3)).inter (germ_measurable a hv hl hU)
  · exact (hk (measurableSet_singleton 4)).inter (arc_measurable a hv hl hh hU)

end CriticalFK.P1823
#print axioms CriticalFK.P1823.places_measurable
