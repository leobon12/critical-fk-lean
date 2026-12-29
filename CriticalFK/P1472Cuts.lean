import CriticalFK.P1823Plan
import CriticalFK.P1819Borel
import CriticalFK.P599Plan

/-! P1472: the pairs (tree, marks) for which neutral marks and rational fractions between two cuts are no jump times form a Borel set `Generic`;
by `P1823.Gap3` it has full measure for all extractions of one kind. So it can be the set G of `P1472.shared_limit`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1472
open I01 P1823

/-- Names of the possible cuts of a node: the start, a jump, a neutral mark. -/
abbrev CutName := Option (ℕ ⊕ (ℚ × ℚ × ℕ))

abbrev TM := S12.PrimaryInput × MosaicMarks

def cutTime (a : S12.Address) (q : TM) : CutName → ℝ≥0
  | none => 0
  | some (.inl k) => (q.1 a).elim (fun _ => 0) fun v => jumpTime k (P1153.path v)
  | some (.inr (lo,hi,k)) => (mosaicTime q.2 (.mark lo hi k)).toNNReal

def CutOk (a : S12.Address) (q : TM) : CutName → Prop
  | none => True
  | some (.inl k) => jumpAt q.1 a (cutTime a q (some (.inl k))) ≠ 0
  | some (.inr (lo,hi,k)) => 0 ≤ lo ∧ lo < hi ∧ 0 ≤ mosaicTime q.2 (.mark lo hi k)

/-- Marks, and fractions between different cuts, are no jump times. -/
def Generic : Set TM := {q | ∀ a, (∀ lo hi k, CutOk a q (some (.inr (lo,hi,k))) → jumpAt q.1 a (cutTime a q (some (.inr (lo,hi,k)))) = 0) ∧
  ∀ n n', CutOk a q n → CutOk a q n' → cutTime a q n ≠ cutTime a q n' → ∀ r : ℚ, 0 < r → r < 1 →
    jumpAt q.1 a ((cutTime a q n : ℝ) + r * ((cutTime a q n' : ℝ) - cutTime a q n)).toNNReal = 0}

theorem mark_measurable (lo hi : ℚ) (k : ℕ) : Measurable fun q : TM => mosaicTime q.2 (.mark lo hi k) :=
  (((measurable_pi_apply (4, [], k)).comp measurable_snd.fst : Measurable fun q : TM => q.2.1 (4, [], k)).const_mul _).const_add _

theorem cutTime_measurable (a : S12.Address) (n : CutName) : Measurable fun q : TM => cutTime a q n := by
  rcases n with _ | k | ⟨lo,hi,k⟩
  · exact measurable_const
  · exact (measurable_const.sumElim ((jumpTime_measurable k).comp P661.path_measurable)).comp ((measurable_pi_apply a).comp measurable_fst)
  · exact (mark_measurable lo hi k).real_toNNReal

theorem jump_read (a : S12.Address) {f : TM → ℝ≥0} (hf : Measurable f) : Measurable fun q : TM => jumpAt q.1 a (f q) :=
  (jumpAt_measurable a).comp (measurable_fst.prodMk hf)

theorem cutOk_measurable (a : S12.Address) (n : CutName) : MeasurableSet {q : TM | CutOk a q n} := by
  rcases n with _ | k | ⟨lo,hi,k⟩
  · exact .univ
  · exact (measurableSet_eq_fun (jump_read a (cutTime_measurable a (some (.inl k)))) measurable_const).compl
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_le measurable_const (mark_measurable lo hi k)))

theorem generic_measurable : MeasurableSet Generic := by
  have imp : ∀ {A B : Set TM}, MeasurableSet A → MeasurableSet B → MeasurableSet {q | q ∈ A → q ∈ B} := fun {A B} hA hB => by
    have : {q | q ∈ A → q ∈ B} = Aᶜ ∪ B := by ext q; simp [imp_iff_not_or]
    rw [this]; exact hA.compl.union hB
  have z : ∀ a {f : TM → ℝ≥0}, Measurable f → MeasurableSet {q : TM | jumpAt q.1 a (f q) = 0} := fun a f hf =>
    measurableSet_eq_fun (jump_read a hf) measurable_const
  have e : Generic = ⋂ a, ((⋂ lo, ⋂ hi, ⋂ k, {q | q ∈ {q | CutOk a q (some (.inr (lo,hi,k)))} →
      q ∈ {q : TM | jumpAt q.1 a (cutTime a q (some (.inr (lo,hi,k)))) = 0}}) ∩
      ⋂ n, ⋂ n', ⋂ r : ℚ, {q | q ∈ {q | CutOk a q n} ∩ {q | CutOk a q n'} ∩ {q | cutTime a q n = cutTime a q n'}ᶜ ∩ {_q | 0 < r ∧ r < 1} →
        q ∈ {q : TM | jumpAt q.1 a ((cutTime a q n : ℝ) + r * ((cutTime a q n' : ℝ) - cutTime a q n)).toNNReal = 0}}) := by
    ext q
    simp only [Generic, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
    exact forall_congr' fun a => and_congr_right fun _ => ⟨fun h n n' r hh => h n n' hh.1.1.1 hh.1.1.2 hh.1.2 r hh.2.1 hh.2.2,
      fun h n n' h1 h2 h3 r h4 h5 => h n n' r ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩
  rw [e]
  refine .iInter fun a => .inter (.iInter fun lo => .iInter fun hi => .iInter fun k => imp (cutOk_measurable a _) (z a (cutTime_measurable a _)))
    (.iInter fun n => .iInter fun n' => .iInter fun r => imp ?_ (z a ?_))
  · exact (((cutOk_measurable a n).inter (cutOk_measurable a n')).inter
      (measurableSet_eq_fun (cutTime_measurable a n) (cutTime_measurable a n')).compl).inter (.const _)
  · have h1 := (cutTime_measurable a n).coe_nnreal_real
    have h2 := (cutTime_measurable a n').coe_nnreal_real
    exact (h1.add ((h2.sub h1).const_mul _)).real_toNNReal

/-- What `P1823.Gap3` says about one node. -/
def Free (m : MosaicMarks) (v : S12.PrimaryNode) : Prop :=
  (∀ (lo hi : ℚ) (k : ℕ) (σ : ℝ≥0), 0 ≤ lo → lo < hi → (σ : ℝ) = mosaicTime m (.mark lo hi k) → P1153.G (P1153.path v) σ = 0) ∧
  ∀ θ θ' : ℝ≥0, IsCut m v θ → IsCut m v θ' → θ ≠ θ' → ∀ r : ℚ, 0 < r → r < 1 → ∀ σ : ℝ≥0,
    (σ : ℝ) = θ + r * ((θ' : ℝ) - θ) → P1153.G (P1153.path v) σ = 0

theorem jumpAt_node {q : TM} {a : S12.Address} {v : S12.PrimaryNode} (hv : q.1 a = .inr v) (σ : ℝ≥0) :
    jumpAt q.1 a σ = P1153.G (P1153.path v) σ := by unfold jumpAt; rw [hv]; rfl

/-- A cut has a name. -/
theorem cut_name {q : TM} {a : S12.Address} {v : S12.PrimaryNode} (hv : q.1 a = .inr v) {θ : ℝ≥0} (h : IsCut q.2 v θ) :
    ∃ n, CutOk a q n ∧ cutTime a q n = θ := by
  rcases h with rfl | h | ⟨lo, hi, k, h1, h2, h3⟩
  · exact ⟨none, trivial, rfl⟩
  · obtain ⟨k, hk⟩ := jump_enum h
    have e : cutTime a q (some (.inl k)) = θ := by simp only [cutTime, hv, Sum.elim_inr, hk]
    refine ⟨some (.inl k), ?_, e⟩
    change jumpAt q.1 a (cutTime a q (some (.inl k))) ≠ 0
    rw [e, jumpAt_node hv]; exact h
  · refine ⟨some (.inr (lo,hi,k)), ⟨h1, h2, h3 ▸ θ.2⟩, ?_⟩
    change (mosaicTime q.2 (.mark lo hi k)).toNNReal = θ
    rw [← h3, Real.toNNReal_coe]

theorem name_cut {q : TM} {a : S12.Address} {v : S12.PrimaryNode} (hv : q.1 a = .inr v) {n : CutName} (h : CutOk a q n) :
    IsCut q.2 v (cutTime a q n) := by
  rcases n with _ | k | ⟨lo,hi,k⟩
  · exact .inl rfl
  · refine .inr (.inl ?_)
    rw [← jumpAt_node hv]; exact h
  · exact .inr (.inr ⟨lo, hi, k, h.1, h.2.1, Real.coe_toNNReal _ h.2.2⟩)

theorem generic_free {q : TM} (h : q ∈ Generic) {a : S12.Address} {v : S12.PrimaryNode} (hv : q.1 a = .inr v) : Free q.2 v := by
  obtain ⟨h1, h2⟩ := h a
  constructor
  · intro lo hi k σ q1 q2 q3
    have := h1 lo hi k ⟨q1, q2, q3 ▸ σ.2⟩
    rw [jumpAt_node hv] at this
    have e : cutTime a q (some (.inr (lo,hi,k))) = σ := by
      change (mosaicTime q.2 (.mark lo hi k)).toNNReal = σ
      rw [← q3, Real.toNNReal_coe]
    rwa [e] at this
  · intro θ θ' c c' hne r r0 r1 σ hσ
    obtain ⟨n, o, rfl⟩ := cut_name hv c
    obtain ⟨n', o', rfl⟩ := cut_name hv c'
    have := h2 n n' o o' hne r r0 r1
    rwa [jumpAt_node hv, ← hσ, Real.toNNReal_coe] at this

theorem generic_of {q : TM} (h : ∀ a v, q.1 a = .inr v → Free q.2 v) : q ∈ Generic := by
  intro a
  cases hv : q.1 a with
  | inl u =>
    have z : ∀ σ, jumpAt q.1 a σ = 0 := fun σ => by unfold jumpAt; rw [hv]; rfl
    exact ⟨fun _ _ _ _ => z _, fun _ _ _ _ _ _ _ _ => z _⟩
  | inr v =>
    obtain ⟨h1, h2⟩ := h a v hv
    refine ⟨fun lo hi k o => ?_, fun n n' o o' hne r r0 r1 => ?_⟩
    · rw [jumpAt_node hv]; exact h1 lo hi k _ o.1 o.2.1 (Real.coe_toNNReal _ o.2.2)
    · rw [jumpAt_node hv]
      refine h2 _ _ (name_cut hv o) (name_cut hv o') hne r r0 r1 _ (Real.coe_toNNReal _ ?_)
      have r0' : (0:ℝ) < r := by exact_mod_cast r0
      have r1' : (r:ℝ) < 1 := by exact_mod_cast r1
      nlinarith [(cutTime a q n).2, (cutTime a q n').2, mul_nonneg r0'.le (cutTime a q n').2, mul_nonneg (sub_nonneg.2 r1'.le) (cutTime a q n).2]

theorem kind_of {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : P599.IsMarked κ p) : P560.Kind p := by
  cases κ with
  | free => exact .inl h
  | unit n => exact .inr ⟨n, h.1⟩

/-- **`Generic` has full measure**, by `P1823.Gap3`. -/
theorem generic_ae (h : CriticalFK.P1823.Gap3) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P599.IsMarked κ p) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ Generic :=
  (h Ω p (kind_of hp)).mono fun _ hz => generic_of hz

end CriticalFK.P1472
#print axioms CriticalFK.P1472.generic_measurable
#print axioms CriticalFK.P1472.generic_ae
