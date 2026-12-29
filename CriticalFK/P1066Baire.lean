import CriticalFK.P1082Plan

/-! Baire category in one abstract tree: generic points carry a full branch
with unbounded heights. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1066
open S10 P801

variable (D : JordanHierarchy)

def level (n : ℕ) : Set ST3.Sphere :=
  ⋃ a : {a : Address // D.tree.active a ∧ a.length = n}, D.tree.domain a

def high (M : ℕ) : Set ST3.Sphere :=
  ⋃ a : {a : Address // D.tree.active a ∧ (M : ℝ) < D.height a}, D.tree.domain a

theorem level_open (n : ℕ) : IsOpen (level D n) := isOpen_iUnion fun a => D.tree.isOpen a
theorem high_open (n : ℕ) : IsOpen (high D n) := isOpen_iUnion fun a => D.tree.isOpen a

theorem active_nonempty {a : Address} (ha : D.tree.active a) (hne : a ≠ []) :
    (D.tree.domain a).Nonempty := by
  obtain ⟨f, hf⟩ := D.jordan a hne ha
  exact ⟨f (pt 0), hf.1.1.2.2.1.mapsTo ⟨0, Metric.mem_ball_self one_pos, rfl⟩⟩

theorem domain_sub_root {a : Address} (ha : D.tree.active a) :
    D.tree.domain a ⊆ D.tree.domain [] := by
  simpa only [List.append_nil] using D.tree.domain_suffix a [] (by simpa using ha)

theorem level_dense (n : ℕ) : D.tree.domain [] ⊆ closure (level D n) := by
  induction n with
  | zero =>
    exact subset_closure.trans (closure_mono (subset_iUnion
      (fun a : {a : Address // D.tree.active a ∧ a.length = 0} => D.tree.domain a)
      ⟨[], D.root_active, rfl⟩))
  | succ n ih =>
    refine ih.trans (closure_minimal ?_ isClosed_closure)
    refine iUnion_subset fun a => (D.dense_children a a.2.1).trans (closure_mono ?_)
    refine iUnion_subset fun i => iUnion_subset fun hi => ?_
    exact subset_iUnion (fun a : {a : Address // D.tree.active a ∧ a.length = n + 1} =>
      D.tree.domain a) ⟨i :: a, hi, by simp [a.2.2]⟩

/-- Extending an open set, dense in the root, outside the closure of the root. -/
theorem dense_ext {R U : Set ST3.Sphere} (h : R ⊆ closure U) :
    Dense (U ∪ (closure R)ᶜ) := by
  intro x
  by_cases hx : x ∈ closure R
  · exact closure_mono subset_union_left (closure_minimal h isClosed_closure hx)
  · exact subset_closure (Or.inr hx)

/-- A point in cells of every depth has a branch of addresses. -/
theorem exists_addresses {z : ST3.Sphere} (hz : ∀ n, z ∈ level D n) :
    ∃ a : ℕ → Address, a 0 = [] ∧ (∀ n, D.tree.active (a n)) ∧
      (∀ n, ∃ i, a (n + 1) = i :: a n) ∧ (∀ n, z ∈ D.tree.domain (a n)) ∧
      ∀ n, (a n).length = n := by
  simp only [level, mem_iUnion] at hz
  choose a ha using hz
  refine ⟨fun n => (a n : Address), List.length_eq_zero_iff.1 (a 0).2.2,
    fun n => (a n).2.1, fun n => ?_, ha, fun n => (a n).2.2⟩
  obtain ⟨i, b, hb⟩ : ∃ i b, (a (n + 1) : Address) = i :: b :=
    List.exists_cons_of_length_eq_add_one (a (n + 1)).2.2
  have hact : D.tree.active (i :: b) := hb ▸ (a (n + 1)).2.1
  have hl : b.length = n := by
    have := (a (n + 1)).2.2
    rw [hb] at this
    simpa using this
  refine ⟨i, hb.trans (congrArg (i :: ·) ?_)⟩
  exact P1082.overlap_eq_of_length D.tree (D.tree.parent_active i b hact) (a n).2.1
    (D.tree.child_closure i b hact (subset_closure (hb ▸ ha (n + 1)))) (ha n)
    (hl.trans (a n).2.2.symm)

theorem dense_levels : Dense (⋂ n, (level D n ∪ (closure (D.tree.domain []))ᶜ)) :=
  dense_iInter_of_isOpen (fun n => (level_open D n).union isClosed_closure.isOpen_compl)
    fun n => dense_ext (level_dense D n)

/-- Shrinkage and Baire: every open set meeting the root contains a cell. -/
theorem exists_cell {O : Set ST3.Sphere} (hO : IsOpen O)
    (hn : (O ∩ D.tree.domain []).Nonempty) :
    ∃ a, D.tree.active a ∧ D.tree.domain a ⊆ O := by
  obtain ⟨z, hzO, hz⟩ := (dense_levels D).inter_open_nonempty _
    (hO.inter (D.tree.isOpen [])) hn
  have hz' : ∀ n, z ∈ level D n := fun n =>
    (mem_iInter.1 hz n).resolve_right fun h => h (subset_closure hzO.2)
  obtain ⟨a, _, ha, hs, hm, _⟩ := exists_addresses D hz'
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hzO.1
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (D.shrink a ha hs)).2 ε hε).exists
  refine ⟨a n, ha n, fun x hx => hb (lt_of_le_of_lt ?_ hn)⟩
  exact Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx (hm n)

variable {D}

theorem climb (hp : ∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap)
    {a : Address} (ha : D.tree.active a) (n : ℕ) :
    ∃ b, D.tree.active b ∧ (0 < n → b ≠ []) ∧ D.tree.domain b ⊆ D.tree.domain a ∧
      D.height b = D.height a + n * (2 * heightGap) := by
  induction n with
  | zero => exact ⟨a, ha, by simp, subset_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, _, hs, hh⟩ := ih
    obtain ⟨i, hi, he⟩ := hp b hb
    refine ⟨i :: b, hi, fun _ => List.cons_ne_nil _ _,
      (subset_closure.trans (D.tree.child_closure i b hi)).trans hs, ?_⟩
    rw [he, hh]
    push_cast
    ring

theorem high_dense (hp : ∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap) (M : ℕ) :
    D.tree.domain [] ⊆ closure (high D M) := by
  intro x hx
  refine mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨a, ha, hs⟩ := exists_cell D hO ⟨x, hxO, hx⟩
  have hg : 0 < 2 * heightGap := mul_pos two_pos heightGap_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (((M : ℝ) - D.height a) / (2 * heightGap))
  obtain ⟨b, hb, hne, hsub, hh⟩ := climb hp ha (n + 1)
  obtain ⟨y, hy⟩ := active_nonempty D hb (hne n.succ_pos)
  refine ⟨y, hs (hsub hy), mem_iUnion.2 ⟨⟨b, hb, ?_⟩, hy⟩⟩
  rw [div_lt_iff₀ hg] at hn
  rw [hh]
  push_cast
  linarith

/-- The tree lemma `P1082.Gap1`, exactly as typed there. -/
theorem dense_treeBranches : P1082.Gap1 := by
  intro D hp
  let R := D.tree.domain []
  let G := (⋂ n, (level D n ∪ (closure R)ᶜ)) ∩ ⋂ M, (high D M ∪ (closure R)ᶜ)
  have ho (U : ℕ → Set ST3.Sphere) (hU : ∀ n, IsOpen (U n)) :
      IsGδ (⋂ n, (U n ∪ (closure R)ᶜ)) :=
    IsGδ.iInter fun n => ((hU n).union isClosed_closure.isOpen_compl).isGδ
  have hG : IsGδ G := (ho _ (level_open D)).inter (ho _ (high_open D))
  have hd : Dense G := (dense_levels D).inter_of_Gδ (ho _ (level_open D)) (ho _ (high_open D))
    (dense_iInter_of_isOpen
      (fun n => (high_open D n).union isClosed_closure.isOpen_compl)
      fun n => dense_ext (high_dense hp n))
  refine ⟨G ∩ R, hG.inter (D.tree.isOpen []).isGδ, inter_subset_right, ?_, ?_⟩
  · rw [inter_comm]
    exact fun x hx => hd.open_subset_closure_inter (D.tree.isOpen []) hx
  · rintro z ⟨⟨h1, h2⟩, hzR⟩
    have hoff (U : ℕ → Set ST3.Sphere) (h : z ∈ ⋂ n, (U n ∪ (closure R)ᶜ)) (n : ℕ) : z ∈ U n :=
      (mem_iInter.1 h n).resolve_right fun h => h (subset_closure hzR)
    obtain ⟨a, h0, ha, hs, hm, hl⟩ := exists_addresses D (hoff _ h1)
    refine ⟨⟨a, h0, ha, hs, hm, fun M => ?_⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_ge M
    obtain ⟨⟨b, hb, hbN⟩, hzb⟩ := mem_iUnion.1 (hoff _ h2 N)
    refine ⟨b.length, ?_⟩
    rw [P1082.overlap_eq_of_length D.tree (ha b.length) hb (hm _) hzb (hl _)]
    exact hN.trans_lt hbN

end CriticalFK.P1066
