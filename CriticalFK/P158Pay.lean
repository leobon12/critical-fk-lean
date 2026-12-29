import CriticalFK.P158Nodes
import CriticalFK.P158Law
import CriticalFK.P158Path

/-! The law of the areas of the children of a node, from the marked kernels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S07 P156

variable {c s : ℝ} {Q : Measure (RecursiveInput × ST3.LoopCollection)}

theorem nodes_ok (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    NullMeasurableSet (Lb c a) Q ∧ ∀ᵐ w ∂Q.restrict (Lb c a), (jumpNode c w a).isSome := by
  induction a using List.reverseRecOn with
  | nil => rw [Lb_nil]; exact ⟨.univ, .of_forall fun w => rfl⟩
  | append_singleton a k ih =>
    obtain ⟨h1, h2, -⟩ := hT a _ (Lb_past c a) ih.2
    have hB : NullMeasurableSet {w | lj k (pth c a w) ≠ 0} (Q.restrict (Lb c a)) :=
      (measurable_branchPath.comp_aemeasurable h1).nullMeasurable (measurableSet_lj k)
    rw [Lb_snoc]
    refine ⟨(nullMeasurableSet_restrict ih.1).1 hB, ?_⟩
    rw [← Measure.restrict_restrict₀ hB]
    refine (ae_restrict_iff'₀ hB).2 ?_
    filter_upwards [ih.2, h2] with w hw hM hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨-, n, ch, -, hn, -⟩ := label_child hM.2 hk
    rw [jumpNode_snoc, hv, Option.bind_some, ← jumpBranch_some hv, hn]; rfl

theorem all_ok (hT : TreeMarkedLaw s Q c) : ∀ᵐ w ∂Q, Alg s c w := by
  refine ae_all_iff.2 fun a => ?_
  have h := (nodes_ok hT a).2.and (hT a _ (Lb_past c a) (nodes_ok hT a).2).2.1
  exact (ae_restrict_iff'₀ (nodes_ok hT a).1).1 h

theorem aem_branch (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    AEMeasurable (fun w => jumpBranch c w a) (Q.restrict (Lb c a)) :=
  (hT a _ (Lb_past c a) (nodes_ok hT a).2).1

theorem aem_pth (hT : TreeMarkedLaw s Q c) (a : List ℕ) : AEMeasurable (pth c a) (Q.restrict (Lb c a)) :=
  measurable_branchPath.comp_aemeasurable (aem_branch hT a)

/-- The disk of a node. -/
def nd (c : ℝ) (a : List ℕ) (w : RecursiveInput × ST3.LoopCollection) : S05.D :=
  (jumpBranch c w a).parent.disk

/-- A default injective choice. -/
def dflt (i : ℕ) : ℝ≥0 × Side := ((i : ℝ≥0), .left)

/-- The jumps with the labels in `S`. -/
def pk (S : Finset ℕ) (B : Set CornerPath) (v : CornerPath) (i : Fin S.card) : ℝ≥0 × Side :=
  if v ∈ B then (P142.code (jumpEnumeration v (S.orderEmbOfFin rfl i))).2 else dflt i

lemma pk_eq {S : Finset ℕ} {B : Set CornerPath} (hB : ∀ v ∈ B, ∀ k ∈ S, lj k v ≠ 0) {v : CornerPath}
    (hv : v ∈ B) (i : Fin S.card) :
    jumpEnumeration v (S.orderEmbOfFin rfl i) = some (pk S B v i) := by
  obtain ⟨j, hj⟩ := (lj_ne _ _).1 (hB v hv _ (S.orderEmbOfFin_mem rfl i))
  rw [pk, ite_eq_left hv, hj]; rfl

lemma pk_inj {S : Finset ℕ} {B : Set CornerPath} (hB : ∀ v ∈ B, ∀ k ∈ S, lj k v ≠ 0) (v : CornerPath) :
    Function.Injective (pk S B v) := by
  intro i i' h
  by_cases hv : v ∈ B
  · have h1 := pk_eq hB hv i; have h2 := pk_eq hB hv i'
    rw [h] at h1
    exact (S.orderEmbOfFin rfl).injective ((P142.isJumpEnumeration.2 v).2 _ _ _ h1 h2)
  · simp only [pk, ite_eq_right hv, dflt, Prod.mk.injEq, Nat.cast_inj, and_true] at h
    exact Fin.ext h

lemma pk_meas (S : Finset ℕ) {B : Set CornerPath} (mB : MeasurableSet B) : Measurable (pk S B) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact Measurable.ite mB (measurable_code _).snd measurable_const

/-- **The kernels of finitely many children.** -/
theorem cyl (hT : TreeMarkedLaw s Q c) (a : List ℕ) (S : Finset ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) (hB : ∀ v ∈ B, ∀ k ∈ S, lj k v ≠ 0) {f : S05.D → ℝ≥0∞} (mf : Measurable f)
    (hf : S05.RootInvariant 2 f) (hf1 : ∀ d, f d ≤ 1) :
    ∫⁻ w in pth c a ⁻¹' B, ∏ k ∈ S, f (nd c (a ++ [k]) w) ∂Q.restrict (Lb c a) =
      ∫⁻ w in pth c a ⁻¹' B, ∏ k ∈ S, ∫⁻ d, f d ∂S05.K 2 (jumpSize (pth c a w) k) ∂Q.restrict (Lb c a) := by
  have hF := (hT a _ (Lb_past c a) (nodes_ok hT a).2).2.2.2.1
  have hE := hF S.card (pk S B) (pk_meas S mB) (pk_inj hB) (fun _ => f) (fun _ => mf) (fun _ => hf)
    (fun _ d => hf1 d) B mB fun v hv i => ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, pk_eq hB hv i⟩
  have hNB : NullMeasurableSet (pth c a ⁻¹' B) (Q.restrict (Lb c a)) :=
    (aem_pth hT a).nullMeasurable mB
  have hprod : ∀ g : ℕ → ℝ≥0∞, ∏ i : Fin S.card, g (S.orderEmbOfFin rfl i) = ∏ k ∈ S, g k := fun g => by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv (S.orderIsoOfFin rfl).toEquiv _ _ fun i => rfl
  have hmem : ∀ᵐ w ∂(Q.restrict (Lb c a)).restrict (pth c a ⁻¹' B), pth c a w ∈ B ∧ w ∈ Lb c a ∧ Alg s c w := by
    refine (ae_restrict_mem₀ hNB).and (ae_restrict_of_ae ?_)
    exact (ae_restrict_mem₀ (nodes_ok hT a).1).and (ae_restrict_of_ae (all_ok hT))
  refine Eq.trans (lintegral_congr_ae ?_) (hE.trans (lintegral_congr_ae ?_))
  · filter_upwards [hmem] with w hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [← hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hk := hB _ h1 _ (S.orderEmbOfFin_mem rfl i)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h3 a h2).1
    obtain ⟨j, n, ch, b1, b2, b3, -, -, b6⟩ := label_child (h3 a h2).2.2 hk
    have hst : ∃ st, treeStates c w.1 v = some st := by
      by_contra hn
      have : treeStates c w.1 v = none := by
        rcases h : treeStates c w.1 v with _ | st
        · rfl
        · exact absurd ⟨st, h⟩ hn
      have hb : jumpBranch c w a = emptyBranch S05.D (parentComponent (geometricMarks 0 0)) := by
        rw [jumpBranch_some hv]; simp only [treeBranch, this]
      rw [hb] at b3
      cases b3
    obtain ⟨st, hst⟩ := hst
    obtain ⟨hb, hs⟩ := node_snoc h3 h2 hv hst
    obtain ⟨n', ch', c1, c2, -, -, c5⟩ := hs _ hk
    rw [hb] at b2 b3
    have e1 : n = n' := Option.some.inj (b2.symm.trans c1)
    subst e1
    have e2 : ch = ch' := Option.some.inj (b3.symm.trans c2)
    subst e2
    have e3 : j = pk S B (pth c a w) i := Option.some.inj (b1.symm.trans (pk_eq hB h1 i))
    rw [← e3, b6 f]
    change f (jumpBranch c w (a ++ [_])).parent.disk = f ch.disk
    rw [c5]; rfl
  · filter_upwards [hmem] with w hx
    have h1 := hx.1
    rw [← hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := pk_eq hB h1 i
    unfold branchJumpKernel jumpSize
    rw [this]

end CriticalFK.P158
