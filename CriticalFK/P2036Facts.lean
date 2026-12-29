import CriticalFK.P1860
import CriticalFK.P1552Core
import CriticalFK.P1336Side
import CriticalFK.P1480Side
import CriticalFK.P1730

/-! P2036, part 1: what is used of the tree and of the places of one embedded input, for `P1552.Gap1` (births). `TreeFacts` speaks of the input only, for surfaces of
every kind; it holds at every good sample (`facts_of`). The new fact is `still_of`: at the birth of a positive child with direction bit d the
side which is not named by d does not jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2036
open I01 P1153 P1374
open P594 (perimOf)
open P560 (sourceOf LabelFine)

/-- The node at an address (a fixed one if there is none). -/
def nd (v : K13.Input) (a : S12.Address) : S12.PrimaryNode := P661.nodePart (v.1 a)

/-- Jump of one side. -/
def jmp (w : S12.SidePath) (k : Fin 2) (τ : ℝ≥0) : ℝ := P1311.cd w k τ - Function.leftLim (P1311.cd w k) τ

/-- The side which stays when a positive child with this direction bit is born (true: the child is on the right). -/
def restIx (d : Bool) : Fin 2 := if d then 0 else 1

/-- The clauses which are measurable up to null sets because they are projections. -/
structure Core (v : K13.Input) : Prop where
  node : ∀ a, v.1 a = .inr (nd v a)
  top : ∀ a, life (nd v a) ≠ ⊤
  blue : sourceOf (v.1 []) ≠ 0
  red : sourceOf (v.1 [0]) ≠ 0
  last : ∀ a τ, G (path (nd v a)) τ ≠ 0 → (τ : ℝ≥0∞) < life (nd v a)
  ties : ∀ a σ τ, G (path (nd v a)) σ ≠ 0 → |G (path (nd v a)) σ| = |G (path (nd v a)) τ| → σ = τ
  dense : ∀ a (q r : ℚ), 0 ≤ q → q < r → ENNReal.ofReal r ≤ life (nd v a) → ∃ σ : ℝ≥0, ((q : ℝ) < σ ∧ (σ : ℝ) < r) ∧ G (path (nd v a)) σ ≠ 0
  anti : ∀ a k, perimOf (v.1 (P873.child a (k + 1))) < perimOf (v.1 (P873.child a k))
  kid : ∀ a k, ∃ τ, G (path (nd v a)) τ ≠ 0 ∧ perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ|
  jump : ∀ a τ, G (path (nd v a)) τ ≠ 0 → ∃ k, perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ|
  still : ∀ a k τ, (nd v (P873.child a k)).2.1 = true → G (path (nd v a)) τ ≠ 0 → perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ| →
    jmp (path (nd v a)) (restIx (nd v (P873.child a k)).2.2.1) τ = 0
  mesh : ∀ ε : ℚ, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A → ∀ z : ST1.Sphere × ST1.Sphere, z.1 ∈ K13.placed v a → z.2 ∈ K13.placed v a →
    dist z.1 z.2 ≤ ε

/-- **What is used of an input.** -/
structure TreeFacts (v : K13.Input) : Prop extends Core v where
  labels : LabelFine v.1

section sample
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **The side of a positive child.** -/
theorem still_of (H : P1587.Fine p ω) (ht : P1159.TreeGood (p.limit ω).tree) {a : S12.Address} {v w : S12.PrimaryNode} {k : ℕ}
    (hv : (p.limit ω).tree a = .inr v) (hw : (p.limit ω).tree (P873.child a k) = .inr w) (hpos : w.2.1 = true) {τ : ℝ≥0}
    (h0 : G (path v) τ ≠ 0) (hτ : perimOf ((p.limit ω).tree (P873.child a k)) = |G (path v) τ|) :
    jmp (path v) (restIx w.2.2.1) τ = 0 := by
  obtain ⟨I, τ', h1, hI, hk⟩ := P1483.kid_step H.base H.full hv k
  have h2 := P1848.kid_perim H hv hI hk
  obtain rfl : τ' = τ := ht.ties a v hv _ _ h1 (h2.trans hτ)
  have hpk := P1374.kid_pos H.base hv hI h1
  obtain ⟨ε₀, h3, h4⟩ := hI
  have key : ∀ ε : ℝ, 0 < ε → |jmp (path v) (restIx w.2.2.1) τ'| ≤ ε + ε := by
    intro ε hε
    obtain ⟨j, ⟨e, c, he, hc, hk⟩, h5, ⟨c', l, hc', k2, k3⟩, hP, hsg, hp⟩ := (hk.and ((h4 _ (min_le_left ε₀ ε)).and
      ((P1336.linked H.base hv (lt_min h3 hε)).and ((H.base.scale.eventually_gt_atTop 1).and
        ((P1587.signs_ev hw (H.base.node _)).and hpk))))).exists
    cases hc.symm.trans hc'
    obtain ⟨s1, s2⟩ := hsg _ hk
    have hchild := hp e he
    obtain ⟨z, -, hz2, hz3, -⟩ := P1479.state_before hc he
    obtain ⟨k5, k6⟩ := P1311.link_sides hP k2 (h5 _ k3) (restIx w.2.2.1)
    have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
    rw [ht] at he
    have hst := P1336.other_side (sides_step _ c he)
    have hsame : P1311.sd (P661.callerSides (p.finite j ω).2.1 c (I j + 1)) (restIx w.2.2.1) =
        P1311.sd (P661.callerSides (p.finite j ω).2.1 c (I j)) (restIx w.2.2.1) := by
      cases hs : e.step with
      | bridge s i =>
        exfalso
        have : (detachedCaller (p.finite j ω).2.1 c e).positive = false := by
          unfold detachedCaller
          rw [hs]
          dsimp only
          split_ifs <;> rfl
        rw [this, hpos] at s1
        cases s1
      | face s runs =>
        have h6 := P1480.face_side hz3 hz2 hs hchild
        have h7 : physicalDirection (p.finite j ω).2.1 e.child.outerFlag = w.2.2.1 := by
          rw [← s2]
          unfold detachedCaller callerDirection
          rw [hs]
          simp [freshCaller]
        rw [h7] at h6
        rw [hs] at hst
        cases hd : w.2.2.1 with
        | true =>
          rw [hd] at h6
          simpa [P1311.sd, restIx] using hst.1 (by simpa [P1336.sideOf] using h6)
        | false =>
          rw [hd] at h6
          simpa [P1311.sd, restIx] using hst.2 (by simpa [P1336.sideOf] using h6)
    rw [hsame] at k5
    have k7 := min_le_right ε₀ ε
    rw [abs_sub_comm] at k5
    exact (abs_sub_le _ _ _).trans (add_le_add (k5.trans k7) (k6.trans k7))
  by_contra hn
  have h6 := abs_pos.2 hn
  linarith [key (|jmp (path v) (restIx w.2.2.1) τ'| / 4) (by positivity)]

end sample

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **Every good sample has the facts.** -/
theorem facts_of (S : P1860.Fit x ω) : TreeFacts (surfaceInput x ω) := by
  have H := S.sam.fine
  have hnd : ∀ a, (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := fun a => by
    obtain ⟨v, hv⟩ := P1160.present_all H.good a
    unfold nd
    rw [show (surfaceInput x ω).1 a = .inr v from hv, hv]; rfl
  have hG := fun a => P1160.node_good H.good (hnd a)
  have hr := fun a => P1860.kids_range H (hnd a)
  refine ⟨⟨hnd, fun a => (hG a).life_top, P1848.source_ne S.sam.typ (P1848.rooted_fresh S.sam.typ H.full (.inl rfl)),
    P1848.source_ne S.sam.typ (P1848.rooted_fresh S.sam.typ H.full (.inr (.inl rfl))),
    fun a τ h => P1860.before_life (hG a).life_top ((hG a).last τ h), fun a => S.sam.tree.ties a _ (hnd a), fun a q r h1 h2 h3 => ?_,
    fun a k => P1860.kids_anti H S.apart a (Nat.lt_succ_self k), fun a k => ?_, fun a τ h => ?_,
    fun a k τ h1 h2 h3 => still_of H S.sam.tree (hnd a) (hnd _) h1 h2 h3, fun ε hε => ?_⟩, S.sam.labels⟩
  · refine (hG a).dense q r h1 h2 ?_
    have := (ENNReal.ofReal_le_iff_le_toReal (hG a).life_top).1 h3
    exact this
  · have : perimOf ((x.primary.limit ω).tree (P873.child a k)) ∈ range fun k => perimOf ((x.primary.limit ω).tree (P873.child a k)) := ⟨k, rfl⟩
    rw [hr a] at this
    exact this
  · have : |G (path (nd (surfaceInput x ω) a)) τ| ∈ {y | ∃ τ, G (path (nd (surfaceInput x ω) a)) τ ≠ 0 ∧ y = |G (path (nd (surfaceInput x ω) a)) τ|} := ⟨τ, h, rfl⟩
    rw [← hr a] at this
    exact this
  · obtain ⟨A, hA⟩ := S.mesh ε (by exact_mod_cast hε)
    refine ⟨A, fun a ha z h1 h2 => ?_⟩
    have h3 := hA a ⟨ha, _, hnd a⟩
    have h4 : closure ((x.primary.limit ω).cell a) ×ˢ closure ((x.primary.limit ω).cell a) ⊆ {z : ST1.Sphere × ST1.Sphere | dist z.1 z.2 ≤ ε} := by
      rw [← closure_prod_eq]
      exact closure_minimal (fun z hz => (h3 _ hz.1 _ hz.2).le) (isClosed_le (by fun_prop) continuous_const)
    exact h4 ⟨P1860.placed_sub a h1, P1860.placed_sub a h2⟩

/-- Almost every sample, for surfaces of every kind. -/
theorem facts_sample (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, TreeFacts (surfaceInput x ω) := (P1860.fit_ae h1 h3 hx).mono fun _ h => facts_of h.1

end CriticalFK.P2036
#print axioms CriticalFK.P2036.facts_sample
