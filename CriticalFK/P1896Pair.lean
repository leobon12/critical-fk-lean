import CriticalFK.P1896Slots
import CriticalFK.P227FiniteOf

/-! P1896: two copies of the exploration with the same field in W₂, comparable central walls and the same finite data: every caller of the one which touches V
has a partner in the other with the same pattern in V, and it is the same caller if it is inside W. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S10 S11 P223 P227

/-- Equal nodes, kinds and sides. -/
structure Twin (C C' : UnroutedCaller) : Prop where
  node : C.node = C'.node
  kind : C.kind = C'.kind
  side : C.interiorSide = C'.interiorSide

theorem Twin.same {C C' : UnroutedCaller} (h : Twin C C') : SameCaller C C' := ⟨by rw [h.node], by rw [h.node], h.kind, h.side⟩

theorem Twin.pattern {C C' : UnroutedCaller} (h : Twin C C') (V : Window) : restrictCaller C V [] = restrictCaller C' V [] := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : stageTrace C = stageTrace C' := by unfold stageTrace; rw [h1]
  have e2 : stageMean C = stageMean C' := by unfold stageMean; rw [h1]
  have e3 : localLayer C V = localLayer C' V := by unfold localLayer; simp only [e1, e2, h1]
  have e4 : componentGrouping C V = componentGrouping C' V := by unfold componentGrouping; simp only [e1, h1]
  have e5 : ∀ N N' : HalfNode, N = N' → win (points N.domain ∩ points V) = win (points N'.domain ∩ points V) := by rintro N _ rfl; rfl
  have e6 : ∀ N N' : HalfNode, N = N' → (⟨⟨closure (frontier (points N.domain) ∩ points V), isClosed_closure⟩, fun _ => 0⟩ : Layer) =
      ⟨⟨closure (frontier (points N'.domain) ∩ points V), isClosed_closure⟩, fun _ => 0⟩ := by rintro N _ rfl; rfl
  exact pattern_ext (e5 _ _ h1) (e6 _ _ h1) e3 e4 h3 h2 ((no_depth C V).trans (no_depth C' V).symm)

variable {K₂ : Set ℂ} {U : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window} {d : DepthReader} {b : ComparisonBase} {s s' : ℕ}

/-- The subtrees below small children are the same: `P227.transfer` with equal nodes. -/
theorem transfer_node (H : Base d b U A O) {n n' : ℕ} {t t' : Side} {a a' : List ℕ} {W W' : Wall} {i : ℕ} {e : List ℕ}
    (hC : CallerAt d (b.scalar s) (b.roots s) n t (a ++ i :: e) W) (hC' : CallerAt d (b.scalar s') (b.roots s') n' t' a' W')
    (hbig : A.Big (callerFrom d (b.scalar s) (b.roots s) n t a)) (hbig' : A.Big (callerFrom d (b.scalar s') (b.roots s') n' t' a'))
    (h : A.pic O (callerFrom d (b.scalar s) (b.roots s) n t a) = A.pic O (callerFrom d (b.scalar s') (b.roots s') n' t' a')) {V : Window} (hV : points V ⊆ K₂) (hVU : V ≤ U)
    (hb : Bornology.IsBounded (points V)) (hin : closure (points (callerFrom d (b.scalar s) (b.roots s) n t (a ++ [i])).node.domain) ⊆ points V) :
    CallerAt d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e) W' ∧
      Twin (callerFrom d (b.scalar s) (b.roots s) n t (a ++ i :: e)) (callerFrom d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e)) := by
  obtain ⟨c1, n1⟩ := ancestor (d := d) hC.wall hC.parity hC.root hC.present
  have pr := hC.present
  rw [n1] at pr
  have hpi : (nextHalf (callerFrom d (b.scalar s) (b.roots s) n t a).root.mean (callerFrom d (b.scalar s) (b.roots s) n t a).node i).present = true := P214.foldl_present _ e _ pr
  have ei : (callerFrom d (b.scalar s) (b.roots s) n t (a ++ [i])).node = nextHalf (callerFrom d (b.scalar s) (b.roots s) n t a).root.mean (callerFrom d (b.scalar s) (b.roots s) n t a).node i :=
    P214.sweepNode_append_singleton _ _ _ a i
  rw [ei] at hin
  have c2 : CanonicalCaller d (b.scalar s') (b.roots s') (callerFrom d (b.scalar s') (b.roots s') n' t' a') := ⟨n', t', a', W', hC'.wall, hC'.parity, hC'.root, rfl, hC'.present⟩
  have hm : (callerFrom d (b.scalar s) (b.roots s) n t a).node.mean = (callerFrom d (b.scalar s') (b.roots s') n' t' a').node.mean := congrArg (fun x : Pic m => x.2.1) h
  have hk : (callerFrom d (b.scalar s) (b.roots s) n t a).kind = (callerFrom d (b.scalar s') (b.roots s') n' t' a').kind := congrArg (fun x : Pic m => x.2.2.1) h
  have hsd : (callerFrom d (b.scalar s) (b.roots s) n t a).interiorSide = (callerFrom d (b.scalar s') (b.roots s') n' t' a').interiorSide := congrArg (fun x : Pic m => x.2.2.2.1) h
  have hr : (callerFrom d (b.scalar s) (b.roots s) n t a).root.mean = (callerFrom d (b.scalar s') (b.roots s') n' t' a').root.mean := congrArg (fun x : Pic m => x.2.2.2.2) h
  have hA : CallerAt d (b.scalar s) (b.roots s) n t a W := ⟨hC.wall, hC.parity, hC.root, by obtain ⟨-, -, -, -, -, -, -, -, hh⟩ := c1; exact hh⟩
  have lv : P214.Live (callerFrom d (b.scalar s) (b.roots s) n t a).node := (P231.child_flags hpi).1
  have lv' : P214.Live (callerFrom d (b.scalar s') (b.roots s') n' t' a').node := ⟨hC'.present, by
    rw [kind_flags hC', ← hk, ← hm, ← hr, ← kind_flags hA]; exact lv.2⟩
  have hs := same_child H c1 c2 hbig hbig' h lv' hpi hV hVU hin hb
  have n2 : (callerFrom d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e)).node = (callerFrom d (b.scalar s) (b.roots s) n t (a ++ i :: e)).node := by
    have h0 : (callerFrom d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e)).node =
      (i :: e).foldl (nextHalf (callerFrom d (b.scalar s') (b.roots s') n' t' a').root.mean) (callerFrom d (b.scalar s') (b.roots s') n' t' a').node := P214.sweepNode_append _ _ _ a' (i :: e)
    rw [h0, n1, List.foldl_cons, List.foldl_cons, hs, hr]
  refine ⟨⟨hC'.wall, hC'.parity, hC'.root, by rw [n2]; exact hC.present⟩, n2.symm, ?_, hsd⟩
  exact P231.kind_append (by simp) (P231.kind_eq hk).2

/-- The central walls of the two copies are comparable in U: the second one leaves U, or they are the same loop. -/
def RootsMeet (U : Window) (J J' : AuxiliaryField) (r r' : ℕ) : Prop :=
  ¬ wallTrace (comparisonWalls J') r' ⊆ onSphere U ∨ wallTrace (comparisonWalls J) r = wallTrace (comparisonWalls J') r'

/-- A bounded side of a wall, read on the sphere. -/
theorem side_inside {W : Wall} (hW : W.Valid) {t : Side} (hc : IsCompact (closure (points (sideWindow W t)))) (hU : closure (points (sideWindow W t)) ⊆ points U) :
    W.side t ⊆ onSphere U := by
  intro x hx
  have hcl : IsClosed (pt '' closure (points (sideWindow W t))) := (hc.image OnePoint.continuous_coe).isClosed
  by_contra hn
  have hx' : x ∈ (pt '' closure (points (sideWindow W t)))ᶜ := fun ⟨z, hz, e⟩ => hn (e ▸ ⟨z, hU hz, rfl⟩)
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ (hcl.isOpen_compl.inter (P209.side_open hW t)) ⟨hx', hx⟩
  exact hz.1 ⟨z, subset_closure (by rw [P209.points_sideWindow hW]; exact hz.2), rfl⟩

/-- A caller of a wall side inside U is a caller of the other copy. -/
theorem copy_side {J J' : AuxiliaryField} (h : P231.CopyPair U J J') {r r' n : ℕ} {t : Side} {a : List ℕ} {W : Wall} (hr' : Rooted J' r')
    (hm : RootsMeet U J J' r r') (hD : CallerAt d J r n t a W) (hc : IsCompact (closure (points (sideWindow W t)))) (hU : closure (points (sideWindow W t)) ⊆ points U) :
    ∃ n' Y, CallerAt d J' r' n' t a Y ∧ Twin (callerFrom d J r n t a) (callerFrom d J' r' n' t a) := by
  have hV := P231.occurs_of h.fair hD.wall hD.parity
  have hWv := P202.valid_of (h.fair.good.valid false) hV
  obtain ⟨k, Y, hn, hside, hnode⟩ := P231.base_copy h.fair h.fair' h.loc h.fld h.lift h.lift' hV (s := t) hU
  have hY : comparisonWalls J' (2 * k + 1) = some Y := (P220.comparisonWalls_odd _ _).trans hn
  have hnd : (callerFrom d J' r' (2 * k + 1) t a).node = (callerFrom d J r n t a).node := by
    rw [P231.caller_node hY, P231.caller_node hD.wall, hnode]
  obtain ⟨R', hR', hRp'⟩ := hr'
  have tR' : wallTrace (comparisonWalls J') r' = R'.loop.trace := by simp [wallTrace, hR']
  have hdis : Disjoint (wallTrace (comparisonWalls J') r') (Y.side t) := by
    rcases hm with hm | hm
    · rw [tR'] at hm ⊢
      exact leaves_disjoint (h.fair'.good.valid false) (P231.occurs_of h.fair' hR' hRp') ⟨_, hn⟩ (by rw [hside]; exact side_inside hWv hc hU) hm
    · rw [← hm, hside]
      rcases hD.root with e | e
      · have : wallTrace (comparisonWalls J) r = W.loop.trace := by simp [wallTrace, ← e, hD.wall]
        rw [this]; exact (P202.side_disj hWv t).symm
      · exact e
  exact ⟨2 * k + 1, Y, ⟨hY, ((h.fair'.good.valid false).1 _ ⟨_, hn⟩).2.1, Or.inr hdis, by rw [hnd]; exact hD.present⟩, hnd.symm, rfl, rfl⟩

/-- Patterns in O₀ of the callers which cross from O₀ out of W. -/
def pats (d : DepthReader) (b : ComparisonBase) (O₀ W : Window) (s : ℕ) : Set CellPattern :=
  {p | ∃ C, CanonicalCaller d (b.scalar s) (b.roots s) C ∧ CrossingCaller C (points O₀) (points W) ∧ p = restrictCaller C O₀ []}

/-- Pictures of the callers which are in no small ball. -/
def pics (d : DepthReader) (b : ComparisonBase) (A : Balls K₂ U δ m) (O : Fin m → Window) (s : ℕ) : Set (Pic m) :=
  {r | ∃ C, CanonicalCaller d (b.scalar s) (b.roots s) C ∧ A.Big C ∧ r = A.pic O C}

/-- **The partner.** -/
theorem partner {V O₀ W : Window} (H : Base d b U A O) (hp : P231.CopyPair U (b.scalar s) (b.scalar s')) (hr : Rooted (b.scalar s') (b.roots s'))
    (hm : RootsMeet U (b.scalar s) (b.scalar s') (b.roots s) (b.roots s')) (h1 : pats d b O₀ W s ⊆ pats d b O₀ W s') (h2 : pics d b A O s ⊆ pics d b A O s')
    (hVO : V ≤ O₀) (hVW : closure (points V) ⊆ points W) (hWK : points W ⊆ K₂) (hWc : IsCompact (closure (points W))) (hWU : W ≤ U)
    (hδ : ∀ x ∈ points V, ∀ y, dist x y < δ → y ∈ points W) {n : ℕ} (hn : Present d b s n)
    (ht : ((frontier (points (slotCaller d b s n).node.domain) ∪ stageTrace (slotCaller d b s n) 0 ∪ stageTrace (slotCaller d b s n) 1) ∩ points V).Nonempty)
    (ht' : (points (slotCaller d b s n).node.domain ∩ points V).Nonempty) :
    ∃ m, Present d b s' m ∧ restrictCaller (slotCaller d b s n) V [] = restrictCaller (slotCaller d b s' m) V [] ∧
      (InternalCaller (slotCaller d b s n) (points V) ∨ InternalCaller (slotCaller d b s' m) (points V) → SameCaller (slotCaller d b s n) (slotCaller d b s' m)) := by
  have hVO' : points V ⊆ points O₀ := hVO
  by_cases hin : closure (points (slotCaller d b s n).node.domain) ⊆ points W
  · suffices ∃ C, CanonicalCaller d (b.scalar s') (b.roots s') C ∧ Twin (slotCaller d b s n) C by
      obtain ⟨C, c1, c2⟩ := this
      obtain ⟨k, k1, rfl⟩ := slot_of hp.fair' hr c1
      exact ⟨k, k1, c2.pattern V, fun _ => c2.same⟩
    obtain ⟨n₀, t, a, X, hC, e⟩ := P231.slot_at hn
    rw [e] at hin ht' ⊢
    have hcpt : ∀ {S : Set ℂ}, closure S ⊆ points W → IsCompact (closure S) := fun h => hWc.of_isClosed_subset isClosed_closure (h.trans subset_closure)
    by_cases h0 : closure (points (callerFrom d (b.scalar s) (b.roots s) n₀ t []).node.domain) ⊆ points W
    · have e0 : (callerFrom d (b.scalar s) (b.roots s) n₀ t []).node.domain = sideWindow X t := by rw [P223.node_eq hC.wall]; rfl
      rw [e0] at h0
      obtain ⟨n', Y, c1, c2⟩ := copy_side hp hr hm hC (hcpt h0) (h0.trans hWU)
      exact ⟨_, ⟨n', t, a, Y, c1.wall, c1.parity, c1.root, rfl, c1.present⟩, c2⟩
    · obtain ⟨a₁, i, f, rfl, h3, h4⟩ := split_at (R := fun a => closure (points (callerFrom d (b.scalar s) (b.roots s) n₀ t a).node.domain) ⊆ points W) a h0 hin
      obtain ⟨c1, -⟩ := ancestor (d := d) hC.wall hC.parity hC.root hC.present
      have hbig : A.Big (callerFrom d (b.scalar s) (b.roots s) n₀ t a₁) := by
        intro j hj
        obtain ⟨x, hx, hxV⟩ := ht'
        have hx' := hj (subset_closure (node_dom _ _ _ _ _ _ hx))
        exact h3 fun y hy => hδ x hxV y (A.small j x hx' y (hj hy))
      obtain ⟨C', hC', hbig', hpic⟩ := h2 ⟨_, c1, hbig, rfl⟩
      obtain ⟨n', t', a', W', k1, k2, k3, rfl, k5⟩ := hC'
      obtain ⟨g1, g2⟩ := transfer_node H hC ⟨k1, k2, k3, k5⟩ hbig hbig' hpic hWK hWU (hWc.isBounded.subset subset_closure) h4
      exact ⟨_, ⟨n', t', _, W', g1.wall, g1.parity, g1.root, rfl, g1.present⟩, g2⟩
  · obtain ⟨C', c1, c2, c3⟩ := h1 ⟨_, hn.1, ⟨ht.mono (inter_subset_inter_right _ hVO'), ht'.mono (inter_subset_inter_right _ hVO'), hin⟩, rfl⟩
    obtain ⟨k, k1, rfl⟩ := slot_of hp.fair' hr c1
    have hVW' : points V ⊆ points W := subset_closure.trans hVW
    exact ⟨k, k1, restrict_smaller hVO c3, fun h => (h.elim (fun h => hin (h.trans hVW')) fun h => c2.2.2 (h.trans hVW')).elim⟩

end CriticalFK.P1896
#print axioms CriticalFK.P1896.partner
