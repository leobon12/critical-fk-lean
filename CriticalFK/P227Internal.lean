import CriticalFK.P227Kids
import CriticalFK.P227Records
import CriticalFK.P231CallersOf

/-! P227: the sets of the internal callers near K take finitely many values over the copies; whole internal subtrees are common. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P227
open S10 S11 P223

variable {d : DepthReader} {b : ComparisonBase} {s s' : ℕ}

/-- The part of the base sample which is used for the internal callers. -/
structure Roots (d : DepthReader) (b : ComparisonBase) (U : Window) : Prop where
  fair : ∀ s, P231.Fair (b.scalar s)
  base : ∀ s r i, Present d b s i → closure (onSphere (slotCaller d b s i).root.domain) ⊆ onSphere U → ∃ k, Present d b r k ∧ SameCaller (slotCaller d b s i) (slotCaller d b r k)

/-- The base wall part of `P231.CommonCallers_of`, without the common internal caller. -/
theorem roots_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hl : P6_1_local) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K U p q P) : ∀ᵐ b ∂P, Roots d b U := by
  obtain ⟨G, g1, g2⟩ := P231.ae_same_walls hh hl U
  filter_upwards [hP.2.2.2.1, P231.ae_scalar hP (P231.ae_fair h1 hb hh), P231.ae_scalar hP g1,
    P231.ae_scalar hP (P208.selected_liftAtWall_of hb hh false), P231.ae_common hP] with b w1 w2 w3 w4 w5
  have pair : ∀ s r, P231.CopyPair U (b.scalar s) (b.scalar r) := fun s r =>
    ⟨w2 s, w2 r, g2 _ (w3 s) _ (w3 r) (w5 s r) false, g2 _ (w3 r) _ (w3 s) (w5 r s) false, w5 s r, w4 s, w4 r⟩
  refine ⟨w2, fun s r i hsi hdes => ?_⟩
  obtain ⟨n₃, s₃, a₃, W₃, hD, e₃⟩ := P231.slot_at hsi
  obtain ⟨R', hR', hRp', hRs'⟩ := w1.1 r
  rw [e₃] at hdes ⊢
  have oV := P231.occurs_of (w2 s) hD.wall hD.parity
  have hVv := P202.valid_of ((w2 s).good.valid false) oV
  have hroot : (callerFrom d (b.scalar s) (b.roots s) n₃ s₃ a₃).root.domain = sideWindow W₃ s₃ := by
    have e : selectedWall (comparisonWalls (b.scalar s)) n₃ = W₃ := by simp [selectedWall, hD.wall]
    show sideWindow (selectedWall (comparisonWalls (b.scalar s)) n₃) s₃ = _
    rw [e]
  rw [hroot] at hdes
  have hU : closure (points (sideWindow W₃ s₃)) ⊆ points U := by
    intro z hz
    have h2 : pt z ∈ closure (onSphere (sideWindow W₃ s₃)) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hdes h2
    exact P202.pt_inj hwz ▸ hw
  have hUs : W₃.side s₃ ⊆ onSphere U := by
    intro x hx
    cases x using OnePoint.rec with
    | coe z => exact ⟨z, hU (subset_closure (by rw [P209.points_sideWindow hVv]; exact hx)), rfl⟩
    | infty =>
      refine hdes ?_
      rw [_root_.mem_closure_iff]
      intro O hO hxO
      obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) OnePoint.infty) _
        (hO.inter (P209.side_open hVv s₃)) ⟨hxO, hx⟩
      exact ⟨_, hz.1, z, by rw [P209.points_sideWindow hVv]; exact hz.2, rfl⟩
  obtain ⟨n', Y', hn', hY', -⟩ := P231.base_copy (w2 s) (w2 r) (pair s r).loc (w5 s r) (w4 s) (w4 r) oV (s := s₃) hU
  have hdis : Disjoint (wallTrace (comparisonWalls (b.scalar r)) (b.roots r)) (W₃.side s₃) := by
    have h2 : wallTrace (comparisonWalls (b.scalar r)) (b.roots r) = R'.loop.trace := by simp [wallTrace, hR']
    rw [h2, ← hY']
    exact P220.root_disjoint ((w2 r).good.valid false) hP.2.1.2.2.2.1 hP.2.1.2.2.2.2 (P231.occurs_of (w2 r) hR' hRp')
      ⟨n', hn'⟩ (by rw [hY']; exact hUs) hRs'
  obtain ⟨m', Y, h2, h3⟩ := P231.copy_base (pair s r) hD hU hdis
  obtain ⟨k, k1, k2⟩ := P231.exists_slot h2
  exact ⟨k, k1, P231.sameCaller_trans h3 k2⟩

/-! ### Descendants of a caller -/

theorem kind_flags {J : AuxiliaryField} {r n : ℕ} {t : Side} {a : List ℕ} {W : Wall} (h : CallerAt d J r n t a W) :
    (callerFrom d J r n t a).node.active = true ↔ (callerFrom d J r n t a).kind = 0 ∨
      ((callerFrom d J r n t a).node.mean ≠ (callerFrom d J r n t a).root.mean - 2 ∧ (callerFrom d J r n t a).node.mean ≠ (callerFrom d J r n t a).root.mean + 2) := by
  rcases List.eq_nil_or_concat a with h0 | ⟨e, i, h0⟩
  · subst h0; exact iff_of_true rfl (Or.inl rfl)
  · have h1 : a = e ++ [i] := by simpa using h0
    subst h1
    have hk : (callerFrom d J r n t (e ++ [i])).kind ≠ 0 := by
      show (if e ++ [i] = [] then (0 : Fin 3) else if Even (e ++ [i]).length then 2 else 1) ≠ 0
      rw [ite_eq_right (by simp)]
      split_ifs <;> decide
    have hn := (ancestor (d := d) (b := [i]) h.wall h.parity h.root h.present).2
    have hp := h.present
    rw [hn] at hp ⊢
    have hf := (P231.child_flags (c := (callerFrom d J r n t e).root.mean) hp).2.2
    exact ⟨fun hh => Or.inr (hf.1 hh), fun hh => hf.2 (hh.resolve_left hk)⟩

variable {K₂ : Set ℂ} {U : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window}

/-- **The subtrees below small children are the same.** -/
theorem transfer (H : Base d b U A O) {n n' : ℕ} {t t' : Side} {a a' : List ℕ} {W W' : Wall} {i : ℕ} {e : List ℕ}
    (hC : CallerAt d (b.scalar s) (b.roots s) n t (a ++ i :: e) W) (hC' : CallerAt d (b.scalar s') (b.roots s') n' t' a' W')
    (hbig : A.Big (callerFrom d (b.scalar s) (b.roots s) n t a)) (hbig' : A.Big (callerFrom d (b.scalar s') (b.roots s') n' t' a'))
    (h : A.pic O (callerFrom d (b.scalar s) (b.roots s) n t a) = A.pic O (callerFrom d (b.scalar s') (b.roots s') n' t' a')) {V : Window} (hV : points V ⊆ K₂) (hVU : V ≤ U)
    (hb : Bornology.IsBounded (points V)) (hin : closure (points (callerFrom d (b.scalar s) (b.roots s) n t (a ++ [i])).node.domain) ⊆ points V) :
    CallerAt d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e) W' ∧
      SameCaller (callerFrom d (b.scalar s) (b.roots s) n t (a ++ i :: e)) (callerFrom d (b.scalar s') (b.roots s') n' t' (a' ++ i :: e)) := by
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
  refine ⟨⟨hC'.wall, hC'.parity, hC'.root, by rw [n2]; exact hC.present⟩, by rw [n2], by rw [n2], ?_, hsd⟩
  exact P231.kind_append (by simp) (P231.kind_eq hk).2

/-- The address splits where the caller becomes internal. -/
theorem split_at {R : List ℕ → Prop} (a : List ℕ) (h0 : ¬ R []) (h : R a) : ∃ a₁ i e, a = a₁ ++ i :: e ∧ ¬ R a₁ ∧ R (a₁ ++ [i]) := by
  induction a using List.reverseRecOn with
  | nil => exact absurd h h0
  | append_singleton a i ih =>
    by_cases ha : R a
    · obtain ⟨a₁, j, e, h1, h2, h3⟩ := ih ha
      exact ⟨a₁, j, e ++ [i], by rw [h1]; simp, h2, h3⟩
    · exact ⟨a, i, [], rfl, ha, h⟩

abbrev Key : Type := Window × ℝ × Bool × Fin 3
def key (C : UnroutedCaller) : Key := (C.node.domain, C.node.mean, C.interiorSide, C.kind)

theorem key_iff_same {C D : UnroutedCaller} : key C = key D ↔ SameCaller C D := by
  constructor
  · intro h
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    exact ⟨h1, h2, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h4 h3))

end CriticalFK.P227
#print axioms CriticalFK.P227.roots_ae
#print axioms CriticalFK.P227.transfer
