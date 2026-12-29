import CriticalFK.P231Callers
import CriticalFK.P231Cut
import CriticalFK.P209Same
import CriticalFK.P209Single

/-! P231, part (1): the callers inside a common internal caller are common. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P231
open S10 S11 P214 P223 P202

theorem sameCaller_symm {C D : UnroutedCaller} (h : SameCaller C D) : SameCaller D C :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem sameCaller_trans {C D E : UnroutedCaller} (h : SameCaller C D) (h' : SameCaller D E) : SameCaller C E :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

variable {d : DepthReader} {b : ComparisonBase} {s : ℕ}

/-- A canonical caller has a slot, the one with the least address. -/
theorem exists_slot {m : ℕ} {t : Side} {a : List ℕ} {V : Wall}
    (h : CallerAt d (b.scalar s) (b.roots s) m t a V) :
    ∃ k, Present d b s k ∧ SameCaller (callerFrom d (b.scalar s) (b.roots s) m t a) (slotCaller d b s k) := by
  let C := callerFrom d (b.scalar s) (b.roots s) m t a
  have h0 : ∃ k, SlotCandidate d b s k ∧ SameCaller C (slotCaller d b s k) := by
    refine ⟨Encodable.encode ((m, decide (t = .left), a) : CallerIndex), ?_⟩
    have e : slotCaller d b s (Encodable.encode ((m, decide (t = .left), a) : CallerIndex)) = C := by
      unfold slotCaller callerIndex
      rw [Encodable.encodek]
      show callerFrom d (b.scalar s) (b.roots s) m (if decide (t = .left) = true then Side.left else Side.right) a = _
      cases t <;> rfl
    unfold SlotCandidate
    rw [e]
    exact ⟨⟨m, t, a, V, h.wall, h.parity, h.root, rfl, h.present⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨Nat.find h0, ⟨(Nat.find_spec h0).1, fun i hi hc hs => ?_⟩, (Nat.find_spec h0).2⟩
  exact Nat.find_min h0 hi ⟨hc, sameCaller_trans (Nat.find_spec h0).2 (sameCaller_symm hs)⟩

theorem slot_at {n : ℕ} (h : Present d b s n) : ∃ m t a V, CallerAt d (b.scalar s) (b.roots s) m t a V ∧
    slotCaller d b s n = callerFrom d (b.scalar s) (b.roots s) m t a := by
  obtain ⟨m, t, a, V, h1, h2, h3, h4, h5⟩ := h.1
  exact ⟨m, t, a, V, ⟨h1, h2, h3, h4 ▸ h5⟩, h4⟩

theorem ae_same_walls (hh : U6_1h) (hl : P6_1_local) (U : Window) :
    ∃ G : Set AuxiliaryField, (∀ᵐ J ∂auxiliaryLaw, J ∈ G) ∧ ∀ J ∈ G, ∀ J' ∈ G,
      localField U J = localField U J' → ∀ p, P209.SameIn (onSphere U) (walls p J) (walls p J') := by
  obtain ⟨G, h1, -, h3⟩ := P209.exists_same_set P200.D6_1a_of hh hl (fun _ : ℕ => U)
  exact ⟨G, h1, fun J hJ J' hJ' e p => h3 0 J hJ J' hJ' e p⟩

/-- **Part (1).** From P6.1 the clauses U6.1b, U6.1h and P6.1-local, and U6.1a. -/
theorem CommonCallers_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hl : P6_1_local) : CommonCallers := by
  intro d hd K U p q P hP
  obtain ⟨G, g1, g2⟩ := ae_same_walls hh hl U
  filter_upwards [hP.2.2.2.1, ae_scalar hP (ae_fair h1 hb hh), ae_scalar hP g1,
    ae_scalar hP (P208.selected_liftAtWall_of hb hh false), ae_common hP, ae_sameField hb hh hP]
    with b w1 w2 w3 w4 w5 w6
  have pair : ∀ s r, CopyPair U (b.scalar s) (b.scalar r) := fun s r =>
    ⟨w2 s, w2 r, g2 _ (w3 s) _ (w3 r) (w5 s r) false, g2 _ (w3 r) _ (w3 s) (w5 r s) false, w5 s r, w4 s, w4 r⟩
  constructor
  · intro s n hs
    obtain ⟨m, t, a, V, hC, e⟩ := slot_at hs
    have hp := hC.present
    rw [e]
    rw [caller_node hC.wall] at hp ⊢
    exact present_int (w2 s) (occurs_of (w2 s) hC.wall hC.parity) t a hp
  · intro s n r m hs hr hi he i hsi hsub hdes
    have hf := w6 s n r m hs hr hi he
    obtain ⟨n₁, s₁, a₁, W₁, hC, e₁⟩ := slot_at hs
    obtain ⟨n₂, s₂, a₂, W₂, hC', e₂⟩ := slot_at hr
    obtain ⟨n₃, s₃, a₃, W₃, hD, e₃⟩ := slot_at hsi
    obtain ⟨R, hR, hRp, hRs⟩ := w1.1 s
    obtain ⟨R', hR', hRp', hRs'⟩ := w1.1 r
    rw [e₁, e₂] at he hf
    rw [e₁] at hi
    rw [e₃] at hdes ⊢
    rw [e₁] at hdes
    rcases hdes with hdes | hdes
    · obtain ⟨m', t', b', Y, h2, h3⟩ := copy_descends (pair s r) hR hRp hR' hRp' hC hC' hD hi he hf hdes
      obtain ⟨k, k1, k2⟩ := exists_slot h2
      exact ⟨k, k1, sameCaller_trans h3 k2⟩
    · -- the base wall has its disk in U
      have oV := occurs_of (w2 s) hD.wall hD.parity
      have hVv := valid_of ((w2 s).good.valid false) oV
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
      obtain ⟨n', Y', hn', hY', -⟩ := base_copy (w2 s) (w2 r) (pair s r).loc (w5 s r) (w4 s) (w4 r) oV (s := s₃) hU
      have hdis : Disjoint (wallTrace (comparisonWalls (b.scalar r)) (b.roots r)) (W₃.side s₃) := by
        have h2 : wallTrace (comparisonWalls (b.scalar r)) (b.roots r) = R'.loop.trace := by simp [wallTrace, hR']
        rw [h2, ← hY']
        exact P220.root_disjoint ((w2 r).good.valid false) hP.2.1.2.2.2.1 hP.2.1.2.2.2.2 (occurs_of (w2 r) hR' hRp')
          ⟨n', hn'⟩ (by rw [hY']; exact hUs) hRs'
      obtain ⟨m', Y, h2, h3⟩ := copy_base (pair s r) hD hU hdis
      obtain ⟨k, k1, k2⟩ := exists_slot h2
      exact ⟨k, k1, sameCaller_trans h3 k2⟩

end CriticalFK.P231
