import CriticalFK.P1982Pieces

/-! P1982: the interfaces of the chart under the new tape are the old ones with the new targets of the loose callers. c₀, c: as in `P1982Same`. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1982
open I01 S03 S08 P656 P873 P865 P1920 P564 P1893
open P1404 (Soft isFresh diskOf rel_mem rel_mem')
open P1302 (callers entered readsTarget setTape childStep targetIndex)
open P1751 (requests npart npMass)
open P1752 (spots spotAt use_spec useI useA useB)
open P965 (IsCut)

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}
variable {w : Tape M} {u : Seeds} {c c₀ : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (S : Retape c P m (tapeAt M t w) u) (hq : c₀.key = c.key)
include S hq

/-- The interfaces: the old ones, with the new targets of the loose callers. -/
theorem iface_new {T : S12.Address → ℕ} (hT : ∀ a, Loose c₀ (tapeAt M t w) a → ∀ d, mosaicCaller (tapeAt M t w) a = some d →
      d.target (tapeAt M t (w.1, u)).2.1 = some (T a)) (q : BoundaryPort) :
    chartInterface (tapeAt M t (w.1, u)) P c₀.key.requests m q = ifaceWith c₀ P m (tapeAt M t w) T q := by
  have hcal : callers c₀ = callers c := by unfold P1302.callers; rw [hq]
  have hrd : ∀ a, readsTarget c₀ a ↔ readsTarget c a := fun a => by unfold P1302.readsTarget; rw [hq]
  have key : ∀ (x : PalmSample) i r, (requests c₀)[i]? = some r → q.1 = i → chartInterface x P c₀.key.requests m q =
      P536.port q (readMosaicPiece x P (mosaicRequests c₀.key.requests) m i r) := by
    rintro x i r h rfl
    unfold chartInterface
    rw [P1302.piece_at h]; rfl
  have hno : ∀ x : PalmSample, (requests c₀)[q.1]? = none → chartInterface x P c₀.key.requests m q = [] := by
    intro x h
    have : (finiteMosaicPieces x P c₀.key.requests m)[q.1]? = none := by
      simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, h]; rfl
    unfold chartInterface
    rw [this]
  cases hr : (requests c₀)[q.1]? with
  | none =>
    have : ifaceWith c₀ P m (tapeAt M t w) T q = chartInterface (tapeAt M t w) P c₀.key.requests m q := by
      unfold ifaceWith; rw [hr]
    rw [this, hno _ hr, hno _ hr]
  | some r =>
    have hr' : (mosaicRequests c.key.requests)[q.1]? = some r := by rw [← hq]; exact hr
    have ha : r.address ∈ callers c := P1971.request_caller hr'
    by_cases hl : r = .terminal r.address .start ∧ q.2.1 = false ∧ Loose c₀ (tapeAt M t w) r.address
    · obtain ⟨h1, h2, h3⟩ := hl
      obtain ⟨d, hd⟩ := caller_some S.whole ha
      generalize r.address = a at h1 h3 ha hd
      subst h1
      have e1 : ifaceWith c₀ P m (tapeAt M t w) T q = ((wholeInputs (tapeAt M t w) a (T a))[q.2.2]?).getD [] := by
        unfold ifaceWith; rw [hr]; exact ite_eq_left ⟨h2, h3⟩
      have hd' : mosaicCaller (tapeAt M t (w.1, u)) a = some d := (caller_eq S ha).trans hd
      have hz := P874.requestState_zero hd'
      have hs : P874.start (tapeAt M t (w.1, u)) d = ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩ := by
        have h4 := hT a h3 d hd
        unfold P874.start
        rw [h4]; rfl
      have hf : ((mosaicCaller (tapeAt M t (w.1, u)) a).map (·.fresh)).getD false = false := by
        have h5 := fresh_at S ha
        have h6 : P1404.isFresh (tapeAt M t w) a ≠ true := fun h => h3.2.1 ((birth_iff S.whole ha).1 h)
        rw [← h5] at h6
        exact Bool.eq_false_iff.2 h6
      rw [e1, key _ _ _ hr rfl]
      unfold P536.port
      have e2 : (readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c₀.key.requests) m q.1 (.terminal a .start)) =
          ⟨.terminal a .start, 0, 0, some (P874.start (tapeAt M t (w.1, u)) d), some (P874.start (tapeAt M t (w.1, u)) d), [], 0, 0⟩ := by
        rw [← hz]; rfl
      rw [e2, hs, h2]
      have e3 : MosaicPiece.inputs (x := tapeAt M t (w.1, u)) ⟨.terminal a .start, 0, 0,
          some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩,
          some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩, [], 0, 0⟩ = wholeInputs (tapeAt M t w) a (T a) := by
        unfold wholeInputs
        rw [hd]
        unfold MosaicPiece.inputs
        exact ite_eq_right fun h => absurd (hf.symm.trans h.2) (by decide)
      rw [e3]; rfl
    · have e1 : ifaceWith c₀ P m (tapeAt M t w) T q = chartInterface (tapeAt M t w) P c₀.key.requests m q := by
        unfold ifaceWith; rw [hr]
        cases r with
        | terminal a s =>
          cases s with
          | start => exact ite_eq_right fun h => hl ⟨rfl, h⟩
          | _ => rfl
        | _ => rfl
      rw [e1, key _ _ _ hr rfl, key _ _ _ hr rfl]
      have R := rel_piece S hr'
      rw [hq]
      unfold P536.port
      by_cases h2 : q.2.1 = true
      · rw [h2]
        exact congrArg (fun l : List (List (ℕ × ℕ)) => (l[q.2.2]?).getD []) R.outputs
      · have h2 : q.2.1 = false := Bool.eq_false_iff.2 h2
        have := soft_piece S hr' fun h3 => by
          by_contra h4
          push Not at h4
          refine hl ⟨h3, h2, hcal ▸ ha, fun h5 => h4.2 ((birth_iff S.whole ha).2 h5), fun h5 => h4.1 ((hrd _).1 h5)⟩
        rw [h2]
        exact congrArg (fun l : List (List (ℕ × ℕ)) => (l[q.2.2]?).getD []) this.inputs

end CriticalFK.P1982
