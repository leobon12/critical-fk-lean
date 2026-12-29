import CriticalFK.P1175Plan

/-! P1351: the chosen identification of an exposed face panel is natural, so the selected
flags of two matched events correspond. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1351
open I01 S03 S48 ST1 P656 P1175

/-- Two pointed joins over one filling, with equal parts, have the same ring darts. -/
theorem ring_unique {T C C' E E' : S08.Filling} (hC : C = C') (hE : E = E') (w : List Bool)
    {e : FaceDart C.2 E.2 w.length ≃ DiskDart T.2} {e' : FaceDart C'.2 E'.2 w.length ≃ DiskDart T.2}
    (h : IsJoin T (faceFlip C.2 E.2) (faceNext C.2 E.2 w) (faceCrossed C.2 E.2) (.inl (.inr false)) e)
    (h' : IsJoin T (faceFlip C'.2 E'.2) (faceNext C'.2 E'.2 w) (faceCrossed C'.2 E'.2)
      (.inl (.inr false)) e') (i : Fin w.length × Bool) :
    e (.inr i) = e' (.inr i) := by
  subst hC hE
  rw [P489.join_unique h h']

/-- The cyclic index of the base at a letter, as in `facePanel`. -/
def baseAt (s : F14.Side) (runs : List ℕ) (i : ℕ) : ℕ :=
  if s = .left then ((runWord s runs).take (i+1)).count true - 1
    else runs.length - 1 - (((runWord s runs).take (i+1)).count true - 1)

/-- The panel of a face event, read through one identification. -/
theorem panel_face {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {a : PeelEvent (representative x.1.1)} {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) (ha : IsPeelEvent x z a) :
    ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e ∧
      (facePanel x z a).outer = runs.length ∧
      ∀ lo hi t, t ∈ (facePanel x z a).sliceFlags lo hi ↔
        ∃ i : Fin (runWord s runs).length, lo ≤ baseAt s runs i ∧ baseAt s runs i < hi ∧
          ∃ u, z.disk.dart (e (.inr (i, (runWord s runs)[i]))) = .inl u ∧
            triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u := by
  have hx : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := by
    obtain ⟨-, -, -, -, h⟩ := ha
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at h; exact h.elim
    | face s' d r c =>
      rw [hs, hi] at h
      obtain ⟨-, -, ⟨-, -, -, e, h1, h2, h3, -⟩, -⟩ := h
      exact ⟨e, h1, h2, h3⟩
  have hpanel : facePanel x z a = ⟨(runWord s runs).length, runs.length,
      (fun i => baseAt s runs i),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
      (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel
    rw [hs]
    exact dite_eq_left hx
  have flag : ∀ (d : TutteSide (representative x.1.1)) u,
      crossedFlag d = some u ↔ d = .inl u := by
    intro d u
    cases d <;> simp [crossedFlag]
  refine ⟨hx.choose, hx.choose_spec, by rw [hpanel], ?_⟩
  intro lo hi t
  rw [hpanel]
  simp only [RingPanel.sliceFlags, Set.mem_ofPred_eq, flag]

theorem Gap2_of : CriticalFK.P1175.Gap2 := by
  intro k k' x x' R φ hn hx z z' a a' hz ha ha' hs hc hr
  cases hstep : a.step with
  | bridge s j =>
    have hstep' := hs.symm.trans hstep
    unfold facePanel
    rw [hstep, hstep']
    refine ⟨rfl, ?_⟩
    rintro lo hi t ⟨i, -⟩
    exact Fin.elim0 i
  | face s runs =>
    obtain ⟨e, he, ho, hm⟩ := panel_face hstep ha
    obtain ⟨e', he', ho', hm'⟩ := panel_face (hs.symm.trans hstep) ha'
    refine ⟨ho.trans ho'.symm, ?_⟩
    intro lo hi t ht
    obtain ⟨i, h1, h2, u, hu, htu⟩ := (hm lo hi t).1 ht
    -- both states over one rooted filling
    obtain ⟨T, r, hT⟩ := valid_rooted ha.1
    obtain ⟨hf, hd⟩ := hz.1
    obtain ⟨r', hT', hrr⟩ := P659.rooted_transfer hf (P659.DiskRel.boundary hn ⟨hf, hd⟩) hT
    have hT' : Rooted z' T r' := by
      change Rooted ⟨z'.disk, z'.frame⟩ T r'
      rw [hz.2]; exact hT'
    have hring := ring_unique hc.choose hr.choose _ (hT.join ha.1.1 he.1) (hT'.join ha'.1.1 he'.1)
      (i, (runWord s runs)[i])
    simp only [Equiv.trans_apply] at hring
    have hrel := hd (e (.inr (i, (runWord s runs)[i])))
    have hdart : P659.castDart hf (e (.inr (i, (runWord s runs)[i]))) =
        e' (.inr (i, (runWord s runs)[i])) := by
      rw [← r'.apply_symm_apply (e' _), ← hring, hrr, r.apply_symm_apply]
    rw [hu, hdart] at hrel
    obtain ⟨u', hu'⟩ := hx _ _ hrel
    refine ⟨u, u', htu, hu' ▸ hrel, (hm' lo hi u').2 ⟨i, h1, h2, u', hu', rfl⟩⟩

end CriticalFK.P1351
#print axioms CriticalFK.P1351.Gap2_of
