import CriticalFK.P2042Carry
import CriticalFK.P2056

/-! P2042, part 7: **the branches of the moved exploration w are soft**, because those of r are firm (`soft_moved`). The mate in r of a caller of w is found through the second exploration r', which has the
signed field and the central wall of w (`mate`; the proof is that of `P2056.mate`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S10 S11
open K13 (Met caller quantum source target branchOf Data)
open P1853 (baseOf)
open P1864 (signs)
open P1897 (bk mvC af)
open P1991 (Known Sweeps move move_coe move_apply MovedBase Able)
open P1998 (Partner)
open P1993 (Moved)
open P1552 (Full Visits Visited)
open P1553 (aim)
open P701 (affineSphere)
open P231 (GoodNode ChartsVia mv)
open S04 (autMap)

variable {z a : ℂ} {t : ℝ} {r r' w : Full}

/-- The bases of r and r'. -/
theorem base_of (M : Moved t z a r w) (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) : MovedBase z a r.2 r'.2 := by
  have e1 : r'.2.1.1.1 = w.2.1.1.1 := o.1.symm
  have e2 : r'.2.1.1.2.2.1 = w.2.1.1.2.2.1 := o.2.symm
  refine ⟨e1.trans M.signed, ?_⟩
  rw [e1, e2]
  have h := M.root
  by_cases hi : z = 0 ∧ a = 1
  · rw [ite_eq_left hi] at h
    obtain ⟨rfl, rfl⟩ := hi
    have hs := M.signed
    rw [P701.zoom_id] at hs
    rw [h, hs, P701.affine_id, preimage_id]
  · rwa [ite_eq_right hi] at h

/-- **The mate in r of a caller of w.** -/
theorem mate (ha : a ≠ 0) (h : Known (r.1.1,r.2)) (h' : P2056.Second z a (r'.1.1,r'.2)) (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) (M : Moved t z a r w) {n : ℕ} (hn : Met w.2.1 n) :
    ∃ k, Met r.2.1 k ∧ Partner z a r.2 w.2 k n ∧ (caller r'.2.1 n).kind = (caller r.2.1 k).kind ∧ (caller r'.2.1 n).node.domain = bk z a (caller r.2.1 k).node.domain := by
  have E := base_of M o
  have hn' : Met r'.2.1 n := (P1853.met_over o n).1 hn
  have ec : caller r'.2.1 n = caller w.2.1 n := (P1853.caller_over o n).symm
  have fw := P1864.fits_of (M.sharp.charts n hn)
  by_cases hi : z = 0 ∧ a = 1
  · obtain ⟨rfl, rfl⟩ := hi
    have hs := M.signed
    rw [P701.zoom_id] at hs
    have hr := M.root
    rw [ite_eq_left ⟨rfl, rfl⟩] at hr
    have ov : P1853.Over (w.1.1,w.2) (r.1.1,r.2) := ⟨hs, hr⟩
    have e2 : caller r'.2.1 n = caller r.2.1 n := ec.trans (P1853.caller_over ov n)
    refine ⟨n, (P1853.met_over ov n).1 hn, ?_, by rw [e2], ?_⟩
    · unfold P1998.Partner; rw [ite_eq_left ⟨rfl, rfl⟩]
    · rw [P2056.bk_one, e2]
  · obtain ⟨k, h1, h2, h3⟩ := P2056.caller_back ha h h' E hn'
    refine ⟨k, h1, ?_, h2.symm, h3⟩
    have f := P1864.fits_of (h.shown.charts k h1)
    have ew := h3
    rw [show (caller (r'.1.1,r'.2).2.1 n) = caller w.2.1 n from ec] at ew
    have e2 : callerRegion (K13.alone w.2.1) 0 n = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 k := P2056.region_moved ha f (ew ▸ fw)
    have n1 := P2056.names_of (D := r.2) h.facts.fair (P1991.centred_of h) h.shown.charts h1
    have hs : w.2.1.1.1 = r'.2.1.1.1 := o.1
    have hR : P1896.Rooted w.2.1.1.1 w.2.1.1.2.2.1 := by
      have := P1991.centred_of h'.known
      have e : w.2.1.1.2.2.1 = r'.2.1.1.2.2.1 := o.2
      rw [hs, e]; exact this
    have n3 := P2056.names_of (D := w.2) (hs ▸ h'.known.facts.fair) hR M.sharp.charts hn
    have k2 : (caller w.2.1 n).kind = (caller r.2.1 k).kind := ec ▸ h2.symm
    rw [k2, e2] at n3
    unfold P1998.Partner; rw [ite_eq_right hi]; exact ⟨_, n1, n3⟩

/-- **The branches of w.** -/
theorem soft_moved (ha : a ≠ 0) (h : Able (r.1.1,r.2)) (S : Sweeps z a (r.1.1,r.2))
    (hw : S10.SameSystem (P1018.mapSystem (move z a ha).symm (S10.walls false (signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (signs (r.1.1,r.2)))))
    (hF : ∀ n j, Met r.2.1 n → Firm (branchOf r.2.1 n j)) (h' : P2056.Second z a (r'.1.1,r'.2)) (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) (M : Moved t z a r w)
    {n : ℕ} (hn : Met w.2.1 n) (j : ℕ) : Caller w.2 n j ∧ Soft (branchOf w.2.1 n j) := by
  have v := M.sharp.charts n hn
  have G' := M.sharp.nodes n j hn (M.sharp.ends n hn j)
  refine ⟨⟨v, _, _, rfl, G'⟩, ?_⟩
  obtain ⟨k, hk, hp, hkd, hD⟩ := mate ha h.known h' o M hn
  have ec : caller r'.2.1 n = caller w.2.1 n := (P1853.caller_over o n).symm
  have hn' : Met r'.2.1 n := (P1853.met_over o n).1 hn
  have E := base_of M o
  obtain ⟨g, R⟩ := P1991.node_moved ha h.known h'.known S (P1991.matched_base ha E hw) E.field hk hn' hkd hD
  replace R : P1897.Rel z a 0 g (caller r.2.1 k).node (caller w.2.1 n).node := by rw [← ec]; exact R
  -- the charts
  have f := h.known.facts.fits k hk
  have f' := P1864.fits_of v
  have fm := P1897.mvC_fits z ha (quantum r.2.1 k).disk f
  rw [R.dom] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' fm
  -- the scalar field
  have hJ : unitScalar K13.depth (baseOf w.2) 0 n = mv A (unitScalar K13.depth (baseOf r.2) 0 k) := by
    have p := (h.known.facts.read k hk).1
    have p' := M.sharp.reads n hn
    rw [R.fld, ← P231.Q_nil] at p
    have e0 : P1897.mvP z a 0 g = MoT.S03F1.comp ⊤ (af z a) g := by unfold P1897.mvP; rw [zero_mul, P1897.shift_nil]
    rw [R.fld', e0, ← P231.Q_nil] at p'
    have p1 := P1897.mvC_pulls z ha (quantum r.2.1 k).disk f 0 0 ((P1897.pulls_res f 0).1 p)
    have p1' := (P1897.pulls_res (P1864.fits_of v) 0).1 p'
    rw [P231.Q_nil, zero_mul, zero_add, P1897.shift_nil, P1897.shift_nil, ← P231.Q_nil] at p1
    have e := P231.reading_eq fm f' hA 0 le_top le_top (c := 0) p1 p1' (by rw [P1897.shift_nil])
    rw [e, P1897.shift_nil]
    unfold MoT.chg; rw [P231.corr_zero]
  -- the real field
  have hu : S05.unitField 2 (quantum w.2.1 n).disk = shift (MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum r.2.1 k).disk)) (-Real.log t) := by
    have p : (quantum r.2.1 k).Pulls 2 r.2.1.1.2.1 (S05.unitField 2 (quantum r.2.1 k).disk) := (h.known.shown.charts k hk).2.2
    have p' : (quantum w.2.1 n).Pulls 2 w.2.1.1.2.1 (S05.unitField 2 (quantum w.2.1 n).disk) := v.2.2
    rw [← P231.Q_two] at p p'
    have p1 := P1897.mvC_pulls z ha (quantum r.2.1 k).disk f 2 (-Real.log t) p
    have e0 : w.2.1.1.2.1 = shift (MoT.S03F1.comp ⊤ (af z a) r.2.1.1.2.1) (MoT.Q 2 * Real.log ‖a‖ + -Real.log t) := by
      rw [M.real, P231.Q_two]
      show shift (shift _ (2 * Real.log ‖a‖ + 0)) _ = _
      rw [P130.shift_shift, add_zero]; rfl
    rw [e0] at p'
    have e := P231.reading_eq fm f' hA 2 le_top le_top (c := 0) p1 p' (by rw [P1897.shift_nil])
    rw [P1897.shift_nil, MoT.S08J.chg_shift (P88.conf_aut A), P231.Q_two] at e
    exact e
  -- the marks
  have mk : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → affineSphere z a ((quantum w.2.1 n).embed y) = (quantum r.2.1 k).embed x → autMap A y = x := fun {x y} hx hy e =>
    P231.mark_eq hA fm.2 hx hy (by
      refine (move z a ha).injective ?_
      rw [move_apply ha ((quantum w.2.1 n).embed y), e]
      exact (move z a ha).apply_symm_apply _)
  obtain ⟨e1, e2⟩ := M.ends k n hk hp
  have G := h.node hk j
  have cm : (caller w.2.1 n).node.mean = (caller r.2.1 k).node.mean := by have := R.mean; rwa [add_zero] at this
  have key := carry (c := (caller r.2.1 k).node.mean * heightGap) (a := -Real.log t) (A := A) (d' := (((quantum w.2.1 n).disk,source w.2.1 n),target w.2.1 n j)) G (cm ▸ G') (hF k j hk) hu hJ
    (mk (le_of_eq G.marks.1) (le_of_eq G'.marks.1) e1) (mk (le_of_eq G.marks.2.1) (le_of_eq G'.marks.2.1) (e2 j))
  rw [← cm] at key
  exact key

end CriticalFK.P2042
#print axioms CriticalFK.P2042.soft_moved
