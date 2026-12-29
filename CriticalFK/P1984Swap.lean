import CriticalFK.P1984Data

/-! P1984: the prescribed steps and disks are an exchange in the sense of `Swap`. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item sl sw sR cR c_spec s_spec termDisk InSweep ringAt ringCentral slice_runs restOf)
open P1751 (NPart npMass npart FreeTerminal terminalAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {n : NPart c}

theorem old_eq {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) : itemOld x a t = P1598.evItem e := by simp [itemOld, he]

theorem good_at {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) : e.step.child = e.child.filling.1 ∧ ∀ s runs, e.step = .face s runs → 0 < runs.length :=
  P1116.mosaicTrace_good x a e (List.mem_of_getElem? he)

section
variable (G : P1921.St c P m x) (F : Fits c P m x n)
include G

theorem word_at {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) {e} (he : (mosaicTrace x a)[t]? = some e) :
    (actualSweep x P c.key.requests m i.val)[t - (sw c x P m i).first]? = some (S08.forgetStep e.step, P1598.evItem e) := by
  have h1 := G.sweep_item h
  rw [P1598.stepAt_eq he] at h1
  rw [P1598.actual_items, List.getElem?_map, h1]
  simp [P1598.codeItem, G.not_entered h, P1598.evItem]

theorem event_mem {t : ℕ} {i : Fin c.key.schema.sweeps} (hi : InSweep c x P m a t i) {e} (h : (mosaicTrace x a)[t]? = some e) :
    e ∈ (sw c x P m i).events := by
  obtain ⟨-, j, b, u, v, h4, h5⟩ := P1118.sweep_piece (P1598.sw_get (x := x) (P := P) (m := m) i)
  have hb : b = a := by
    have h4 : sR c i = .sweep b u v := by rw [← P1598.sw_request (x := x) (P := P) (m := m)]; exact h4
    have := hi.1; rw [h4] at this; exact this
  subst hb
  have h6 : (sw c x P m i).events = ((mosaicTrace x b).drop (sw c x P m i).first).take ((sw c x P m i).last - (sw c x P m i).first) := by
    rw [h5]; rfl
  rw [h6]
  refine List.mem_of_getElem? (i := t - (sw c x P m i).first) ?_
  have := hi.2
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' (by omega), h]

include F

omit F in
/-- A step in a retained sweep. -/
theorem new_kept {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) (hr : c.sweepRetained i.val) :
    itemNew c P m x n a t = itemOld x a t := by
  have hex : ∃ i, InSweep c x P m a t i := ⟨i, h⟩
  unfold itemNew
  rw [dite_eq_left hex, G.sweep_unique hex.choose_spec h, ite_eq_left hr]

/-- A step in a nuisance sweep. -/
theorem new_free {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) (hr : ¬ c.sweepRetained i.val) {e} (he : (mosaicTrace x a)[t]? = some e) :
    (n.1 i)[t - (sw c x P m i).first]? = some (itemNew c P m x n a t) ∧ S08.forgetStep (itemNew c P m x n a t).1 = S08.forgetStep e.step ∧
      S08.markedWeight (itemNew c P m x n a t).1 ≠ 0 ∧ (itemNew c P m x n a t).2.1 = (itemNew c P m x n a t).1.child := by
  have hex : ∃ i, InSweep c x P m a t i := ⟨i, h⟩
  have h1 := word_at G h he
  obtain ⟨g1, g2⟩ := F.sweep i hr
  have h2 : t - (sw c x P m i).first < (n.1 i).length := g1 ▸ (List.getElem?_eq_some_iff.1 h1).1
  have h3 : (n.1 i)[t - (sw c x P m i).first]? = some (itemNew c P m x n a t) := by
    unfold itemNew
    rw [dite_eq_left hex, G.sweep_unique hex.choose_spec h, ite_eq_right hr, List.getElem?_eq_getElem h2, Option.getD_some]
  exact ⟨h3, g2 _ _ _ h3 h1⟩

omit F in
theorem new_jump {t : ℕ} (h : t ∈ entered c x a) : itemNew c P m x n a t = (stepNew c P m x n a t (itemOld x a t).1,
    if h : ∃ b ∈ callers c, Kept c x b ∧ b.dropLast = a ∧ childStep x b = some t then restNew c P m x n h.choose else (itemOld x a t).2) := by
  unfold itemNew
  rw [dite_eq_right fun ⟨i, hi⟩ => G.not_entered hi h]

omit F in
theorem rest_new {q : ℕ} {t} (hq : (rq c)[q]? = some (.terminal a t)) : restNew c P m x n a = diskNew c P m x n q := by
  have hex : ∃ q t, (rq c)[q]? = some (MosaicRequest.terminal a t) := ⟨q, t, hq⟩
  unfold restNew
  rw [dite_eq_left hex]
  congr 1
  by_contra hne
  obtain ⟨t', ht'⟩ := hex.choose_spec
  have := G.adm.separate _ _ _ _ ht' hq hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact this rfl

theorem disk_size {q : ℕ} {t} (hq : (rq c)[q]? = some (.terminal a t)) : (diskNew c P m x n q).1 = (termDisk c x P m q).1 := by
  unfold diskNew
  split_ifs with h
  · obtain ⟨D, D', h1, h2, h3⟩ := F.term ⟨q, h.2⟩ h.1
    rw [(G.rest_terminal hq).2.2] at h2
    cases h2
    rw [h1]; exact h3
  · rfl

theorem rest_size (ha : a ∈ callers c) : (restNew c P m x n a).1 = P1598.perim x a (stopStep c x P m a) := by
  obtain ⟨q, t, hq⟩ := G.term ha
  rw [rest_new G hq, disk_size G F hq, ← (G.rest_terminal hq).2.1, G.rest_perim ha]

end

theorem alike_of {s s' : F14.Step} (h : S08.forgetStep s' = S08.forgetStep s) (h1 : S08.markedWeight s' ≠ 0) (h2 : ∀ t r, s = .face t r → 0 < r.length) :
    Alike s s' := by
  have h3 : ∀ t r, s' = .face t r → 0 < r.length := by
    rintro t r rfl
    by_contra h'
    exact h1 (by simp only [S08.markedWeight]; rw [ite_eq_right h'])
  simp only [S08.forgetStep, Prod.mk.injEq] at h
  obtain ⟨g1, g2⟩ := h
  cases s with
  | bridge σ j => cases s' with
    | bridge σ' j' =>
      simp only [F14.Step.side, F14.Step.increment] at g1 g2
      obtain rfl : j' = j := by omega
      exact .inl ⟨σ, j', rfl, by rw [g1]⟩
    | face σ' r' => have := h3 _ _ rfl; simp only [F14.Step.increment] at g2; omega
  | face σ r => cases s' with
    | bridge σ' j' => have := h2 _ _ rfl; simp only [F14.Step.increment] at g2; omega
    | face σ' r' =>
      simp only [F14.Step.side, F14.Step.increment] at g1 g2
      exact .inr ⟨σ, r, r', rfl, by rw [g1], by omega⟩

/-- Sizes of a ring step which are near each other lie on one side of a cutoff, if the outer size alone is not just below it. -/
theorem counts_near {l s s' δ θ : ℝ} (hδ : 1 ≤ δ) (h : |s - l| ≤ δ) (h' : |s' - l| ≤ δ) (hc : ¬ (θ - 4 * δ < l - 2 ∧ l - 2 ≤ θ)) :
    (θ < max l s' ↔ θ < max l s) := by
  rw [abs_le] at h h'
  by_cases h1 : θ < l
  · exact ⟨fun _ => lt_max_of_lt_left h1, fun _ => lt_max_of_lt_left h1⟩
  · have h2 : l - 2 ≤ θ - 4 * δ := by
      by_contra h3; exact hc ⟨by linarith, by linarith⟩
    constructor <;> intro h3 <;> rcases lt_max_iff.1 h3 with h4 | h4 <;> exfalso <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The steps of the new chart lie on the side of each cutoff where the old ones lie. -/
theorem counts_new (G : P1921.St c P m x) (F : Fits c P m x n) (hP : 1 < P) (hb : P1300.SidesBalanced c P x m) (he : P1751.Even c P n) {θ : ℝ}
    (hθ : ∀ i < c.key.schema.sweeps, Clear ((actualSweep x P c.key.requests m i).map Prod.fst) θ (4 * P ^ (3/4 : ℝ)))
    (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e} (h : (mosaicTrace x a)[t]? = some e) (f : Bool) :
    Counts (itemNew c P m x n a t).1 f θ ↔ Counts e.step f θ := by
  rcases G.covered ha ht with ⟨i, hi⟩ | hj
  · by_cases hr : c.sweepRetained i.val
    · rw [new_kept G hi hr, old_eq h]; rfl
    · obtain ⟨g1, g2, g3, g4⟩ := new_free G F hi hr h
      have hw := word_at G hi h
      rcases alike_of g2 g3 (good_at h).2 with ⟨σ, j, h1, h2⟩ | ⟨σ, r, r', h1, h2, h3⟩
      · rw [h1, h2]
      · have b1 := he i _ (List.mem_of_getElem? g1) _ _ h2
        have b2 : |(r.sum : ℝ) - r.length| ≤ P ^ (3/4 : ℝ) := by
          exact hb _ (P1598.sw_mem i) e (event_mem G hi h) σ r h1
        have b3 := hθ i i.isLt _ (List.mem_map_of_mem (List.mem_of_getElem? hw))
        rw [h1] at b3
        simp only [S08.forgetStep, F14.Step.increment, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at b3
        rw [h1, h2]
        unfold Counts
        dsimp only
        rw [h3] at b1 ⊢
        have := counts_near (Real.one_le_rpow hP.le (by norm_num)) b2 b1 b3
        rw [Nat.cast_max, Nat.cast_max, this]
  · rw [new_jump G hj, old_eq h]
    change Counts (stepNew c P m x n a t e.step) f θ ↔ _
    obtain ⟨g1, g2⟩ := step_ok G F h
    rcases g1 with ⟨σ, j, h1, h2⟩ | ⟨σ, r, r', h1, h2, h3⟩
    · rw [h2, h1]
    · rw [h2, h1] at g2 ⊢
      have g2 : r'.sum = r.sum := g2
      unfold Counts
      dsimp only
      rw [h3, g2]

end CriticalFK.P1984
