import CriticalFK.P286Sect

/-! P286, 11: the common length of the sectors of the part up to `u`; the readings of the whole chain at levels below and above it. Deterministic. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4 MoT.S15B2
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

abbrev DD (γ : ℝ) : Type := Chain (Bead γ) × Chain (Bead γ)

variable {γ k : ℝ} {ws : Side → ℝ} {G : Set Curve} {r r' : RawChain (Dec hWin 1)} {d : Side → CutData} {c : ℝ≥0∞}

/-- The common length. -/
def ell (c : ℝ≥0∞) (γ : ℝ) (x : DD γ) : ℝ≥0∞ := S13V.sumOf (fl c γ .right) x.1
/-- The parts below the level `q`. -/
def kk (c : ℝ≥0∞) (γ : ℝ) (q : ℝ) (x : DD γ) : DD γ :=
  (Chain.keep (fl c γ .right) (ENNReal.ofReal q) x.1, Chain.keep (fl c γ .left) (ENNReal.ofReal q) x.2)
/-- The reading at the level `T`. -/
def AA (c : ℝ≥0∞) (γ : ℝ) (a b : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (x : DD γ) : ℝ≥0∞ := rd (fl c γ .right) a T x.1 * rd (fl c γ .left) b T x.2

theorem meas_ell (c : ℝ≥0∞) (γ : ℝ) : Measurable (ell c γ) := (S13V.meas_sumOf (meas_fl c γ _)).comp measurable_fst
theorem meas_kk (c : ℝ≥0∞) (γ q : ℝ) : Measurable (kk c γ q) :=
  ((meas_keep (meas_fl c γ _) _).comp measurable_fst).prodMk ((meas_keep (meas_fl c γ _) _).comp measurable_snd)
theorem meas_AA (c : ℝ≥0∞) (γ : ℝ) {a b : ℝ≥0∞ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) : Measurable (Function.uncurry (AA c γ a b)) :=
  ((meas_rd (meas_fl c γ _) ha).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((meas_rd (meas_fl c γ _) hb).comp (measurable_fst.prodMk measurable_snd.snd))

theorem Part.trans {q q' q'' : ℕ → Prop} {s t : RawChain (Dec hWin 1)} (h : Part q r s) (h' : Part q' s t)
    (hq : ∀ i, (s i).isSome → (q' i ↔ q'' i)) : Part (fun i => q i ∧ q'' i) r t := by
  have hs : ∀ {i}, (t i).isSome → (s i).isSome := fun hi => (h'.some hi).1
  refine ⟨fun i l x e => ?_, fun i l x e hi => ?_, fun i j hi hj => ?_, fun i j hi hj e => ?_⟩
  · obtain ⟨a, l', b⟩ := h'.sub i l x e
    obtain ⟨a', l'', b'⟩ := h.sub i l' x b
    exact ⟨⟨a', (hq i (by rw [b]; rfl)).1 a⟩, l'', b'⟩
  · obtain ⟨l', b⟩ := h.all i l x e hi.1
    exact h'.all i l' x b ((hq i (by rw [b]; rfl)).2 hi.2)
  · rw [h'.ord i j hi hj, h.ord i j (hs hi) (hs hj)]
  · exact h.eq i j (hs hi) (hs hj) (h'.eq i j hi hj e)

theorem lab_after {u : ℝ} {i : ℕ} (hi : (Sk04.after u r i).isSome) : lab (Sk04.after u r) i = lab r i - u := by
  obtain ⟨⟨l', x⟩, h⟩ := Option.isSome_iff_exists.1 hi
  cases h1 : r i with
  | none => simp [Sk04.after, h1] at h
  | some p =>
    obtain ⟨l, y⟩ := p
    by_cases hu : u < l
    · have h2 : Sk04.after u r i = some (l - u, y) := by simp [Sk04.after, h1, hu]
      rw [lab_some' h2, lab_some' h1]
    · simp [Sk04.after, h1, hu] at h

theorem part_step (u t : ℝ) (r : RawChain (Dec hWin 1)) :
    Part (fun i => ¬ lab r i ≤ u ∧ lab r i ≤ u + t) r (Sk04.upTo t (Sk04.after u r)) :=
  (part_after u r).trans (part_upTo t _) fun i hi => by
    rw [lab_after hi]; exact sub_le_iff_le_add'

/-- All that is used of a chain with curves. -/
structure Geo (c : ℝ≥0∞) (γ : ℝ) (G : Set Curve) (r : RawChain (Dec hWin 1)) : Prop where
  dom : Dom G r
  sides : Sides γ r
  pos : ∀ i, (r i).isSome → 0 < lab r i
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b
  fine₁ : FineC (fl c γ .right) (SS γ G r).1
  fine₂ : FineC (fl c γ .left) (SS γ G r).2

section
variable (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) (H : Geo c γ G r)
include hG

omit hG in
/-- An initial part of the beads gives an initial part of the pieces. -/
theorem init_beads {e : CutData} {s : Side} (he : e.Of γ half (walls (sideOf s)) r) (u : ℝ) :
    Initial (fun m => lab r (e.idx m) ≤ u) (RR γ e) := fun i j hi hj h1 h2 => by
  rw [lab_RR, lab_RR, he.2.2.2 i j (RR_some.1 hi) (RR_some.1 hj)]
  exact Or.inl (h1.trans_lt (not_le.1 h2))

include H

theorem Geo.fine (hd : Anc.IsCut γ r d) : Fine (fl c γ .right) (RR γ (d .left)) ∧ Fine (fl c γ .left) (RR γ (d .right)) := by
  have h1 := H.fine₁; have h2 := H.fine₂
  rw [H.dom.eq hG hd] at h1 h2
  exact ⟨fineC_mk.1 h1, fineC_mk.1 h2⟩

theorem Geo.up (hd : Anc.IsCut γ r d) (u : ℝ) : SS γ G (Sk04.upTo u r) =
    (Chain.mk (pick' (fun m => lab r ((d .left).idx m) ≤ u) (RR γ (d .left))), Chain.mk (pick' (fun m => lab r ((d .right).idx m) ≤ u) (RR γ (d .right)))) :=
  H.dom.part_eq hG hd (part_upTo u r)

theorem Geo.aft (hd : Anc.IsCut γ r d) (u : ℝ) : SS γ G (Sk04.after u r) =
    (Chain.mk (pick' (fun m => ¬ lab r ((d .left).idx m) ≤ u) (RR γ (d .left))),
      Chain.mk (pick' (fun m => ¬ lab r ((d .right).idx m) ≤ u) (RR γ (d .right)))) := H.dom.part_eq hG hd (part_after u r)

/-- The two trunk lengths of a part agree. -/
theorem Geo.same {q : ℕ → Prop} (h : Part q r r') : S13V.sumOf (fl c γ .left) (SS γ G r').2 = ell c γ (SS γ G r') := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  rw [H.dom.part_eq hG hd h]
  exact (H.sides.tot_eq hd c q).symm

theorem Geo.fin (hc : c ≠ ⊤) (u : ℝ) : ell c γ (SS γ G (Sk04.upTo u r)) ≠ ⊤ := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  rw [H.up hG hd]
  obtain ⟨i, hi, hl⟩ := H.dense (max u 0) (max u 0 + 1) (le_max_right _ _) (by linarith)
  exact H.sides.tot_fin hd hc .left (q := fun i => lab r i ≤ u) hi fun j _ hj => (hj.trans (le_max_left _ _)).trans_lt hl.1

theorem Geo.zero : ell c γ (SS γ G (Sk04.upTo 0 r)) = 0 := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  rw [H.up hG hd]
  refine (H.sides.tot hd c .left fun i => lab r i ≤ 0).trans ?_
  rw [ENNReal.tsum_eq_zero.2 fun j => ite_eq_right fun h => (H.pos j h.1).not_ge h.2, mul_zero]

theorem Geo.up_pos (hc : 0 < c) {u : ℝ} (hu : 0 < u) : 0 < ell c γ (SS γ G (Sk04.upTo u r)) := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  rw [H.up hG hd]
  obtain ⟨i, hi, hl⟩ := H.dense 0 u le_rfl hu
  exact H.sides.tot_pos hd hc .left (q := fun i => lab r i ≤ u) hi hl.2.le

theorem Geo.add {u t : ℝ} (ht : 0 ≤ t) :
    ell c γ (SS γ G (Sk04.upTo (u + t) r)) = ell c γ (SS γ G (Sk04.upTo u r)) + ell c γ (SS γ G (Sk04.upTo t (Sk04.after u r))) := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  rw [H.up hG hd, H.up hG hd, H.dom.part_eq hG hd (part_step u t r)]
  refine (H.sides.tot hd c .left fun i => lab r i ≤ u + t).trans (Eq.trans ?_ (congrArg₂ (· + ·) (H.sides.tot hd c .left fun i => lab r i ≤ u)
    (H.sides.tot hd c .left fun i => ¬ lab r i ≤ u ∧ lab r i ≤ u + t)).symm)
  rw [← mul_add, ← ENNReal.tsum_add]
  refine congrArg _ (tsum_congr fun j => ?_)
  by_cases h1 : (r j).isSome <;> by_cases h2 : lab r j ≤ u <;> by_cases h3 : lab r j ≤ u + t <;> simp [h1, h2, h3]
  exact absurd (h2.trans (by linarith)) h3

/-- **Below the common length** the whole is read from the part. -/
theorem Geo.keep (hc : c ≠ ⊤) {u s : ℝ} (hs : ENNReal.ofReal s ≤ ell c γ (SS γ G (Sk04.upTo u r))) :
    kk c γ s (SS γ G r) = kk c γ s (SS γ G (Sk04.upTo u r)) := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  have hf := H.fin hG hc u
  obtain ⟨f1, f2⟩ := H.fine hG hd
  have he := H.sides.tot_eq hd c fun i => lab r i ≤ u
  rw [H.up hG hd] at hs hf ⊢
  rw [H.dom.eq hG hd]
  refine Prod.ext (congrArg Chain.mk ?_) (congrArg Chain.mk ?_)
  · exact keep_initial (init_beads (hd .left) u) (fun n hn => (f1.size n hn).1) hf hs
  · exact keep_initial (init_beads (hd .right) u) (fun n hn => (f2.size n hn).1) (he ▸ hf) (he ▸ hs)

/-- **Above the common length** the whole is read from the rest. -/
theorem Geo.read (hc : c ≠ ⊤) (a b : ℝ≥0∞ → ℝ≥0∞) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    AA c γ a b ((ell c γ (SS γ G (Sk04.upTo u r))).toReal + T) (SS γ G r) = AA c γ a b T (SS γ G (Sk04.after u r)) := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  have hf := H.fin hG hc u
  obtain ⟨f1, f2⟩ := H.fine hG hd
  have he := H.sides.tot_eq hd c fun i => lab r i ≤ u
  rw [H.aft hG hd, H.dom.eq hG hd]
  rw [H.up hG hd] at hf ⊢
  unfold AA
  rw [rd_mk f1, rd_mk f2, rd_mk (fine_pick f1 _), rd_mk (fine_pick f2 _), ENNReal.ofReal_add ENNReal.toReal_nonneg hT.le, ENNReal.ofReal_toReal hf]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact strad_initial (init_beads (hd .left) u) hf
  · refine Eq.trans ?_ (strad_initial (init_beads (hd .right) u) (he ▸ hf))
    exact congrArg (fun y => rawStrad _ b (y + ENNReal.ofReal T) _) he

/-- No last piece, if there is no bead with the label `u`. -/
theorem Geo.open (hc' : c ≠ ⊤) {u : ℝ} (hu : ∀ i, (r i).isSome → lab r i ≠ u) :
    Open (fl c γ .right) (ell c γ (SS γ G (Sk04.upTo u r))) (SS γ G (Sk04.upTo u r)).1 ∧
      Open (fl c γ .left) (ell c γ (SS γ G (Sk04.upTo u r))) (SS γ G (Sk04.upTo u r)).2 := by
  obtain ⟨d, hd⟩ := H.dom.cut (γ := γ) hG
  have hf := H.fin hG hc' u
  obtain ⟨f1, f2⟩ := H.fine hG hd
  have he := H.sides.tot_eq hd c fun i => lab r i ≤ u
  rw [H.up hG hd] at hf ⊢
  have key : ∀ s : Side, Fine (fl c γ s.opp) (RR γ (d s)) → ∀ n, (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s)) n).isSome →
      rawEnd (fl c γ s.opp) (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s))) n <
        rawTot (fl c γ s.opp) (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s))) := fun s hF n hn => by
    have hF' := fine_pick hF fun m => lab r ((d s).idx m) ≤ u
    obtain ⟨h1, h2⟩ := pick'_some.1 hn
    have hi : (r ((d s).idx n)).isSome := idx_some (H.sides.ok d hd s) (RR_some.1 h1)
    have h3 : lab r ((d s).idx n) < u := lt_of_le_of_ne h2 (hu _ hi)
    obtain ⟨j, hj, hl⟩ := H.dense _ u (H.pos _ hi).le h3
    have hp := len_pos (H.sides.ok d hd s) hj
    obtain ⟨m, hm⟩ : ∃ m, ((d s).out m).isSome ∧ (d s).idx m = j := by
      by_contra hcon
      push Not at hcon
      exact hp.ne' (ENNReal.tsum_eq_zero.2 fun m => ite_eq_right fun h => hcon m h.1 h.2)
    have hm' : (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s)) m).isSome :=
      pick'_some.2 ⟨RR_some.2 hm.1, by rw [hm.2]; exact hl.2.le⟩
    have hlt : lab (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s))) n < lab (pick' (fun m => lab r ((d s).idx m) ≤ u) (RR γ (d s))) m := by
      rw [lab_pick (pick'_some.1 hn).2, lab_pick (pick'_some.1 hm').2, lab_RR, lab_RR, (hd s).2.2.2 n m (RR_some.1 h1) hm.1, hm.2]
      exact Or.inl hl.1
    exact ((pre_add _ hn hlt).trans_lt (ENNReal.lt_add_right (hF'.pre m hm').ne (hF'.size m hm').1.ne')).trans_le (end_le_tot _)
  refine ⟨⟨_, rfl, fine_pick f1 _, key .left f1⟩, ⟨_, rfl, fine_pick f2 _, fun n hn => (key .right f2 n hn).trans_eq he.symm⟩⟩
end

end CriticalFK.P286
