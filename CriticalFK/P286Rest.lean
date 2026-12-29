import CriticalFK.P286One
import MoT.S15B2

/-! P286, 9: a list of the pieces of a chain gives lists for its parts; the inner lengths of the two sides. Deterministic. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4 MoT.S15B2
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {r r' : RawChain (Dec hWin 1)} {d : Side → CutData}

theorem lab_pick {X : Type} {p : ℕ → Prop} {r : RawChain X} {n : ℕ} (h : p n) : lab (pick' p r) n = lab r n := by
  unfold lab; rw [pick'_eq (p := p) h]

/-- The entries of a list in the beads with the property `q`. -/
def rest (q : ℕ → Prop) (e : CutData) : CutData := ⟨e.idx, e.piece, pick' (fun m => q (e.idx m)) e.out⟩

/-- `r'` is the part of `r` in the beads with the property `q`, in the same order. -/
structure Part (q : ℕ → Prop) (r r' : RawChain (Dec hWin 1)) : Prop where
  sub : ∀ i l' x, r' i = some (l', x) → q i ∧ ∃ l, r i = some (l, x)
  all : ∀ i l x, r i = some (l, x) → q i → ∃ l', r' i = some (l', x)
  ord : ∀ i j, (r' i).isSome → (r' j).isSome → (lab r' i < lab r' j ↔ lab r i < lab r j)
  eq : ∀ i j, (r' i).isSome → (r' j).isSome → lab r' i = lab r' j → lab r i = lab r j

theorem Part.some {q : ℕ → Prop} (h : Part q r r') {i : ℕ} (hi : (r' i).isSome) : (r i).isSome ∧ q i := by
  obtain ⟨⟨l, x⟩, e⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨a, l', b⟩ := h.sub i l x e
  exact ⟨by rw [b]; rfl, a⟩

theorem Part.some' {q : ℕ → Prop} (h : Part q r r') {i : ℕ} (hi : (r i).isSome) (hq : q i) : (r' i).isSome := by
  obtain ⟨⟨l, x⟩, e⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨l', b⟩ := h.all i l x e hq
  rw [b]; rfl

theorem Part.labelled {q : ℕ → Prop} (h : Part q r r') (hr : S13C0.Labelled r) : S13C0.Labelled r' := fun i j hi hj e =>
  hr i j (h.some hi).1 (h.some hj).1 (h.eq i j hi hj e)

/-- **The restricted list.** -/
theorem rest_of {q : ℕ → Prop} (h : Part q r r') {A : (Fin 1 → Curve) → Side → Curve} {e : CutData} (he : e.Of γ half A r) :
    (rest q e).Of γ half A r' := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hs : ∀ {m}, ((rest q e).out m).isSome ↔ (e.out m).isSome ∧ q (e.idx m) := fun {m} =>
    pick'_some (r := e.out) (p := fun m => q (e.idx m))
  have hl : ∀ {m}, ((rest q e).out m).isSome → lab (rest q e).out m = lab e.out m := fun {m} hm =>
    lab_pick (r := e.out) (p := fun m => q (e.idx m)) (hs.1 hm).2
  have hin : ∀ {m}, ((rest q e).out m).isSome → (r' (e.idx m)).isSome := fun {m} hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 (hs.1 hm).1
    obtain ⟨l₁, h₁, c, a, -⟩ := h1 m l g hg
    exact h.some' (by rw [a]; rfl) (hs.1 hm).2
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' hi hU => h2 m m' (hs.1 hm).1 (hs.1 hm').1 hi hU, fun i l h' c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · have hm : ((rest q e).out m).isSome := by rw [hg]; rfl
    have hq := (hs.1 hm).2
    have hg' : e.out m = some (l', g) := by rw [← hg]; exact (pick'_eq (r := e.out) (p := fun m => q (e.idx m)) hq).symm
    obtain ⟨l, h', c, a, b, c'⟩ := h1 m l' g hg'
    obtain ⟨l₂, a₂⟩ := h.all _ l (h', c) a hq
    exact ⟨l₂, h', c, a₂, b, c'⟩
  · obtain ⟨hq, l₂, a₂⟩ := h.sub i l (h', c) hi
    obtain ⟨m, hm, hmi, hU⟩ := h3 i l₂ h' c a₂ p hp
    exact ⟨m, hs.2 ⟨hm, by rw [hmi]; exact hq⟩, hmi, hU⟩
  · rw [hl hm, hl hm', h4 m m' (hs.1 hm).1 (hs.1 hm').1]
    exact or_congr (h.ord _ _ (hin hm) (hin hm')).symm Iff.rfl

theorem part_upTo (u : ℝ) (r : RawChain (Dec hWin 1)) : Part (fun i => lab r i ≤ u) r (Sk04.upTo u r) := by
  rw [upTo_eq]
  have e : ∀ {i}, (pick' (fun n => lab r n ≤ u) r i).isSome → lab (pick' (fun n => lab r n ≤ u) r) i = lab r i := fun {i} hi =>
    lab_pick (p := fun n => lab r n ≤ u) (pick'_some.1 hi).2
  refine ⟨fun i l' x hx => ?_, fun i l x hx hq => ⟨l, (pick'_eq (p := fun n => lab r n ≤ u) hq).trans hx⟩, fun i j hi hj => by rw [e hi, e hj], fun i j hi hj h => by rwa [e hi, e hj] at h⟩
  have h := pick'_some.1 (show (pick' (fun n => lab r n ≤ u) r i).isSome by rw [hx]; rfl)
  exact ⟨h.2, l', (pick'_eq (p := fun n => lab r n ≤ u) h.2).symm.trans hx⟩

theorem part_after (u : ℝ) (r : RawChain (Dec hWin 1)) : Part (fun i => ¬ lab r i ≤ u) r (Sk04.after u r) := by
  have e : ∀ {i l x}, r i = some (l, x) → u < l → Sk04.after u r i = some (l - u, x) := fun {i l x} hi hu => by
    simp [Sk04.after, hi, hu]
  have e' : ∀ {i l' x}, Sk04.after u r i = some (l', x) → ∃ l, u < l ∧ r i = some (l, x) ∧ l' = l - u := fun {i l' x} hi => by
    cases h : r i with
    | none => simp [Sk04.after, h] at hi
    | some p =>
      obtain ⟨l, y⟩ := p
      by_cases hu : u < l
      · rw [e h hu] at hi
        cases hi
        exact ⟨l, hu, rfl, rfl⟩
      · simp [Sk04.after, h, hu] at hi
  have el : ∀ {i}, (Sk04.after u r i).isSome → lab (Sk04.after u r) i = lab r i - u := fun {i} hi => by
    obtain ⟨⟨l', x⟩, h⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨l, -, h1, rfl⟩ := e' h
    rw [lab_some' h, lab_some' h1]
  refine ⟨fun i l' x hx => ?_, fun i l x hx hq => ?_, fun i j hi hj => by rw [el hi, el hj]; exact sub_lt_sub_iff_right u,
    fun i j hi hj h => by rw [el hi, el hj] at h; linarith⟩
  · obtain ⟨l, hu, h, -⟩ := e' hx
    exact ⟨by rw [lab_some' h]; exact not_le.2 hu, l, h⟩
  · rw [lab_some' hx] at hq
    exact ⟨_, e hx (not_le.1 hq)⟩

/-! ## The inner lengths -/

/-- The length of a bead in the unit `c`. -/
def fl (c : ℝ≥0∞) (γ : ℝ) (s : Side) (B : Bead γ) : ℝ≥0∞ := c * beadLen γ s B

theorem meas_fl (c : ℝ≥0∞) (γ : ℝ) (s : Side) : Measurable (fl c γ s) := (S15A4.meas_beadLen γ s).const_mul c

/-- The beads of a list. -/
def RR (γ : ℝ) (e : CutData) : RawChain (Bead γ) := e.out.map (Bead.of γ)

theorem RR_some {e : CutData} {m : ℕ} : (RR γ e m).isSome ↔ (e.out m).isSome := by simp [RR, RawChain.map]
theorem lab_RR {e : CutData} (m : ℕ) : lab (RR γ e) m = lab e.out m := S15A4.lab_map _

theorem beads_rest (q : ℕ → Prop) (e : CutData) : plainBeads γ (rest q e).out = Chain.mk (pick' (fun m => q (e.idx m)) (RR γ e)) := by
  refine congrArg Chain.mk (funext fun m => ?_)
  show (pick' (fun m => q (e.idx m)) e.out m).map _ = _
  unfold pick' RR RawChain.map
  split_ifs <;> rfl

/-- What is used of the lists of a chain. -/
structure Sides (γ : ℝ) (r : RawChain (Dec hWin 1)) : Prop where
  ok : ∀ d, Anc.IsCut γ r d → ∀ s, SideOK γ r (d s) s
  seam : ∀ d, Anc.IsCut γ r d → Matched γ (d .left) .right (d .right) .left

theorem Sides.clock (H : Sides γ r) (hd : Anc.IsCut γ r d) {i : ℕ} (hi : (r i).isSome) :
    EqOn (clockOf γ r (d .left) .left i) (clockOf γ r (d .right) .right i) unitInterval :=
  clock_eq (H.ok d hd .left) (H.ok d hd .right) (fun m m' x y hm hm' hx hy hi ht => ((H.seam d hd).2.2 m m' x y hm hm' hx hy).1 ⟨hi, ht⟩) hi

/-- The bead `i` has the same inner length on both sides. -/
theorem Sides.len_eq (H : Sides γ r) (hd : Anc.IsCut γ r d) {i : ℕ} (hi : (r i).isSome) :
    S15B2.len γ (d .left) .left i = S15B2.len γ (d .right) .right i := by
  have h0 := H.clock hd hi (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
  have h1 := H.clock hd hi (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
  rw [clock_zero (H.ok d hd .left), clock_zero (H.ok d hd .right)] at h0
  rw [clock_one (H.ok d hd .left), clock_one (H.ok d hd .right), h0] at h1
  exact (ENNReal.add_right_inj (clock_fin (H.ok d hd .right) hi zero_lt_one).1.ne).1 h1

/-- `MoT.S15B2.inner_dil` for the right side. -/
theorem Sides.inner_dil (H : Sides γ r) (hd : Anc.IsCut γ r d) {m : ℕ} (hm : ((d .right).out m).isSome) {a : ℝ} (ha : 0 < a) :
    bankTotal γ (chg γ hWin (mulChart a) (fieldAt (d .right).out m)) .left = bankTotal γ (fieldAt (d .right).out m) .left := by
  let d' : Side → CutData := fun t => t.select (d .left) (dilList γ a (d .right))
  have hd' : Anc.IsCut γ r d' := fun t => by
    cases t
    exacts [hd .left, dil_of ha (hd .right)]
  have HR := H.ok d hd .right
  have HR' : SideOK γ r (dilList γ a (d .right)) .right := H.ok d' hd' .right
  have hm' : ((dilList γ a (d .right)).out m).isSome := dil_some.2 hm
  have hi := idx_some HR hm
  have h1 := H.clock hd hi
  have h2 : EqOn (clockOf γ r (d .left) .left ((d .right).idx m)) (clockOf γ r (dilList γ a (d .right)) .right ((d .right).idx m)) unitInterval :=
    H.clock hd' hi
  obtain ⟨_, _, _, _, hp⟩ := entry_on HR hm
  obtain ⟨p0, p1, p2, -⟩ := on_runs hp Side.right.opp
  have e1 := piece_mass HR hm
  have e2 := piece_mass HR' hm'
  rw [dil_field hm] at e2
  refine e2.symm.trans (Eq.trans ?_ e1)
  have c1 := clock_add γ r _ _ HR ((d .right).idx m) p1
  have c2 := clock_add γ r _ _ HR' ((d .right).idx m) p1
  have ma : ((d .right).piece m).a Side.right.opp ∈ unitInterval := ⟨p0, p1.le.trans p2⟩
  have mb : ((d .right).piece m).b Side.right.opp ∈ unitInterval := ⟨p0.trans p1.le, p2⟩
  rw [← h1 mb, ← h1 ma] at c1
  rw [← h2 mb, ← h2 ma] at c2
  have hfin : clockOf γ r (d .left) .left ((d .right).idx m) (((d .right).piece m).a Side.right.opp) ≠ ⊤ :=
    (ENNReal.add_lt_top.2 (clock_fin (H.ok d hd .left) hi (p1.trans_le p2))).ne
  exact (ENNReal.add_right_inj hfin).1 (c2.symm.trans c1)

theorem Sides.beadLen (H : Sides γ r) (hd : Anc.IsCut γ r d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) :
    Sk15.beadLen γ s.opp (Bead.of γ (fieldAt (d s).out m)) = bankTotal γ (fieldAt (d s).out m) s.opp := by
  cases s
  · exact inner_beadLen hd H.ok H.seam hm
  · exact beadLen_eq fun _ ha => H.inner_dil hd hm ha

/-- The inner length of the beads with the property `q`, on the side `s`. -/
theorem Sides.tot (H : Sides γ r) (hd : Anc.IsCut γ r d) (c : ℝ≥0∞) (s : Side) (q : ℕ → Prop) :
    rawTot (fl c γ s.opp) (pick' (fun m => q ((d s).idx m)) (RR γ (d s))) =
      c * ∑' j, if (r j).isSome ∧ q j then S15B2.len γ (d s) s j else 0 := by
  rw [sum_beads (H.ok d hd s) q, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [entry_pick]
  by_cases hm : ((d s).out m).isSome
  · have h : entry (fl c γ s.opp) (RR γ (d s)) m = c * bankTotal γ (fieldAt (d s).out m) s.opp := by
      rw [RR, S15A4.entry_map hm]
      show c * Sk15.beadLen γ s.opp _ = _
      rw [H.beadLen hd s hm]
    rw [h]
    by_cases hq : q ((d s).idx m) <;> simp [hm, hq]
  · have h : entry (fl c γ s.opp) (RR γ (d s)) m = 0 := by
      simp [entry, Option.not_isSome_iff_eq_none.1 (fun h => hm (RR_some.1 h))]
    simp [h, hm]

theorem Sides.tot_eq (H : Sides γ r) (hd : Anc.IsCut γ r d) (c : ℝ≥0∞) (q : ℕ → Prop) :
    rawTot (fl c γ .right) (pick' (fun m => q ((d .left).idx m)) (RR γ (d .left))) =
      rawTot (fl c γ .left) (pick' (fun m => q ((d .right).idx m)) (RR γ (d .right))) := by
  refine (H.tot hd c .left q).trans (Eq.trans ?_ (H.tot hd c .right q).symm)
  refine congrArg _ (tsum_congr fun j => ?_)
  by_cases hj : (r j).isSome ∧ q j
  · rw [ite_eq_left hj, ite_eq_left hj, H.len_eq hd hj.1]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- Finite before any bead. -/
theorem Sides.tot_fin (H : Sides γ r) (hd : Anc.IsCut γ r d) {c : ℝ≥0∞} (hc : c ≠ ⊤) (s : Side) {q : ℕ → Prop} {i : ℕ} (hi : (r i).isSome)
    (hq : ∀ j, (r j).isSome → q j → lab r j < lab r i) :
    rawTot (fl c γ s.opp) (pick' (fun m => q ((d s).idx m)) (RR γ (d s))) ≠ ⊤ := by
  rw [H.tot hd c s q]
  refine ENNReal.mul_ne_top hc (ne_top_of_le_ne_top (clock_fin (H.ok d hd s) hi zero_lt_one).1.ne ?_)
  rw [pre_eq (H.ok d hd s)]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : (r j).isSome ∧ q j
  · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hq j hj.1 hj.2⟩]
  · rw [ite_eq_right hj]; exact zero_le

theorem Sides.tot_pos (H : Sides γ r) (hd : Anc.IsCut γ r d) {c : ℝ≥0∞} (hc : 0 < c) (s : Side) {q : ℕ → Prop} {i : ℕ} (hi : (r i).isSome)
    (hq : q i) : 0 < rawTot (fl c γ s.opp) (pick' (fun m => q ((d s).idx m)) (RR γ (d s))) := by
  rw [H.tot hd c s q]
  refine ENNReal.mul_pos hc.ne' (ne_of_gt (lt_of_lt_of_le (len_pos (H.ok d hd s) hi) ?_))
  refine le_trans ?_ (ENNReal.le_tsum i)
  rw [ite_eq_left ⟨hi, hq⟩]

end CriticalFK.P286
