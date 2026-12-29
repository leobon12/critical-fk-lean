import CriticalFK.P766JRun

/-! P766: the lengths of two linked explorations for the path `jumpReadout`; copies of lemmas of `P470Len`, `P470Raw`. -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P766.J
open CriticalFK.P470

/-! ### From `P470Len` -/

section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open S05 S07 S11 S44
open P230 (rawT size posi qT cnt born)
open P112 (Cht Marks)
open P229 (PathRecovery rest)

/-- The path of lengths of a branch. -/
abbrev lenPath (d : MarkedD) (g : Geometry) : CornerPath := branchPath (cutReadout 2 (d, g))

/-- What is known of almost every branch at a typical split, with the field which draws it. -/
structure Good (h : HField) (d : MarkedD) (g : Geometry) : Prop where
  tour : IsTour h g
  lps : Lps h
  clk : Clk d g
  cuts : FineCuts d g
  recov : PathRecovery (lenPath d g)
  reg : CornerRegular (lenPath d g)

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞} {h h' : HField}

/-- A cut and its jump. -/
theorem cut_jump (hM : MatchedJumps (cutReadout 2 (d, g))) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    ∃ a, x.side = toBool a ∧ IsJump (lenPath d g) (qT d g n, a) ∧
      sideJump (lenPath d g) a (qT d g n) = if x.positive then x.perimeter else - x.perimeter := by
  have e1 := (raw_state hx).2.2.2.2.1
  have ho : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _
    rw [hx]; rfl
  have et : (pinchChild 2 d g x).time = qT d g n := by
    show (quantumClock 2 d g x.time).toNNReal = _
    rw [e1]; rfl
  obtain ⟨a, h1, h2, h3, h4⟩ := hM.1 n _ ho
  rw [et] at h2 h3 h4
  refine ⟨a, h1.symm, h2, ?_⟩
  change x.perimeter = _ at h3
  change x.positive = true ↔ _ at h4
  split_ifs with hp
  · rw [h3, abs_of_pos (h4.1 hp)]
  · rw [h3, abs_of_nonpos (not_lt.1 fun k => hp (h4.2 k)), neg_neg]

/-- A jump and its cut. -/
theorem jump_cut (hM : MatchedJumps (cutReadout 2 (d, g))) {u : ℝ≥0} {a : S07.Side} (hj : IsJump (lenPath d g) (u, a)) :
    ∃ n x, rawCut 2 d g n = some x ∧ qT d g n = u ∧ x.side = toBool a := by
  obtain ⟨n, ⟨c, hc, h1, h2⟩, -⟩ := hM.2 _ hj
  dsimp only at h1 h2
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
  refine ⟨n, c₀, hc₀, ?_, h2⟩
  rw [← h1]
  show _ = (quantumClock 2 d g c₀.time).toNNReal
  rw [(raw_state hc₀).2.2.2.2.1]; rfl

theorem base_coe (A : Clk d g) (x : ℝ≥0) : (base d g x : ℝ) = quantumClock 2 d g x := Real.coe_toNNReal _ (clock_nonneg A _)

theorem base_mono (A : Clk d g) : Monotone (base d g) := fun _ _ h => Real.toNNReal_le_toNNReal (clock_mono A h)

/-- The link in quantum time. -/
theorem link_base (P : Par f φ d d' g g' x₀ X X') (G : Good h d g) (G' : Good h' d' g') (h0 : ¬ InTour g x₀) {s : ℝ≥0} (hs : x₀ ≤ s)
    (hs' : (s : ℝ≥0∞) < X) : base d g s = base d g x₀ + base d' g' (φ s) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, base_coe G.clk, base_coe G.clk, base_coe G'.clk]
  exact link_clock P G.tour G.lps G'.tour G'.lps h0 G.cuts G.clk G'.clk hs hs'

/-- The last raw times at corresponding quantum times correspond. -/
theorem link_complete (P : Par f φ d d' g g' x₀ X X') (G : Good h d g) (G' : Good h' d' g') (h0 : ¬ InTour g x₀) {t' : ℝ≥0}
    (ht : ((base d g x₀ + t' : ℝ≥0) : ℝ≥0∞) < duration 2 d g) (hX : (completeAt 2 d g (base d g x₀ + t') : ℝ≥0∞) < X) :
    x₀ ≤ completeAt 2 d g (base d g x₀ + t') ∧ (t' : ℝ≥0∞) < duration 2 d' g' ∧
      φ (completeAt 2 d g (base d g x₀ + t')) = completeAt 2 d' g' t' := by
  set s := completeAt 2 d g (base d g x₀ + t') with hs
  have A := G.clk
  have A' := G'.clk
  have h1 : x₀ ≤ s := le_complete A ht (by rw [NNReal.coe_add, base_coe A]; exact le_add_of_nonneg_right t'.coe_nonneg)
  have e : quantumClock 2 d g s = quantumClock 2 d g x₀ + t' := by rw [clock_complete A ht, NNReal.coe_add, base_coe A]
  have e' : quantumClock 2 d' g' (φ s) = t' := by
    have := link_clock P G.tour G.lps G'.tour G'.lps h0 G.cuts A A' h1 hX
    linarith
  have h2 : (t' : ℝ≥0∞) < duration 2 d' g' := by
    have := clock_lt A' (φ s)
    rwa [e', Real.toNNReal_coe] at this
  refine ⟨h1, h2, le_antisymm (le_complete A' h2 e'.le) ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rcases lt_or_ge (r : ℝ≥0∞) X' with hr' | hr'
  · obtain ⟨u, hu, hu', rfl⟩ := P.onto r hr'
    refine complete_le ?_
    have hsu : s < u := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with k | k
      · exact absurd (P.mono _ _ hu k hX) (not_lt.2 hr.le)
      · exact absurd hr (by rw [k]; exact lt_irrefl _)
    have := lt_clock A ht hsu
    rw [link_clock P G.tour G.lps G'.tour G'.lps h0 G.cuts A A' hu hu', NNReal.coe_add, base_coe A] at this
    linarith
  · have hsX := P.maps s h1 hX
    obtain ⟨r1, a1, a2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsX
    have hr1 : r1 ≤ r := ENNReal.coe_le_coe.1 (a2.le.trans hr')
    refine le_trans (complete_le ?_) hr1
    obtain ⟨u, hu, hu', rfl⟩ := P.onto r1 a2
    have hsu : s < u := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with k | k
      · exact absurd (P.mono _ _ hu k hX) (not_lt.2 (ENNReal.coe_lt_coe.1 a1).le)
      · exact absurd (ENNReal.coe_lt_coe.1 a1) (by rw [k]; exact lt_irrefl _)
    have := lt_clock A ht hsu
    rw [link_clock P G.tour G.lps G'.tour G'.lps h0 G.cuts A A' hu hu', NNReal.coe_add, base_coe A] at this
    linarith

/-- **The lengths of linked explorations.** -/
theorem link_len (P : Par f φ d d' g g' x₀ X X') (G : Good h d g) (G' : Good h' d' g') (h0 : ¬ InTour g x₀) {t' : ℝ≥0}
    (ht : ((base d g x₀ + t' : ℝ≥0) : ℝ≥0∞) < duration 2 d g) (hX : (completeAt 2 d g (base d g x₀ + t') : ℝ≥0∞) < X) (a : S07.Side) :
    sidePath (lenPath d g) a (base d g x₀ + t') - sidePath (lenPath d g) a (base d g x₀) =
      sidePath (lenPath d' g') a t' - sidePath (lenPath d' g') a 0 := by
  obtain ⟨h1, h2, h3⟩ := link_complete P G G' h0 ht hX
  set e := base d g x₀ with he
  set s := completeAt 2 d g (e + t') with hs
  have A := G.clk
  have A' := G'.clk
  have hq : ∀ {d : MarkedD} {g : Geometry} (A : Clk d g) (n : ℕ), qT d g n = base d g (rawT d g n) := fun _ _ => rfl
  have key : ∀ u ∈ rest (lenPath d g) a e (e + t') ∅, u - e ∈ rest (lenPath d' g') a 0 t' ∅ ∧
      sideJump (lenPath d' g') a (u - e) = sideJump (lenPath d g) a u := by
    rintro u ⟨⟨u1, u2⟩, u3, -⟩
    obtain ⟨n, x, hx, hu, hxa⟩ := jump_cut A.matched (u := u) (a := a)
      ⟨zero_le.trans_lt u1, (ENNReal.coe_le_coe.2 u2).trans_lt ht, u3⟩
    have et := (raw_state hx).2.2.2.2.1
    have g1 : x₀ < x.time := by
      by_contra hc
      exact absurd (base_mono A (not_lt.1 hc)) (not_le.2 (by rw [et, ← hq A, hu]; exact u1))
    have g2 : x.time ≤ s := le_complete A ht (by rw [et, ← base_coe A, ← hq A, hu]; exact NNReal.coe_le_coe.2 u2)
    have g3 : (x.time : ℝ≥0∞) < X := (ENNReal.coe_le_coe.2 g2).trans_lt hX
    obtain ⟨m, y, hy, b1, -, b3, b4, b5, -⟩ := link_mate P G.tour G.lps G'.tour G'.lps h0 G.cuts hx g1 g3
    have et' := (raw_state hy).2.2.2.2.1
    have hm : qT d' g' m = u - e := by
      rw [hq A', ← et', b1]
      have := link_base P G G' h0 g1.le g3
      rw [et, ← hq A, hu, ← he] at this
      rw [et, this, add_tsub_cancel_left]
    obtain ⟨a1, c1, c2, c3⟩ := cut_jump A.matched hx
    obtain ⟨a2, e1, e2, e3⟩ := cut_jump A'.matched hy
    obtain rfl : a1 = a := P230.toBool_inj (c1.symm.trans hxa)
    obtain rfl : a2 = a1 := P230.toBool_inj (e1.symm.trans (b4.trans hxa))
    rw [hm] at e2 e3
    rw [hu] at c3
    refine ⟨⟨⟨e2.1, tsub_le_iff_left.2 u2⟩, e2.2.2, Finset.notMem_empty _⟩, ?_⟩
    rw [e3, c3, b3, b5]
  have hb : BijOn (fun u => u - e) (rest (lenPath d g) a e (e + t') ∅) (rest (lenPath d' g') a 0 t' ∅) := by
    refine ⟨fun u hu => (key u hu).1, fun u hu v hv k => ?_, ?_⟩
    · exact (tsub_left_inj hu.1.1.le hv.1.1.le).1 k
    · rintro u' ⟨⟨u1, u2⟩, u3, -⟩
      obtain ⟨m, y, hy, hu, hya⟩ := jump_cut A'.matched (u := u') (a := a) ⟨u1, (ENNReal.coe_le_coe.2 u2).trans_lt h2, u3⟩
      have et' := (raw_state hy).2.2.2.2.1
      have g2 : y.time ≤ φ s := by
        rw [h3]
        exact le_complete A' h2 (by rw [et', ← base_coe A', ← hq A', hu]; exact NNReal.coe_le_coe.2 u2)
      obtain ⟨n, x, hx, c1, c2, c3, c4⟩ := link_mate' P hy ((ENNReal.coe_le_coe.2 g2).trans_lt (P.maps s h1 hX))
      have et := (raw_state hx).2.2.2.2.1
      obtain ⟨m', y', hy', b1, b2, b3, b4, b5, -⟩ := link_mate P G.tour G.lps G'.tour G'.lps h0 G.cuts hx c1 c2
      obtain rfl : m' = m := link_region_inj P hy' hy (b2.symm.trans c4)
      obtain rfl := Option.some.inj (hy.symm.trans hy')
      have hn : qT d g n = e + u' := by
        rw [hq A, ← et, link_base P G G' h0 c1.le c2, c3, et', ← hq A', hu]
      obtain ⟨a1, f1, f2, f3⟩ := cut_jump A.matched hx
      obtain rfl : a1 = a := P230.toBool_inj (f1.symm.trans (b4.symm.trans hya))
      rw [hn] at f2
      exact ⟨e + u', ⟨⟨lt_add_of_pos_right _ u1, by gcongr⟩, f2.2.2, Finset.notMem_empty _⟩, by simp⟩
  have := P229.increments_eq G.recov G'.recov (s := a) (F := ∅) (G := ∅) (le_add_of_nonneg_right zero_le) (zero_le : (0 : ℝ≥0) ≤ t') ht h2 hb
    fun u hu => (key u hu).2
  simpa [localIncrement] using this

end

/-! ### From `P470Raw` -/

section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
open S05 S07 S44
open S04 (DiskAut autMap)
open P112 (Marks)
open P100 (Fine2 Cuts)
open P230 (posi rawT qT born cnt size)

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

theorem Good.raw (G : Good h d g) (F : P158.Fine d.1.1) : RawOK h d g where
  tour := G.tour
  lps := G.lps
  marks := G.clk.marks
  fin := G.clk.fin
  fine := F
  cuts := G.cuts
  key := G.clk.key
  win := windows G.clk
  uniq n m x y hx hy e hs := by
    refine J.jump_unique G.clk.matched (c := pinchChild 2 d g x) (e := pinchChild 2 d g y) ?_ ?_ ?_ hs
    · show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
    · show (rawCut 2 d g m).map _ = _; rw [hy]; rfl
    · show (quantumClock 2 d g x.time).toNNReal = (quantumClock 2 d g y.time).toNNReal; rw [e]

namespace RawOK

end RawOK

section Link

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}

variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (H' : IsTour h' g') (L' : Lps h')

include P h0 R H' L'

end Link

end

end CriticalFK.P766.J
