import CriticalFK.P225Loop
import CriticalFK.P225Sample
import IGBlueprint.Lib.N72_8FinTrsHgt

/-!
# P225: the two sides of a cut path in the chart of its future

`word_up`, `word_free`: the word of the restart at the sides of the past and at the free points (`N72_8Fin.Cut` without the
hypothesis that the tip is in the open half-plane). `bank_mono`: along each side of the past the time decreases away from the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (Drv mem_locs atSide_pushed)
open IGBlueprint.Lib.N27_4Fin (Plate zipMap zipArg zip_plate pt_zip trace_eta zip_tame)
open IGBlueprint.Lib.N59_1Fin (real_mem)
open IGBlueprint.Lib.N72_8Fin
open IGBlueprint.Lib.N62_4 (openingWord)
open QuantumZipper (Hbar)

/-- A regular stage and an inner time. -/
structure CutAt (w : Word) (X : Stage) (s : ℝ≥0) : Prop where
  reg : Reg w X
  ord : w.ordered
  pos : 0 < s
  lt : (s : ℝ≥0∞) < X.life

namespace CutAt

variable {k : ℝ} {w : Word} {X : Stage} {s : ℝ≥0} (C : CutAt w X s)
include C

theorem geo : Geo (X.zipChart s) (X.segment s) := C.reg.geo C.pos C.lt.le
theorem pt_zip' {z : ℂ} (hz : z ∈ Hbar) : pt (zipMap X s z) = X.zipChart s (pt z) := pt_zip C.geo hz

/-- **The word at the sides of the past.** -/
theorem word_up {x : ℝ} (hx : x ≠ 0) (hG : zipMap X s x ∈ H) :
    x ∉ (X.reword w s).marks ∧ (X.reword w s).heights k x = if x < 0 then -lam k else lam k := by
  obtain ⟨W, -, hd, -, -, h3, h4, h5⟩ := C.reg.alive C.pos C.lt.le
  obtain ⟨e, he⟩ := N42_1Fin.exists_side hx
  have hm : x ∉ (X.reword w s).marks := fun hm => by
    obtain ⟨m, h6, h7⟩ := mark_side (h5 C.ord) he hm
    have h8 := Rid.mark_real C.reg C.pos C.lt (s := e) (y := x) ⟨m.2, by rw [← h7]; exact h6⟩
    exact (show 0 < (zipMap X s x).im from hG).ne' h8
  refine ⟨hm, ?_⟩
  have hm' : ∀ m ∈ (X.reword w s).atSide e, m.1 ≠ x := fun m h6 h7 => hm <| by
    rw [N7_1H.mem_marks]
    cases e
    · exact Or.inr (Or.inl ⟨m, h6, h7⟩)
    · exact Or.inr (Or.inr ⟨m, h6, h7⟩)
  have h6 : (X.reword w s).heights k x = e.sign * lam k := by
    rw [N7_3Fin.heights_side e _ he hm']
    have h7 : (((X.reword w s).atSide e).map fun m => if e.sign * m.1 ≤ e.sign * x then m.2 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨m, hm1, rfl⟩ := List.mem_map.1 hy
      refine ite_eq_right fun hle => ?_
      have hlt : e.sign * m.1 < e.sign * x := lt_of_le_of_ne hle fun h => hm' m hm1 (mul_left_cancel₀ (N7_3Fin.sign_ne e) h)
      rw [h4, atSide_pushed] at hm1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm1
      obtain ⟨z, -, h8, h9⟩ := hd.surj (ordered_side C.ord hp) hlt
      have h10 := h3 z h8
      rw [h9, show realPt x = pt (x : ℂ) from rfl, ← C.pt_zip' (real_mem x)] at h10
      have h11 : zipMap X s x = (z : ℂ) := OnePoint.coe_injective h10
      have h12 : 0 < (zipMap X s x).im := hG
      rw [h11, Complex.ofReal_im] at h12
      exact absurd h12 (lt_irrefl _)
    rw [h7, add_zero, mul_one]
  rw [h6]
  have he' : 0 < e.sign * x := he
  cases e <;> simp only [Side.sign] at he' ⊢
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith)]; ring

/-- **The word at the free points of the line.** -/
theorem word_free {x z : ℝ} (hx : x ≠ 0) (hG : zipMap X s x = z) (hn : (z : ℂ) ∉ X.η '' Icc 0 s) (hz : z ∉ w.marks) :
    (∃ e : Side, x ∈ e.ray ∧ z ∈ e.ray) ∧ x ∉ (X.reword w s).marks ∧ (X.reword w s).heights k x = w.heights k z := by
  obtain ⟨W, -, hd, h1, -, -, h4, h5⟩ := C.reg.alive C.pos C.lt.le
  obtain ⟨e, he⟩ := N42_1Fin.exists_side hx
  have hG' : X.zipChart s (realPt x) = realPt z := by
    show X.zipChart s (pt x) = pt z
    rw [← C.pt_zip' (real_mem x), hG]
  have hn' : realPt z ∉ (X.segment s).trace := fun h => hn ((trace_eta C.reg C.pos).1 h)
  obtain ⟨hze, ha, hi⟩ : z ∈ e.ray ∧ N6_4Fin.Al W s z ∧ N6_4Fin.img W s z = x := by
    rcases h1 e x he with h6 | ⟨y, hy, h6, h7, h8⟩
    · exact absurd (hG' ▸ h6) hn'
    · obtain rfl : y = z := N7_3Fin.realPt_inj (h6.symm.trans hG')
      exact ⟨hy, h7, h8⟩
  have hz' : ∀ m ∈ w.atSide e, m.1 ≠ z := fun m h6 h7 => hz <| by
    rw [N7_1H.mem_marks]
    cases e
    · exact Or.inr (Or.inl ⟨m, h6, h7⟩)
    · exact Or.inr (Or.inr ⟨m, h6, h7⟩)
  have hloc : ∀ m ∈ w.atSide e, N7_3Fin.loc e W s m.1 ≠ x := fun m hm h6 => hz' m hm (eq_of_loc hd hze ha (h6.trans hi.symm))
  have hm : x ∉ (X.reword w s).marks := fun hm => by
    obtain ⟨m, h6, h7⟩ := mark_side (h5 C.ord) he hm
    rw [h4, atSide_pushed] at h6
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h6
    exact hloc p hp h7
  refine ⟨⟨e, he, hze⟩, hm, ?_⟩
  have h6 : ∀ m ∈ (N7_3Fin.pushed w W s).atSide e, m.1 ≠ x := fun m h7 h8 => by
    rw [atSide_pushed] at h7
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h7
    exact hloc p hp h8
  rw [h4, N7_3Fin.heights_side e _ he h6, N7_3Fin.heights_side e _ hze hz', atSide_pushed, List.map_map]
  congr 3
  refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
  show e.sign * N7_3Fin.loc e W s m.1 ≤ e.sign * x ↔ _
  rw [← hi, hd.order hze ha (hz' m hm)]
  exact ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 fun h => hz' m hm (mul_left_cancel₀ (N7_3Fin.sign_ne e) h)⟩


theorem mem_past {q : Sph} : q ∈ (X.segment s).trace ↔ ∃ t ≤ s, q = pt (X.η t) := by
  constructor
  · intro h
    rcases q with _ | z
    · exact absurd h C.geo.fin
    · obtain ⟨t, ht, e⟩ := (trace_eta C.reg C.pos).1 h
      exact ⟨t, ht.2, congrArg pt e.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact (trace_eta C.reg C.pos).2 ⟨t, ⟨bot_le, ht⟩, rfl⟩

theorem eta_inj {a b : ℝ≥0} (ha : a ≤ s) (hb : b ≤ s) (h : X.η a = X.η b) : a = b :=
  C.reg.inj (show (a : ℝ≥0∞) ≤ X.life from (ENNReal.coe_le_coe.2 ha).trans C.lt.le)
    (show (b : ℝ≥0∞) ≤ X.life from (ENNReal.coe_le_coe.2 hb).trans C.lt.le) h

theorem zip_tip : X.zipChart s (pt 0) = pt (X.η s) := by
  rw [← C.pt_zip' (z := 0) (by show (0 : ℝ) ≤ (0 : ℂ).im; simp), Rid.zip_tip C.reg C.pos C.lt.le]

theorem ext : Extended (X.zipChart s) half (X.zipChart s '' half) := by
  obtain ⟨a, ha, -, -, hZ, -, -⟩ := C.reg.exists_fine C.pos C.lt.le
  obtain ⟨U, -, h, -, -⟩ := StrongMarkov.zipChart_chord ha.good.2.2.1 ha.good.2.2.2 ha.good.1 ha.good.2.1 C.pos
  rw [hZ] at h
  rwa [h.1.2.2.1.image_eq]

/-- **Along each side of the past the time decreases away from the tip.** -/
theorem bank_mono (e : Side) {x₁ x₂ : ℝ} {t₁ t₂ : ℝ≥0} (h2 : 0 < x₂) (h12 : x₂ < x₁) (m1 : t₁ ≤ s) (m2 : t₂ ≤ s) (hH : X.η t₁ ∈ H)
    (e1 : X.zipChart s (realPt (e.sign * x₁)) = pt (X.η t₁)) (e2 : X.zipChart s (realPt (e.sign * x₂)) = pt (X.η t₂)) : t₁ ≤ t₂ := by
  by_contra hcon
  push Not at hcon
  have hray : ∀ x : ℝ, 0 < x → e.sign * x ∈ e.ray := fun x hx => by
    show 0 < e.sign * (e.sign * x)
    cases e <;> simpa [Side.sign] using hx
  have hs2 : ∀ x : ℝ, e.sign * (e.sign * x) = x := fun x => by cases e <;> simp [Side.sign]
  have hlc : Continuous fun x : ℝ => X.zipChart s (realPt (e.sign * x)) :=
    continuousOn_univ.1 (C.geo.cont.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn
      fun t _ => N4_5.pt_mem_closure_half (by simp))
  -- the line up to `x₂` is on the past
  have hall : ∀ x ∈ Icc 0 x₂, ∃ t : ℝ≥0, t ≤ s ∧ X.zipChart s (realPt (e.sign * x)) = pt (X.η t) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · refine ⟨s, le_rfl, ?_⟩
      rw [← h, mul_zero]; exact C.zip_tip
    rcases hx.2.eq_or_lt with h' | h'
    · exact ⟨t₂, m2, h' ▸ e2⟩
    rcases C.geo.bd e _ (hray x h) with h3 | ⟨y, hy, h3⟩
    · exact C.mem_past.1 h3
    · by_contra hn
      have h4 : realPt y ∉ (X.segment s).trace := fun h4 => hn (by
        obtain ⟨t, ht, h5⟩ := C.mem_past.1 h4; exact ⟨t, ht, h3.trans h5⟩)
      obtain ⟨y', h5, h6, -⟩ := C.geo.mono e _ (hray x h) (e.sign * x₂) (by rw [hs2, hs2]; exact h') y h3 h4
      exact h6 (h5 ▸ e2 ▸ C.mem_past.2 ⟨t₂, m2, rfl⟩)
  choose! τ hτ hτ' using hall
  have h0 : (0 : ℝ) ∈ Icc 0 x₂ := ⟨le_rfl, h2.le⟩
  have hX : ContinuousOn (fun t : ℝ≥0 => pt (X.η t)) (Icc 0 s) := (OnePoint.continuous_coe.comp C.reg.cont).continuousOn
  have hXi : InjOn (fun t : ℝ≥0 => pt (X.η t)) (Icc 0 s) := fun a ha b hb h => C.eta_inj ha.2 hb.2 (OnePoint.coe_injective h)
  have hτc : ContinuousOn τ (Icc 0 x₂) := by
    have hemb : Topology.IsInducing ((Icc 0 s).domRestrict fun t : ℝ≥0 => pt (X.η t)) :=
      (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hX) (injOn_iff_injective.1 hXi)).isInducing
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : Icc 0 x₂ => (⟨τ x, bot_le, hτ x x.2⟩ : Icc 0 s) := by
      refine hemb.continuous_iff.2 ?_
      have : ((Icc 0 s).domRestrict (fun t : ℝ≥0 => pt (X.η t)) ∘ fun x : Icc 0 x₂ => (⟨τ x, bot_le, hτ x x.2⟩ : Icc 0 s)) =
          fun x : Icc 0 x₂ => X.zipChart s (realPt (e.sign * (x : ℝ))) := funext fun x => (hτ' x x.2).symm
      rw [this]
      exact hlc.comp continuous_subtype_val
    exact continuous_subtype_val.comp h1
  have e3 : τ x₂ = t₂ := C.eta_inj (hτ _ ⟨h2.le, le_rfl⟩) m2 (OnePoint.coe_injective ((hτ' _ ⟨h2.le, le_rfl⟩).symm.trans e2))
  have e4 : τ 0 = s := C.eta_inj (hτ _ h0) le_rfl (OnePoint.coe_injective ((hτ' _ h0).symm.trans (by rw [mul_zero]; exact C.zip_tip)))
  obtain ⟨x₃, hx₃, e5⟩ : ∃ x₃ ∈ Icc 0 x₂, τ x₃ = t₁ := intermediate_value_Icc' h2.le hτc ⟨e3 ▸ hcon.le, e4 ▸ m1⟩
  have h3 : x₃ < x₂ := lt_of_le_of_ne hx₃.2 fun h => by rw [h, e3] at e5; exact hcon.ne e5
  -- the past before `t₁` with a half-line
  have hray0 : Disjoint (alongRay .right).trace half := disjoint_left.2 fun q h1 h2 => by
    rcases N7_4.ZipConj.alongRay_trace_cases h1 with h | ⟨y, -, h⟩
    · exact N7_4.ZipConj.pole_not_half (h ▸ h2)
    · exact N7_4.ZipConj.realPt_not_half y (h ▸ h2)
  have ht1 : 0 < t₁ := lt_of_le_of_lt bot_le hcon
  have hη0 : X.η 0 = 0 := C.reg.gen.1.1
  set N : Set Sph := (fun t : ℝ≥0 => pt (X.η t)) '' Ico 0 t₁ ∪ (alongRay .right).trace with hNdef
  have hr0 : pt 0 ∈ (alongRay .right).trace := by
    have := N14_1.alongRay_start .right
    rw [← this]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hr1 : pole ∈ (alongRay .right).trace := by
    have := N14_1.alongRay_finish .right
    rw [← this]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hN : IsPreconnected N := by
    refine IsPreconnected.union (pt 0) ⟨0, ⟨le_rfl, ht1⟩, by show pt (X.η 0) = _; rw [hη0]⟩ hr0 ?_ ?_
    · exact (ordConnected_Ico.isPreconnected).image _ (OnePoint.continuous_coe.comp C.reg.cont).continuousOn
    · exact isPreconnected_Icc.image _ (run_cont _).continuousOn
  have hNV : Disjoint N (X.zipChart s '' half) := by
    refine disjoint_left.2 ?_
    rintro _ h1 ⟨q, hq, rfl⟩
    rcases h1 with ⟨t, ht, h1⟩ | h1
    · exact (C.geo.up hq).2 (h1 ▸ C.mem_past.2 ⟨t, ht.2.le.trans m1, rfl⟩)
    · exact disjoint_left.1 hray0 h1 (C.geo.up hq).1
  have hp1 : pt (X.η t₁) ∈ half := ⟨_, hH, rfl⟩
  have hpN : pt (X.η t₁) ∉ N := by
    rintro (⟨t, ht, h1⟩ | h1)
    · exact ht.2.ne (C.eta_inj (ht.2.le.trans m1) m1 (OnePoint.coe_injective h1))
    · exact disjoint_left.1 hray0 h1 hp1
  have hoff : pt (X.η t₁) ∉ X.zipChart s '' half := by
    rintro ⟨q, hq, h1⟩
    exact (C.geo.up hq).2 (h1 ▸ C.mem_past.2 ⟨t₁, m1, rfl⟩)
  have hV : pole ∉ X.zipChart s '' half := by
    rintro ⟨q, hq, h1⟩
    exact N7_4.ZipConj.pole_not_half (h1 ▸ (C.geo.up hq).1)
  have e6 : X.zipChart s (realPt (e.sign * x₃)) = pt (X.η t₁) := by rw [hτ' _ hx₃, e5]
  have e7 : X.zipChart s (realPt (e.sign * x₂)) ∈ N := e2 ▸ Or.inl ⟨t₂, ⟨bot_le, hcon⟩, rfl⟩
  have e8 : X.zipChart s pole ∈ N := by rw [C.geo.inf]; exact Or.inr hr1
  cases e
  · exact N11_4Tgn.loop C.ext hV (a := Side.left.sign * x₁) (b := Side.left.sign * x₂) (c := Side.left.sign * x₃) (by simp only [Side.sign]; linarith)
      (by simp only [Side.sign]; linarith) e1 e6 hoff hN hNV hpN e7 e8
  · exact N11_4Tgn.loop C.ext hV (a := Side.right.sign * x₃) (b := Side.right.sign * x₂) (c := Side.right.sign * x₁) (by simp only [Side.sign]; linarith)
      (by simp only [Side.sign]; linarith) e6 e1 hoff hN hNV hpN e7 e8

end CutAt

end CriticalFK.P225
