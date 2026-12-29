import CriticalFK.P227Duo
import CriticalFK.P227AnchorPrefix

/-! P227: the common beginning of two legs. Its readout is determined by the two legs: its last portion is the common part
of the two portions which follow the last common token. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {P C₁ C₂ D₁ D₂ : Curve} {A : List DirectedPortion} {R S O : Set Sph} {f g f' g' : SphereMap}

def Meets (C D : Curve) : Prop := ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C.run r = D.run q → C.part 0 r = D.part 0 q

theorem cut_trace (P : Curve) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : (P.part 0 ρ).trace = P.run '' Icc 0 ρ := N15_1.trace_part P le_rfl h0 h1

theorem run_mem_iff (hP : P.Simple) {r s t : ℝ} (hr : r ∈ unitInterval) (hs : 0 ≤ s) (ht : t ≤ 1) : P.run r ∈ P.run '' Icc s t ↔ r ∈ Icc s t :=
  ⟨fun ⟨q, hq, e⟩ => hP ⟨hs.trans hq.1, hq.2.trans ht⟩ hr e ▸ hq, fun h => mem_image_of_mem _ h⟩

/-- The greatest common beginning, with the two times of its end. -/
theorem branch_point (h1 : C₁.Simple) (h2 : C₂.Simple) (hs : C₁.start = C₂.start) (H : Meets C₁ C₂)
    (hc : ∃ c : Curve, c.Nontrivial ∧ c.Prefix C₁ ∧ c.Prefix C₂) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ 0 < ρ₂ ∧ ρ₂ ≤ 1 ∧ commonPrefix C₁ C₂ = C₁.part 0 ρ₁ ∧ commonPrefix C₁ C₂ = C₂.part 0 ρ₂ ∧
      ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂ := by
  obtain ⟨⟨ρ₁, m1, e1⟩, ⟨ρ₂, m2, e2⟩, h3⟩ := Classical.epsilon_spec (greatest_prefix hs H)
  change C₁.part 0 ρ₁ = commonPrefix C₁ C₂ at e1
  change C₂.part 0 ρ₂ = commonPrefix C₁ C₂ at e2
  change ∀ b : Curve, b.Prefix C₁ → b.Prefix C₂ → b.Prefix (commonPrefix C₁ C₂) at h3
  have key : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂ := by
    intro r hr q hq e
    have h4 := prefix_trace_subset (h3 (C₁.part 0 r) ⟨r, hr, rfl⟩ ⟨q, hq, (H r hr q hq e).symm⟩)
    have h5 : C₁.run r ∈ (C₁.part 0 r).trace := by rw [cut_trace _ hr.1 hr.2]; exact ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩
    have h6 := h4 h5
    have h7 := h6
    rw [← e1, cut_trace _ m1.1 m1.2, run_mem_iff h1 hr le_rfl m1.2] at h6
    rw [← e2, cut_trace _ m2.1 m2.2, e, run_mem_iff h2 hq le_rfl m2.2] at h7
    exact ⟨h6.2, h7.2⟩
  obtain ⟨c, hcn, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := hc
  have pos : ∀ {C : Curve} {a : ℝ}, C.part 0 a = c → a ∈ unitInterval → 0 < a := fun {C a} h ha => by
    refine lt_of_le_of_ne ha.1 fun h0 => ?_
    rw [← h0, part_const] at h
    rw [← h] at hcn
    have h2 : (Curve.const (C.run 0)).trace.Nontrivial := hcn
    rw [DefectA06.trace_const] at h2
    exact h2.not_subsingleton subsingleton_singleton
  have hab := congrArg Curve.finish (ea.trans eb.symm)
  rw [N31_6.finish_part, N31_6.finish_part] at hab
  obtain ⟨k1, k2⟩ := key a ha b hb hab
  exact ⟨ρ₁, ρ₂, (pos ea ha).trans_le k1, m1.2, (pos eb hb).trans_le k2, m2.2, e1.symm, e2.symm, key⟩

/-- Tokens of a leg are tokens of the path. -/
theorem cut_tok (hP : P.Simple) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {u : Tok} (hu : u ∈ toks A (P.part 0 ρ)) (ht : u ≠ Tok.tgt) :
    u ∈ toks A P ∧ u.time P = ρ * u.time (P.part 0 ρ) := by
  have hC := simple_part' hP le_rfl h0 h1
  have hat : u.at (P.part 0 ρ) = u.at P := by
    cases u with
    | src => exact N31_6.start_part _ _ _
    | mk a => rfl
    | tgt => exact absurd rfl ht
  obtain ⟨k1, k2⟩ := Tok.time_spec hC hu
  rw [N1_1.part_run P ⟨h0.le, h1⟩ k1, hat] at k2
  have k3 : ρ * u.time (P.part 0 ρ) ∈ unitInterval := ⟨mul_nonneg h0.le k1.1, by nlinarith [k1.1, k1.2]⟩
  refine ⟨?_, ?_⟩
  · rcases mem_toks.1 hu with rfl | rfl | ⟨a, ha, -, rfl⟩
    · exact src_mem
    · exact absurd rfl ht
    · exact mk_mem ha ⟨_, k3, k2⟩
  · unfold Tok.time at k2 k3 ⊢
    rw [← k2]; exact P222.firstTime_run hP k3

theorem cut_tok' (hP : P.Simple) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {u : Tok} (hu : u ∈ toks A P) (ht : u ≠ Tok.tgt) (h : u.time P ≤ ρ) :
    u ∈ toks A (P.part 0 ρ) := by
  rcases mem_toks.1 hu with rfl | rfl | ⟨a, ha, -, rfl⟩
  · exact src_mem
  · exact absurd rfl ht
  · obtain ⟨k1, k2⟩ := Tok.time_spec hP hu
    exact mk_mem ha (by rw [cut_trace _ h0.le h1]; exact ⟨_, ⟨k1.1, h⟩, k2⟩)

/-- After the last token of a leg the path has a next token. -/
theorem next_after (hP : P.Simple) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {u : Tok} (n : Next A (P.part 0 ρ) u Tok.tgt) (h : u.time (P.part 0 ρ) < 1) :
    ∃ v, Next A P u v ∧ ρ ≤ v.time P := by
  have hC := simple_part' hP le_rfl h0 h1
  have hu : u ≠ Tok.tgt := by rintro rfl; rw [time_tgt hC] at h; exact lt_irrefl _ h
  obtain ⟨u1, u2⟩ := cut_tok hP h0 h1 n.left hu
  let T : Finset Tok := (toks A P).toFinset.filter fun c => ρ ≤ c.time P
  have hT : T.Nonempty := ⟨Tok.tgt, Finset.mem_filter.2 ⟨List.mem_toFinset.2 tgt_mem, by rw [time_tgt hP]; exact h1⟩⟩
  obtain ⟨v, hv, hmin⟩ := T.exists_min_image (fun c => c.time P) hT
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  refine ⟨v, ⟨u1, List.mem_toFinset.1 hv1, ?_, fun c hc => ?_⟩, hv2⟩
  · rw [u2]; nlinarith
  · by_cases h3 : ρ ≤ c.time P
    · exact Or.inr (hmin c (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc, h3⟩))
    · rw [not_le] at h3
      have hct : c ≠ Tok.tgt := by rintro rfl; rw [time_tgt hP] at h3; exact absurd h1 (not_le.2 h3)
      have h4 := cut_tok' hP h0 h1 hc hct h3.le
      have h5 := (cut_tok hP h0 h1 h4 hct).2
      rcases n.none c h4 with h6 | h6
      · left; rw [h5, u2]; exact mul_le_mul_of_nonneg_left h6 h0.le
      · rw [time_tgt hC] at h6; rw [h5] at h3; nlinarith

/-- The first direction does not see what comes after the first contact. -/
theorem direction_mono (R : Set Sph) (f : SphereMap) (P : Curve) {s t t' : ℝ} (ht : t ≤ t') (h : ∃ u ∈ Ioc s t, P.run u ∈ frontier R) :
    firstDirectionIn R f P s t = firstDirectionIn R f P s t' := by
  obtain ⟨u, hu, hc⟩ := h
  have h' : ∃ u ∈ Ioc s t', P.run u ∈ frontier R := ⟨u, ⟨hu.1, hu.2.trans ht⟩, hc⟩
  have key : ∀ {b : ℝ}, t ≤ b → sInf (insert b {u | u ∈ Ioc s b ∧ P.run u ∈ frontier R}) = sInf {u | u ∈ Ioc s t ∧ P.run u ∈ frontier R} := by
    intro b hb
    have ne : {u | u ∈ Ioc s t ∧ P.run u ∈ frontier R}.Nonempty := ⟨u, hu, hc⟩
    have bd : BddBelow (insert b {u | u ∈ Ioc s b ∧ P.run u ∈ frontier R}) := ⟨s, by
      rintro x (rfl | hx)
      · exact (hu.1.trans_le (hu.2.trans hb)).le
      · exact hx.1.1.le⟩
    refine le_antisymm (csInf_le_csInf bd ne fun x hx => Or.inr ⟨⟨hx.1.1, hx.1.2.trans hb⟩, hx.2⟩) (le_csInf (insert_nonempty _ _) ?_)
    have bd' : BddBelow {u | u ∈ Ioc s t ∧ P.run u ∈ frontier R} := ⟨s, fun x hx => hx.1.1.le⟩
    have low : ∀ x, t ≤ x → sInf {u | u ∈ Ioc s t ∧ P.run u ∈ frontier R} ≤ x := fun x hx =>
      (csInf_le bd' ⟨hu, hc⟩).trans (hu.2.trans hx)
    rintro x (rfl | hx)
    · exact low _ hb
    · rcases le_total x t with h1 | h1
      · exact csInf_le bd' ⟨⟨hx.1.1, h1⟩, hx.2⟩
      · exact low _ h1
  unfold firstDirectionIn
  rw [ite_eq_left ⟨u, hu, hc⟩, ite_eq_left h', key le_rfl, key ht]

/-- Two beginnings of one simple curve with equal traces are equal. -/
theorem prefix_unique {α c d : Curve} (hα : α.Simple) (hc : c.Prefix α) (hd : d.Prefix α) (h : c.trace = d.trace) : c = d := by
  obtain ⟨s, hs, rfl⟩ := hc
  obtain ⟨t, ht, rfl⟩ := hd
  rw [cut_trace _ hs.1 hs.2, cut_trace _ ht.1 ht.2] at h
  have h1 := (run_mem_iff hα hs le_rfl ht.2).1 (h ▸ mem_image_of_mem _ ⟨hs.1, le_rfl⟩)
  have h2 := (run_mem_iff hα ht le_rfl hs.2).1 (h ▸ mem_image_of_mem _ ⟨ht.1, le_rfl⟩)
  rw [le_antisymm h1.2 h2.2]

theorem linked_symm (h : Linked A C₁ C₂) : Linked A C₂ C₁ := fun a ha h1 h2 =>
  ⟨fun k1 k2 => ((h a ha h2 h1).1 k2 k1).symm, fun k1 k2 => ((h a ha h2 h1).2 k2 k1).symm⟩

/-- If the first two legs separate at a marker, so do the other two. -/
theorem branch_mark (hC₁ : C₁.Simple) (hC₂ : C₂.Simple) (hD₁ : D₁.Simple) (hD₂ : D₂.Simple) (l₁ : Linked A C₁ D₁) (l₂ : Linked A C₂ D₂)
    (o₁ : SameMarks A C₁ D₁) (o₁' : SameOrder A C₁ D₁) (o₂ : SameMarks A C₂ D₂) (o₂' : SameOrder A C₂ D₂) {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (a1 : 0 < ρ₁) (a2 : ρ₁ ≤ 1)
    (hC : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂)
    (b1 : 0 < σ₁) (b2 : σ₁ ≤ 1) (b3 : 0 < σ₂) (b4 : σ₂ ≤ 1) (hF : D₁.part 0 σ₁ = D₂.part 0 σ₂) {a : Curve} (ha : a ∈ A)
    (hm : markerPoint a ∈ C₁.trace) (hm' : markerPoint a ∈ C₂.trace) (h : ρ₁ ≤ (Tok.mk a).time C₁) (hmF : markerPoint a ∈ (D₁.part 0 σ₁).trace) :
    σ₁ ≤ (Tok.mk a).time D₁ := by
  by_contra hlt
  rw [not_le] at hlt
  have hF₁ := simple_part' hD₁ le_rfl b1 b2
  have t1 := cut_tok hD₁ b1 b2 (mk_mem ha hmF) (by simp)
  have t2 := cut_tok hD₂ b3 b4 (mk_mem ha (hF ▸ hmF)) (by simp)
  rw [← hF] at t2
  set t := (Tok.mk a).time (D₁.part 0 σ₁) with ht
  have ht1 : t < 1 := by rw [t1.2] at hlt; nlinarith
  have htI : t ∈ unitInterval := (Tok.time_spec hF₁ (mk_mem ha hmF)).1
  have lt1 : (Tok.mk a).time D₁ < 1 := hlt.trans_le b2
  have lt2 : (Tok.mk a).time D₂ < 1 := by rw [t2.2]; nlinarith [htI.1]
  have k1 : (Tok.mk a).time C₁ < 1 := not_le.1 fun hh => not_le.2 lt1 (by
    have := (o₁' _ tgt_mem _ (mk_mem ha hm)).1 (by rw [time_tgt hC₁]; exact hh); rwa [time_tgt hD₁] at this)
  have k2 : (Tok.mk a).time C₂ < 1 := not_le.1 fun hh => not_le.2 lt2 (by
    have := (o₂' _ tgt_mem _ (mk_mem ha hm')).1 (by rw [time_tgt hC₂]; exact hh); rwa [time_tgt hD₂] at this)
  have hd1 := (o₁ a ha).1 hm
  have hd2 := (o₂ a ha).1 hm'
  obtain ⟨s', u', p1, p2, p3, p4, p5⟩ := (l₁ a ha hm hd1).1 k1 lt1
  obtain ⟨s'', u'', q1, q2, q3, q4, q5⟩ := (l₂ a ha hm' hd2).1 k2 lt2
  have g : GermOut D₁ D₂ ((Tok.mk a).time D₁) ((Tok.mk a).time D₂) := by
    refine ⟨σ₁, σ₂, hlt, b2, by rw [t2.2]; nlinarith, b4, ?_⟩
    have e1 := cut_part D₁ ⟨b1.le, b2⟩ htI ⟨zero_le_one, le_rfl⟩
    have e2 := cut_part D₂ ⟨b3.le, b4⟩ htI ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at e1 e2
    rw [t1.2, t2.2, ← e1, ← e2, hF]
  have c1 := Tok.time_spec hC₁ (mk_mem ha hm)
  have c2 := Tok.time_spec hC₂ (mk_mem ha hm')
  have d1 := Tok.time_spec hD₁ (mk_mem ha hd1)
  have d2 := Tok.time_spec hD₂ (mk_mem ha hd2)
  obtain ⟨x, hx, z, hz, hx1, hz1, e⟩ := g.small hD₁ hD₂ d1.1.1 d2.1.1 p3 q3
  have ef := congrArg Curve.finish e
  rw [N31_6.finish_part, N31_6.finish_part] at ef
  have h5 := congrArg Curve.trace p5
  have h6 := congrArg Curve.trace q5
  rw [N15_1.trace_part _ c1.1.1 p1.le p2, N15_1.trace_part _ d1.1.1 p3.le p4] at h5
  rw [N15_1.trace_part _ c2.1.1 q1.le q2, N15_1.trace_part _ d2.1.1 q3.le q4] at h6
  obtain ⟨r, hr, er⟩ := h5.superset (mem_image_of_mem D₁.run (show x ∈ Icc _ _ from ⟨hx.1.le, hx.2⟩))
  obtain ⟨q, hq, eq⟩ := h6.superset (mem_image_of_mem D₂.run (show z ∈ Icc _ _ from ⟨hz.1.le, hz.2⟩))
  have hrI : r ∈ unitInterval := ⟨c1.1.1.trans hr.1, hr.2.trans p2⟩
  have hqI : q ∈ unitInterval := ⟨c2.1.1.trans hq.1, hq.2.trans q2⟩
  have h7 := (hC r hrI q hqI (er.trans (ef.trans eq.symm))).1
  have h8 : r = (Tok.mk a).time C₁ := le_antisymm (h7.trans h) hr.1
  have h9 : D₁.run x = D₁.run ((Tok.mk a).time D₁) := by rw [← er, h8, c1.2, d1.2]; rfl
  exact hx.1.ne' (hD₁ ⟨d1.1.1.trans hx.1.le, hx1⟩ d1.1 h9)

end CriticalFK.P227
#print axioms CriticalFK.P227.branch_point
#print axioms CriticalFK.P227.next_after
#print axioms CriticalFK.P227.branch_mark
