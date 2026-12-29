import IGBlueprint.Lib.N11_4TgnLop
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N77_3FinFac

/-!
# P225: the two flanks of an incoming marker in a chart

`loop_out`: the loop lemma `N11_4Tgn.loop` with a real point outside. `Flanks`: a chart which reads one simple arc `c` on both flanks of
the root. `Flanks.mono`: the time of the arc decreases along each flank. `Flanks.off`: beyond the flanks the arc is not read again.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib

theorem loop_out {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : pole ∉ V) {a b c d : ℝ}
    (hb : (a < b ∧ b < c) ∨ (c < b ∧ b < a)) (hd : (d < a ∧ d < c) ∨ (a < d ∧ c < d))
    {p : ℂ} (h0 : ψ (realPt a) = pt p) (h1 : ψ (realPt c) = pt p) (hoff : pt p ∉ V) {N : Set Sph} (hN : IsPreconnected N) (hNV : Disjoint N V)
    (hNp : pt p ∉ N) (hbN : ψ (realPt b) ∈ N) (hdN : ψ (realPt d) ∈ N) : False := by
  wlog hac : a < c generalizing a c
  · refine this hb.symm (hd.imp And.symm And.symm) h1 h0 ?_
    rcases hb with h | h <;> [exact absurd (h.1.trans h.2) hac; exact h.1.trans h.2]
  have hb : a < b ∧ b < c := by
    rcases hb with h | h <;> [exact h; exact absurd (h.1.trans h.2) (not_lt.2 hac.le)]
  have hM := (N16_1Fin.mob_translate d).comp N16_1Fin.mob_exchange
  have hx : ∀ x : ℝ, x ≠ d → (IGBlueprint.translate (d : ℂ) ∘ exchange) (realPt (d - x)⁻¹) = realPt x := by
    intro x hx
    have h2 : d - x ≠ 0 := sub_ne_zero.2 hx.symm
    show IGBlueprint.translate (d : ℂ) (exchange (pt (((d - x)⁻¹ : ℝ) : ℂ))) = _
    rw [N33_1Fin.exchange_pt (Complex.ofReal_ne_zero.2 (inv_ne_zero h2)), N16_1Fin.translate_pt]
    show pt _ = pt _
    congr 1
    push_cast
    rw [inv_inv]; ring
  have hp : (IGBlueprint.translate (d : ℂ) ∘ exchange) pole = realPt d := by
    show IGBlueprint.translate (d : ℂ) (exchange pole) = _
    rw [N33_1Fin.exchange_pole, N16_1Fin.translate_pt, zero_add]; rfl
  have hne : a ≠ d ∧ b ≠ d ∧ c ≠ d := by
    rcases hd with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro e <;> linarith [hb.1, hb.2, h.1, h.2]
  have hord : ∀ x y : ℝ, x < y → (d < x ∨ y < d) → (d - x)⁻¹ < (d - y)⁻¹ := by
    rintro x y hxy (h | h)
    · rw [← neg_lt_neg_iff, ← inv_neg, ← inv_neg]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    · exact inv_strictAnti₀ (by linarith) (by linarith)
  refine N11_4Tgn.loop (hM.pre hψ) hV (hord a b hb.1 ?_) (hord b c hb.2 ?_) (p := p) ?_ ?_ hoff hN hNV hNp ?_ ?_
  · rcases hd with h | h <;> [left; right] <;> linarith [hb.1, hb.2, h.1, h.2]
  · rcases hd with h | h <;> [left; right] <;> linarith [hb.1, hb.2, h.1, h.2]
  · rw [Function.comp_apply, hx a hne.1]; exact h0
  · rw [Function.comp_apply, hx c hne.2.2]; exact h1
  · rw [Function.comp_apply, hx b hne.2.1]; exact hbN
  · rw [Function.comp_apply, hp]; exact hdN

/-- A chart which reads the simple arc `c` on `[u, σ]` on both flanks of the root. -/
structure Flanks (φ : SphereMap) (V : Region) (c : ℝ → Sph) (u σ : ℝ) (w : Side → ℝ) : Prop where
  ext : Extended φ half V
  pole : pole ∉ V
  lt : u < σ
  cont : ContinuousOn c (Icc u σ)
  inj : InjOn c (Icc u σ)
  off : ∀ s ∈ Icc u σ, c s ∉ V
  fin : ∀ s ∈ Icc u σ, c s ≠ IGBlueprint.pole
  tip : φ (pt 0) = c σ
  pos : ∀ s, 0 < w s
  read : ∀ s : Side, (fun x : ℝ => φ (realPt (s.sign * x))) '' Icc 0 (w s) = c '' Icc u σ

namespace Flanks

variable {φ : SphereMap} {V : Region} {c : ℝ → Sph} {u σ : ℝ} {w : Side → ℝ} (F : Flanks φ V c u σ w)
include F

theorem line_cont : Continuous fun t : ℝ => φ (realPt t) :=
  continuousOn_univ.1 (F.ext.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun t _ =>
    N4_5.pt_mem_closure_half (by simp))

/-- The time of the arc on a flank. -/
theorem exists_time (s : Side) : ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 (w s)) ∧ (∀ x ∈ Icc 0 (w s), τ x ∈ Icc u σ ∧ c (τ x) = φ (realPt (s.sign * x))) ∧
    τ 0 = σ := by
  have hex : ∀ x ∈ Icc 0 (w s), ∃ t ∈ Icc u σ, c t = φ (realPt (s.sign * x)) := fun x hx => by
    have : φ (realPt (s.sign * x)) ∈ c '' Icc u σ := F.read s ▸ ⟨x, hx, rfl⟩
    exact this
  choose! τ hτ hτ' using hex
  have h0 : (0 : ℝ) ∈ Icc 0 (w s) := ⟨le_rfl, (F.pos s).le⟩
  refine ⟨τ, ?_, fun x hx => ⟨hτ x hx, hτ' x hx⟩, F.inj (hτ 0 h0) ⟨F.lt.le, le_rfl⟩ ?_⟩
  · have hemb : Topology.IsInducing ((Icc u σ).domRestrict c) :=
      (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 F.cont) (injOn_iff_injective.1 F.inj)).isInducing
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : Icc 0 (w s) => (⟨τ x, hτ x x.2⟩ : Icc u σ) := by
      refine hemb.continuous_iff.2 ?_
      have : ((Icc u σ).domRestrict c ∘ fun x : Icc 0 (w s) => (⟨τ x, hτ x x.2⟩ : Icc u σ)) = fun x : Icc 0 (w s) => φ (realPt (s.sign * (x : ℝ))) :=
        funext fun x => hτ' x x.2
      rw [this]
      exact F.line_cont.comp (continuous_const.mul continuous_subtype_val)
    exact continuous_subtype_val.comp h1
  · rw [hτ' 0 h0, mul_zero, ← F.tip]; rfl

theorem arc_pre (I : Set ℝ) (hI : I ⊆ Icc u σ) (hc : IsPreconnected I) : IsPreconnected (c '' I) ∧ Disjoint (c '' I) V :=
  ⟨hc.image _ (F.cont.mono hI), disjoint_left.2 fun _ ⟨t, ht, e⟩ h => F.off t (hI ht) (e ▸ h)⟩

theorem not_const (s : Side) {a b : ℝ} (hab : a < b) (p : Sph) : ¬ ∀ x ∈ Ioo a b, φ (realPt (s.sign * x)) = p := by
  intro h
  cases s
  · refine N77_3Fin.Sup.ext_const F.ext (neg_lt_neg hab) p fun t ht => ?_
    have := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [Side.sign] using this
  · refine N77_3Fin.Sup.ext_const F.ext hab p fun t ht => ?_
    simpa [Side.sign] using h t ht

/-- **The time of the arc decreases along the flank.** -/
theorem mono (s : Side) {x₁ x₂ s₁ s₂ : ℝ} (h2 : 0 ≤ x₂) (h12 : x₂ < x₁) (h1 : x₁ ≤ w s) (m1 : s₁ ∈ Icc u σ) (m2 : s₂ ∈ Icc u σ)
    (e1 : φ (realPt (s.sign * x₁)) = c s₁) (e2 : φ (realPt (s.sign * x₂)) = c s₂) : s₁ ≤ s₂ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ, t1, t2, t3⟩ := F.exists_time s
  have m2' : x₂ ∈ Icc 0 (w s) := ⟨h2, h12.le.trans h1⟩
  have e3 : τ x₂ = s₂ := F.inj (t2 _ m2').1 m2 ((t2 _ m2').2.trans e2)
  obtain ⟨x₃, hx₃, e4⟩ : ∃ x₃ ∈ Icc 0 x₂, τ x₃ = s₁ :=
    intermediate_value_Icc' h2 (t1.mono (Icc_subset_Icc le_rfl m2'.2)) ⟨e3 ▸ hcon.le, t3 ▸ m1.2⟩
  have m3 : x₃ ∈ Icc 0 (w s) := ⟨hx₃.1, hx₃.2.trans m2'.2⟩
  have h3 : x₃ < x₂ := lt_of_le_of_ne hx₃.2 fun e => by rw [e, e3] at e4; linarith
  obtain ⟨y, hy, ey⟩ : c s₂ ∈ (fun x : ℝ => φ (realPt (s.opp.sign * x))) '' Icc 0 (w s.opp) := F.read s.opp ▸ ⟨s₂, m2, rfl⟩
  have ey : φ (realPt (s.opp.sign * y)) = c s₂ := ey
  have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun e => by
    rw [← e, mul_zero] at ey
    have : s₂ = σ := F.inj m2 ⟨F.lt.le, le_rfl⟩ (ey.symm.trans F.tip)
    linarith [m1.2]
  obtain ⟨p, hp⟩ : ∃ p : ℂ, c s₁ = pt p := by
    rcases h : c s₁ with _ | p
    · exact absurd h (F.fin _ m1)
    · exact ⟨p, rfl⟩
  obtain ⟨n1, n2⟩ := F.arc_pre (Ico u s₁) (fun t ht => ⟨ht.1, ht.2.le.trans m1.2⟩) isPreconnected_Ico
  refine loop_out F.ext F.pole (a := s.sign * x₁) (b := s.sign * x₂) (c := s.sign * x₃) (d := s.opp.sign * y) ?_ ?_ (e1.trans hp)
    (((t2 _ m3).2.symm.trans (by rw [e4])).trans hp) (hp ▸ F.off _ m1) n1 n2 (hp ▸ ?_) (e2 ▸ ⟨s₂, ⟨m2.1, hcon⟩, rfl⟩) (ey ▸ ⟨s₂, ⟨m2.1, hcon⟩, rfl⟩)
  · cases s <;> simp only [Side.sign] <;> [left; right] <;> constructor <;> linarith
  · cases s <;> simp only [Side.sign, Side.opp] <;> [right; left] <;> constructor <;> linarith [hx₃.1]
  · rintro ⟨t, ht, e⟩
    exact ht.2.ne (F.inj ⟨ht.1, ht.2.le.trans m1.2⟩ m1 e)

/-- **Beyond the flank an inner point of the arc is not read again.** -/
theorem beyond (s : Side) {x v : ℝ} (hx : w s < x) (hv : v ∈ Ioo u σ) (hn : φ (realPt (s.sign * w s)) ≠ c v) : φ (realPt (s.sign * x)) ≠ c v := by
  intro e
  have hv' := Ioo_subset_Icc_self hv
  have hu' : u ∈ Icc u σ := ⟨le_rfl, F.lt.le⟩
  obtain ⟨x₀, hx₀, e0⟩ : c v ∈ (fun x : ℝ => φ (realPt (s.sign * x))) '' Icc 0 (w s) := F.read s ▸ ⟨v, hv', rfl⟩
  have e0 : φ (realPt (s.sign * x₀)) = c v := e0
  have h0 : x₀ < w s := lt_of_le_of_ne hx₀.2 fun h => hn (h ▸ e0)
  obtain ⟨y, hy, ey⟩ : c u ∈ (fun x : ℝ => φ (realPt (s.opp.sign * x))) '' Icc 0 (w s.opp) := F.read s.opp ▸ ⟨u, hu', rfl⟩
  have ey : φ (realPt (s.opp.sign * y)) = c u := ey
  have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun e => by
    rw [← e, mul_zero] at ey
    exact F.lt.ne (F.inj hu' ⟨F.lt.le, le_rfl⟩ (ey.symm.trans F.tip))
  obtain ⟨p, hp⟩ : ∃ p : ℂ, c v = pt p := by
    rcases h : c v with _ | p
    · exact absurd h (F.fin _ hv')
    · exact ⟨p, rfl⟩
  obtain ⟨n1, n2⟩ := F.arc_pre (Ico u v) (fun t ht => ⟨ht.1, ht.2.le.trans hv'.2⟩) isPreconnected_Ico
  refine F.not_const s h0 (c v) fun x₃ hx₃ => ?_
  have m3 : x₃ ∈ Icc 0 (w s) := ⟨hx₀.1.trans hx₃.1.le, hx₃.2.le⟩
  obtain ⟨v₃, hv₃, e3⟩ : φ (realPt (s.sign * x₃)) ∈ c '' Icc u σ := F.read s ▸ ⟨x₃, m3, rfl⟩
  have h5 : v₃ ≤ v := F.mono s hx₀.1 hx₃.1 hx₃.2.le hv₃ hv' e3.symm e0
  rcases h5.lt_or_eq with h5 | h5
  · exfalso
    refine loop_out F.ext F.pole (a := s.sign * x) (b := s.sign * x₃) (c := s.sign * x₀) (d := s.opp.sign * y) ?_ ?_ (e.trans hp)
      (e0.trans hp) (hp ▸ F.off _ hv') n1 n2 (hp ▸ ?_) (e3 ▸ ⟨v₃, ⟨hv₃.1, h5⟩, rfl⟩) (ey ▸ ⟨u, ⟨le_rfl, hv.1⟩, rfl⟩)
    · cases s <;> simp only [Side.sign] <;> [left; right] <;> constructor <;> linarith [hx₃.1, hx₃.2]
    · cases s <;> simp only [Side.sign, Side.opp] <;> [right; left] <;> constructor <;> linarith [hx₀.1, F.pos .left, F.pos .right]
    · rintro ⟨t, ht, e⟩
      exact ht.2.ne (F.inj ⟨ht.1, ht.2.le.trans hv'.2⟩ hv' e)
  · rw [← e3, h5]

/-- **Beyond the flank the arc is not read on an interval.** -/
theorem off_arc (s : Side) {a b : ℝ} (ha : w s ≤ a) (hab : a < b) : ∃ x ∈ Ioo a b, φ (realPt (s.sign * x)) ∉ c '' Icc u σ := by
  by_contra hcon
  push Not at hcon
  have hsub : (fun x : ℝ => φ (realPt (s.sign * x))) '' Ioo a b ⊆ {c u, c σ, φ (realPt (s.sign * w s))} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, e⟩ := hcon x hx
    rcases hv.1.eq_or_lt with h | h
    · exact Or.inl (h ▸ e.symm)
    rcases hv.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl (h' ▸ e.symm))
    by_contra hn
    refine F.beyond s (ha.trans_lt hx.1) ⟨h, h'⟩ (fun h3 => hn (Or.inr (Or.inr ?_))) e.symm
    exact e.symm.trans h3.symm
  have h1 : (((fun x : ℝ => φ (realPt (s.sign * x))) '' Ioo a b)).Subsingleton := by
    refine not_nontrivial_iff.1 fun hnt => ?_
    refine (isPreconnected_Ioo.image (fun x : ℝ => φ (realPt (s.sign * x))) ?_).infinite_of_nontrivial hnt ((Set.toFinite _).subset hsub)
    exact (F.line_cont.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨m, hm⟩ := exists_between hab
  exact F.not_const s hab _ fun x hx => h1 ⟨x, hx, rfl⟩ ⟨m, hm, rfl⟩

end Flanks

end CriticalFK.P225
