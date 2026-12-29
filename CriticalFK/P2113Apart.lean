import CriticalFK.P2113Match
import CriticalFK.P1514Ends

/-! P2113: side minima of one caller, one surface. Two of them are equal or far apart (`sharp_low`). If two windows without a common step have the same minimum, each has one step only, and between them is one jump of the other side (`apart`);
so the equality is a chain of equalities of windows with a common step (`chain`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1153 P1374 P1513 P1644

section path
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- Two windows one after the other with one limit of the minima: each is one step, and they are next to each other. -/
theorem apart (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f₁ f₁' f₂ f₂' : ℕ → ℕ} {x₁ y₁ x₂ y₂ : ℝ≥0} (W₁ : Win p ω a v f₁ f₁' x₁ y₁) (W₂ : Win p ω a v f₂ f₂' x₂ y₂)
    (hlt : ∀ᶠ j in atTop, f₁' j < f₂ j) (s : Fin 2) {m : ℝ} (hm₁ : Tendsto (fun j => (mn p ω a f₁ f₁' s j : ℝ) / p.scale j) atTop (𝓝 m))
    (hm₂ : Tendsto (fun j => (mn p ω a f₂ f₂' s j : ℝ) / p.scale j) atTop (𝓝 m)) : ∀ᶠ j in atTop, f₁ j = f₁' j ∧ f₂ j = f₂' j ∧ f₂ j = f₁' j + 1 := by
  obtain ⟨s', hne, hs⟩ := other s
  set U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨i₁, hi₁⟩ := mn_arg (p := p) (ω := ω) (a := a) f₁ f₁' s
  obtain ⟨i₂, hi₂⟩ := mn_arg (p := p) (ω := ω) (a := a) f₂ f₂' s
  have a₁ : ∀ᶠ j in U, f₁ j ≤ i₁ j ∧ i₁ j ≤ f₁' j ∧ mn p ω a f₁ f₁' s j = len p ω a j (i₁ j) s := hU (W₁.le.mono hi₁)
  have a₂ : ∀ᶠ j in U, f₂ j ≤ i₂ j ∧ i₂ j ≤ f₂' j ∧ mn p ω a f₂ f₂' s j = len p ω a j (i₂ j) s := hU (W₂.le.mono hi₂)
  obtain ⟨θ₁, h₁, p1, p2, p3, p4, p5, -⟩ := P1644.seen g hv hF W₁ s hU (a₁.mono fun j h => h.1) (a₁.mono fun j h => h.2.1)
  obtain ⟨θ₂, h₂, q1, q2, q3, q4, q5, -⟩ := P1644.seen g hv hF W₂ s hU (a₂.mono fun j h => h.1) (a₂.mono fun j h => h.2.1)
  obtain rfl : h₁ = m := tendsto_nhds_unique (p5.congr' (a₁.mono fun j h => by simp only [h.2.2])) (hm₁.mono_left hU)
  obtain rfl : h₂ = h₁ := tendsto_nhds_unique (q5.congr' (a₂.mono fun j h => by simp only [h.2.2])) (hm₂.mono_left hU)
  have v₁ := p4.val g hv p3
  have v₂ := q4.val g hv q3
  have w₁ := special g hv hF W₁ hs hm₁ p1 p2 p3 v₁
  have hy : y₁ ≤ x₂ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (W₁.last.fin.tendsto g hv) (W₂.first.fin.tendsto g hv) (by
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))
  have hθ : θ₁ = θ₂ := by
    rcases (p2.trans (hy.trans q1)).lt_or_eq with h | h
    · rcases w₁ with w | w
      · exact (hF θ₁ θ₂ h₂ q3 ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨h, w, v₂⟩))))⟩).elim
      · exact (w θ₂ q3 h.ne' v₂).elim
    · exact h
  subst hθ
  obtain rfl : y₁ = θ₁ := le_antisymm (hy.trans q1) p2
  obtain rfl : x₂ = y₁ := le_antisymm q1 hy
  by_cases h0 : G (path v) x₂ = 0
  · obtain ⟨j, hj⟩ := hlt.exists
    exact absurd (W₁.last.same_flat W₂.first h0 j) hj.ne
  obtain ⟨I, hI⟩ := P1644.jump_at g hv p3 h0
  have cut₁ : ∀ᶠ j in atTop, f₁' j = I j ∧ f₂ j = I j + 1 := by
    rcases W₁.last.at_jump g hv h0 hI with c | c <;> rcases W₂.first.at_jump g hv h0 hI with c' | c'
    · obtain ⟨j, r1, r2, r3⟩ := (hlt.and (c.and c')).exists; omega
    · exact c.and c'
    · obtain ⟨j, r1, r2, r3⟩ := (hlt.and (c.and c')).exists; omega
    · obtain ⟨j, r1, r2, r3⟩ := (hlt.and (c.and c')).exists; omega
  have e₁ : h₂ = Function.leftLim (sw v s) x₂ := by
    rcases p4.jump h0 I hI with c | c
    · exact c.2
    · obtain ⟨j, r1, r2, r3⟩ := (c.1.and (a₁.and (hU cut₁))).exists; omega
  have e₂ : h₂ = sw v s x₂ := by
    rcases q4.jump h0 I hI with c | c
    · obtain ⟨j, r1, r2, r3⟩ := (c.1.and (a₂.and (hU cut₁))).exists; omega
    · exact c.2
  obtain rfl : x₁ = x₂ := by
    rcases eq_or_lt_of_le p1 with h | h
    · exact h
    · exact (no_back hF hne hs p3 h0 (e₁ ▸ ⟨x₁, h, fun r hr => above g hv hF W₁ s hm₁ hr.1 hr.2⟩)).elim
  obtain rfl : y₂ = x₁ := by
    rcases eq_or_lt_of_le q2 with h | h
    · exact h.symm
    · exact (no_fwd hF hne hs p3 h0 (e₂ ▸ ⟨y₂, h, fun r hr => above g hv hF W₂ s hm₂ hr.1 hr.2⟩)).elim
  have c₁ : ∀ᶠ j in atTop, f₁ j = I j := by
    rcases W₁.first.at_jump g hv h0 hI with c | c
    · exact c
    · obtain ⟨j, r1, r2, r3⟩ := (c.and (cut₁.and W₁.le)).exists; omega
  have c₂ : ∀ᶠ j in atTop, f₂' j = I j + 1 := by
    rcases W₂.last.at_jump g hv h0 hI with c | c
    · obtain ⟨j, r1, r2, r3⟩ := (c.and (cut₁.and W₂.le)).exists; omega
    · exact c
  filter_upwards [cut₁, c₁, c₂] with j r1 r2 r3
  omega
end path

section run
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- The order of two cuts is settled. -/
theorem order_or (S : Pt p z h) {n t u} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) :
    (∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u) ∨ ∀ᶠ j in atTop, Stp ((run p z h).stage j) n u < Stp ((run p z h).stage j) n t := by
  obtain ⟨a, v, hv, hf⟩ := follow S.site.ready.base n hn
  obtain ⟨f, x, C, e⟩ := cut_seq S hv hf hn ht
  obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn hu
  refine (P1514.end_order S.site.ready.base hv C.fin C'.fin).imp (fun h => ?_) fun h => ?_ <;> filter_upwards [h, e, e'] with j a b c <;> rw [b.1, c.1] <;> exact a

/-- y is above y by an order of the scale. -/
def Far (p : PrimaryData Ω) (y y' : ℕ → ℤ) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, (y j : ℝ) + δ * p.scale j ≤ y' j

theorem Far.ne (S : Pt p z h) {y y'} (H : Far p y y') : ∀ᶠ j in atTop, y j < y' j := by
  obtain ⟨δ, h1, h2⟩ := H
  filter_upwards [h2, S.site.ready.base.scale.eventually_gt_atTop 0] with j a b
  have := mul_pos h1 b
  exact_mod_cast (show (y j : ℝ) < y' j by linarith)

/-- Two windows of one side: their minima are equal, or far apart. -/
theorem sharp_low (S : Pt p z h) {n t u t' u'} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (ht' : IsCut h n t') (hu' : IsCut h n u') (s : F14.Side)
    (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u) (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t' ≤ Stp ((run p z h).stage j) n u') :
    (∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n t' u' s j) ∨ Far p ((run p z h).low n t u s) ((run p z h).low n t' u' s) ∨
      Far p ((run p z h).low n t' u' s) ((run p z h).low n t u s) := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f₁, x₁, C₁, e₁⟩ := cut_seq S hv hf hn ht
  obtain ⟨f₁', y₁, C₁', e₁'⟩ := cut_seq S hv hf hn hu
  obtain ⟨f₂, x₂, C₂, e₂⟩ := cut_seq S hv hf hn ht'
  obtain ⟨f₂', y₂, C₂', e₂'⟩ := cut_seq S hv hf hn hu'
  have F := S.set3.fine a v hv
  have W₁ : Win p z.1 a v f₁ f₁' x₁ y₁ := ⟨C₁, C₁', by filter_upwards [h1, e₁, e₁'] with j a b c; rwa [b.1, c.1] at a⟩
  have W₂ : Win p z.1 a v f₂ f₂' x₂ y₂ := ⟨C₂, C₂', by filter_upwards [h2, e₂, e₂'] with j a b c; rwa [b.1, c.1] at a⟩
  obtain ⟨m₁, -, l1⟩ := mn_limit g hv F W₁ (num s)
  obtain ⟨m₂, -, l2⟩ := mn_limit g hv F W₂ (num s)
  have q1 := low_seq hn hf e₁ e₁' s
  have q2 := low_seq hn hf e₂ e₂' s
  have far : ∀ {A A' : ℕ → ℕ} {b b' : ℝ}, b < b' → Tendsto (fun j => (A j : ℝ) / p.scale j) atTop (𝓝 b) → Tendsto (fun j => (A' j : ℝ) / p.scale j) atTop (𝓝 b') →
      ∀ᶠ j in atTop, (A j : ℝ) + (b' - b) / 2 * p.scale j ≤ A' j := by
    intro A A' b b' hb k1 k2
    filter_upwards [(k2.sub k1).eventually (lt_mem_nhds (half_lt_self (sub_pos.2 hb))), g.scale.eventually_gt_atTop 0] with j r1 r2
    rw [← sub_div, lt_div_iff₀ r2] at r1
    linarith
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact .inr (.inl ⟨_, half_pos (sub_pos.2 hm), by filter_upwards [q1, q2, far hm l1 l2] with j r1 r2 r3; rw [r1, r2]; exact_mod_cast r3⟩)
  · refine .inl ?_
    filter_upwards [q1, q2, not_frequently.1 (no_less g hv F W₁ W₂ (num s) l1 l2), not_frequently.1 (no_less g hv F W₂ W₁ (num s) l2 l1)] with j r1 r2 r3 r4
    rw [r1, r2]; omega
  · exact .inr (.inr ⟨_, half_pos (sub_pos.2 hm), by filter_upwards [q1, q2, far hm l2 l1] with j r1 r2 r3; rw [r1, r2]; exact_mod_cast r3⟩)

theorem low_two {x : PalmSample} {n l s} (H : sideLen x n l s = sideLen x n (l + 1) s) : low x n l (l + 1) s = sideLen x n l s := by
  unfold P965.low
  have : {k | ∃ i, l ≤ i ∧ i ≤ l + 1 ∧ k = sideLen x n i s} = {sideLen x n l s} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨i, h1, h2, rfl⟩
      rcases (show i = l ∨ i = l + 1 by omega) with rfl | rfl
      exacts [rfl, H.symm]
    · rintro rfl; exact ⟨l, le_rfl, by omega, rfl⟩
  rw [this, csInf_singleton]

/-- **Equal minima of two windows one after the other** are a chain of equalities between windows with a common step. -/
theorem chain (S : Pt p z h) {n t u t' u'} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (ht' : IsCut h n t') (hu' : IsCut h n u') (s : F14.Side)
    (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u) (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t' ≤ Stp ((run p z h).stage j) n u')
    (h3 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n u < Stp ((run p z h).stage j) n t') (he : ∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n t' u' s j) :
    ∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n u u s j ∧ (run p z h).low n u u s j = (run p z h).low n u t' s j ∧ (run p z h).low n u t' s j = (run p z h).low n t' t' s j ∧
      (run p z h).low n t' t' s j = (run p z h).low n t' u' s j := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f₁, x₁, C₁, e₁⟩ := cut_seq S hv hf hn ht
  obtain ⟨f₁', y₁, C₁', e₁'⟩ := cut_seq S hv hf hn hu
  obtain ⟨f₂, x₂, C₂, e₂⟩ := cut_seq S hv hf hn ht'
  obtain ⟨f₂', y₂, C₂', e₂'⟩ := cut_seq S hv hf hn hu'
  have F := S.set3.fine a v hv
  have W₁ : Win p z.1 a v f₁ f₁' x₁ y₁ := ⟨C₁, C₁', by filter_upwards [h1, e₁, e₁'] with j a b c; rwa [b.1, c.1] at a⟩
  have W₂ : Win p z.1 a v f₂ f₂' x₂ y₂ := ⟨C₂, C₂', by filter_upwards [h2, e₂, e₂'] with j a b c; rwa [b.1, c.1] at a⟩
  obtain ⟨m₁, -, l1⟩ := mn_limit g hv F W₁ (num s)
  have l2 : Tendsto (fun j => (mn p z.1 a f₂ f₂' (num s) j : ℝ) / p.scale j) atTop (𝓝 m₁) := l1.congr' (by
    filter_upwards [he, low_seq hn hf e₁ e₁' s, low_seq hn hf e₂ e₂' s] with j r1 r2 r3
    rw [r2, r3] at r1
    rw [show mn p z.1 a f₁ f₁' (num s) j = mn p z.1 a f₂ f₂' (num s) j by exact_mod_cast r1])
  have hlt : ∀ᶠ j in atTop, f₁' j < f₂ j := by filter_upwards [h3, e₁', e₂] with j a b c; rwa [b.1, c.1] at a
  filter_upwards [apart g hv F W₁ W₂ hlt (num s) l1 l2, e₁, e₁', e₂, e₂', he] with j ⟨r1, r2, r3⟩ q1 q2 q3 q4 q5
  have E : ∀ t u, (run p z h).low n t u s j = ((P965.low (p.finite j z.1) n (Stp ((run p z h).stage j) n t) (Stp ((run p z h).stage j) n u) s : ℕ) : ℤ) := fun _ _ => rfl
  simp only [E] at q5 ⊢
  rw [q1.1.trans r1, q2.1, q3.1.trans r3, q4.1.trans (r2.symm.trans r3)] at q5 ⊢
  simp only [low_self] at q5 ⊢
  have q5 : sideLen (p.finite j z.1) n (f₁' j) s = sideLen (p.finite j z.1) n (f₁' j + 1) s := by exact_mod_cast q5
  rw [low_two q5]
  simp [q5]
end run

end CriticalFK.P2113
#print axioms CriticalFK.P2113.chain
