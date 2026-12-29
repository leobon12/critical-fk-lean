import CriticalFK.P2180Plan
import CriticalFK.P2176

/-! P2258: **`P2180.Gap5`** (partners begin on the same side). A begin at a jump is the first place of the passage or remaining cell, which lies in W; so the two callers are near each other there (`P2148.near_in` at the first place), the partner has a birth on the same side
at the same place, and at one time a caller has one birth, on one side (`born_side`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2258
open I01 P1548 P2153 P2148 P2176
open K13 (Visit)
open P598 (BornAt nodeAt sourceOf)
open P2067 (Alive)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' : S12.Address} {i i' : ℕ} {s s' ℓ : ℝ≥0} {Q Q' : Part}

/-- **At one time a caller has a birth on one side only.** -/
theorem born_side (F : Fine (tt r) V) {k k' : Fin 2} (h : BornAt r.1.1 a i k s) (h' : BornAt r.1.1 a i' k' s) : k = k' := by
  obtain rfl := F.tree.apart _ _ _ _ _ _ h h'
  have e := congrArg Prod.snd (K13.cut_unique ((F.good.ready.born a i k s).1 h) ((F.good.ready.born a i k' s).1 h'))
  fin_cases k <;> fin_cases k' <;> first | rfl | (simp [P1552.sideIx] at e)

/-- One direction, from a birth to its partner. -/
theorem side_near (L : Link W (tt r) (tt r') V V') (N : Near W r.1.1 r'.1.1 a s a' s') (h' : ∃ k, BornAt r'.1.1 a' i' k s') {l : ℕ} (h : ∃ (k : Fin 2) (τ : ℝ≥0), BornAt r.1.1 a i k τ ∧ l = k.val)
    (hs : ∃ k, BornAt r.1.1 a i k s) : ∃ (k : Fin 2) (τ : ℝ≥0), BornAt r'.1.1 a' i' k τ ∧ l = k.val := by
  obtain ⟨k, τ, h1, rfl⟩ := h
  obtain ⟨k₁, h2⟩ := hs
  obtain rfl := L.one.tree.once _ _ _ _ _ _ h1 h2
  obtain ⟨j, h3, -⟩ := N.born h1
  obtain ⟨k₂, h4⟩ := h'
  obtain rfl := born_side L.two h3 h4
  exact ⟨_, _, h4, rfl⟩

/-- Partners which are near each other at the begin are born on the same side. -/
theorem side_iff (L : Link W (tt r) (tt r') V V') (hM : Match W r.1.1 r'.1.1 a s ℓ a' s') (ha : Alive r.1.1 a (s + ℓ)) (hin : P1996.span r.1.1 a s (s + ℓ) ⊆ onSphere W) (hl : 0 < ℓ)
    (h : ∃ k, BornAt r.1.1 a i k s) (h' : ∃ k, BornAt r'.1.1 a' i' k s') (l : ℕ) :
    (∃ (k : Fin 2) (τ : ℝ≥0), BornAt r.1.1 a i k τ ∧ l = k.val) ↔ ∃ (k : Fin 2) (τ : ℝ≥0), BornAt r'.1.1 a' i' k τ ∧ l = k.val := by
  have h0 : 0 < s := by obtain ⟨k, -, -, -, -, -, h, -⟩ := h; exact h
  have N := near_in L hM ha hin hl zero_le (by rwa [add_zero])
  rw [add_zero, add_zero] at N
  exact ⟨fun k => side_near L N h' k h, fun k => side_near L.symm N.symm h k h'⟩

/-- **Partners begin on the same side.** -/
theorem lead_same (L : Link W (tt r) (tt r') V V') (hP : Proper r.1.1 Q) (hS : SamePart (points W) r r' Q Q') (hin : body r Q ⊆ onSphere W) (hR : P2180.Runs Q) (l : ℕ) :
    P2180.Lead r.1.1 Q l ↔ P2180.Lead r'.1.1 Q' l := by
  cases Q with
  | sweep a e f =>
    cases Q' <;> first | exact hS.elim | skip
    rename_i a' e' f'
    obtain ⟨c, -, s, t, s', h1, h2, h3, h4, h5, h6⟩ := hS
    cases e <;> cases e' <;> first | exact c.elim | exact Iff.rfl | skip
    obtain ⟨s₁, t₁, p, p1, p2, p3, p4, p5⟩ := hP
    obtain rfl := at_only L.one.tree h2 p3
    obtain ⟨ℓ, rfl⟩ := exists_add_of_le h3.le
    refine side_iff L (match_of_passage h6) ⟨p, p1, p5⟩ ?_ (pos_of_lt_add_right h3) h1 h4 l
    rw [← sweep_bulk L.one.tree h1 h2]; exact hin
  | rest a e =>
    cases Q' <;> first | exact hS.elim | skip
    rename_i a' e'
    obtain ⟨c, s, s', h1, h2, h3⟩ := hS
    cases e <;> cases e' <;> first | exact c.elim | exact Iff.rfl | skip
    · obtain ⟨p, p', q1, q2, -, -, q3, -⟩ := h3
      have q := q3 h1
      refine and_congr Iff.rfl ⟨fun ⟨x, x1, x2⟩ => ⟨p', q2, ?_⟩, fun ⟨x, x1, x2⟩ => ⟨p, q1, ?_⟩⟩
      · cases Option.some.inj (q1.symm.trans x1); exact q.symm.trans x2
      · cases Option.some.inj (q2.symm.trans x1); exact q.trans x2
    · obtain ⟨s₁, p, p1, p2, p3, p4⟩ := hP
      obtain rfl := at_only L.one.tree h1 p2
      obtain ⟨ℓ, hl, ha⟩ := alive_more ⟨p, p1, p3⟩
      refine side_iff L (match_of_end h3 ha) ha (rest_span.trans ?_) hl h1 h2 l
      rw [← rest_bulk L.one.tree h1]; exact hin
  | bridge => exact hR.elim
  | slice => exact hR.elim
  | central => exact hR.elim

/-- **The task.** All hypotheses are named statements. -/
theorem Gap5_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2180.Gap5 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  refine ⟨univ, {r | ∃ V, Fine (tt r) V}, .of_forall fun _ => trivial, fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro ω - r ⟨V, F⟩ ω' - r' ⟨V', F'⟩ - - hTw
  refine ⟨∅, ∅, measure_empty, measure_empty, fun u _ u' _ e e' J J' π π' ok hin ok' hS s j j' Q Q' hQ hQ' hR l _ => ?_⟩
  exact lead_same (link_of hWU F F' hTw) (ok.2.2.2.1.proper _ (spot_mem hQ)) (spot_same hS hQ hQ') (hin _ (spot_mem hQ)) hR l

end CriticalFK.P2258
#print axioms CriticalFK.P2258.Gap5_of
#check (CriticalFK.P2258.Gap5_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2180.Gap5)
