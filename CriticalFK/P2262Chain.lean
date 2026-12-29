import CriticalFK.P2262Born
import CriticalFK.P2262Law

/-! P2262, part 9: places which are not lost lie on rings (`near_all`), by induction on the address: the rim of a negative child is a segment of a side of its mother, and this side near a height which it does not take comes from a jump, hence from a ring, or from the rim of the mother. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt)
open P1823 (Stop)
open P2036 (nd)

theorem side_concat (s : Bool) (l : List ℕ) (i : ℕ) : S48.sideAddress s (l ++ [i]) = kid (S48.sideAddress s l) i := by
  rw [P2066.kid_child]
  cases s <;> cases l <;> simp [S48.sideAddress, P873.child]

/-- Only what is above n is read. -/
theorem lost_congr {w w' : ℕ → S12.SidePath} {r r' : ℕ → ℝ} {t t' : ℕ → ℝ≥0 × ℝ≥0} {c c' : ℕ → Pick} : ∀ (n : ℕ), (∀ i < n, w i = w' i ∧ r i = r' i ∧ t i = t' i ∧ c i = c' i) → ∀ x, Lost w r t c n x → Lost w' r' t' c' n x
  | 0, _, _, h => h
  | n + 1, h1, x, h => by
    unfold Lost at h ⊢
    obtain ⟨a1, a2, a3, a4⟩ := h1 n (by omega)
    rw [← a1, ← a2, ← a3, ← a4]
    exact h.imp_right fun h => h.imp_right fun h => h.imp_right (lost_congr n (fun i hi => h1 i (by omega)) _)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- The source numbers converge (a clause of `I01.PrimaryLabels`). -/
def Sourced (y : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ a, Tendsto (fun j => finitePrimarySource (y.primary.finite j ω) a) atTop (𝓝 ((y.primary.limit ω).sources (Encodable.encode a)))

/-- The source of a node is the source number of its address, or 0. -/
theorem source_or (S : P1860.Fit y ω) (hS : Sourced y ω) (a : S12.Address) : ∃ b, sourceOf (nd (surfaceInput y ω) a) = src b ((y.primary.limit ω).sources (Encodable.encode a)) := by
  have T := S.sam.typ
  have h1 := P1697.source_lim' T a
  have h2 := hS a
  have hv : (y.primary.limit ω).tree a = _ := (P2066.facts_of S).tree.node a
  rw [hv] at h1
  have h3 : ∀ᶠ j in atTop, P560.sourceOf (P1697.tr y.primary ω j a) = finitePrimarySource (y.primary.finite j ω) a ∨ P560.sourceOf (P1697.tr y.primary ω j a) = 0 := by
    filter_upwards [P1697.data_ev T a] with j ⟨c, hc, _⟩
    have e : P1697.tr y.primary ω j a = .inr (callerNode (y.primary.finite j ω).2.1 c (Encodable.encode a) (y.primary.scale j) (pairAreaUnit (y.primary.scale j))) := by
      change finitePrimary _ _ _ a = _
      unfold finitePrimary; rw [hc]
    rw [e]
    change (if c.fresh ∧ 0 < c.disk.filling.1 then _ else 0) = _ ∨ (if c.fresh ∧ 0 < c.disk.filling.1 then _ else 0) = _
    by_cases h : c.fresh ∧ 0 < c.disk.filling.1
    · left; rw [ite_eq_left h]; unfold finitePrimarySource; rw [hc]; rfl
    · right; rw [ite_eq_right h]
  by_cases hf : ∃ᶠ j in atTop, P560.sourceOf (P1697.tr y.primary ω j a) = finitePrimarySource (y.primary.finite j ω) a
  · exact ⟨true, tendsto_nhds_unique_of_frequently_eq h1 h2 hf⟩
  · refine ⟨false, tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)⟩
    filter_upwards [h3, not_frequently.1 hf] with j a b using (a.resolve_left b).symm

/-- **A side near the height l**, if the places on the rim are known. -/
theorem near_level (S : Calm y ω) (hS : Sourced y ω) {a : S12.Address} {G : ℝ → Prop} (IH : ∀ x, 0 < x → x < perimOf (nd (surfaceInput y ω) a) → G x → Near y ω (fun j => RimAt y ω j a) (roof (surfaceInput y ω) a) x)
    (k : Fin 2) {l : ℝ} (h0 : 0 < l) (hG : ∀ b m, put (path (nd (surfaceInput y ω) a)) (src b ((y.primary.limit ω).sources (Encodable.encode a))) k m l ≠ 0 ∧ G (put (path (nd (surfaceInput y ω) a)) (src b ((y.primary.limit ω).sources (Encodable.encode a))) k m l))
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) {F : ℕ → ℕ} (hF : Stop y.primary ω a (nd (surfaceInput y ω) a) 1 F s) (h1 : l < sideOf (nd (surfaceInput y ω) a) k s)
    (miss : ∀ r ≤ s, ¬ P143.Val (sideOf (nd (surfaceInput y ω) a) k) r l) : Near y ω (fun j => SlotAt y ω j a (F j) k) (roof (surfaceInput y ω) a) (sideOf (nd (surfaceInput y ω) a) k s - l) := by
  refine near_side S hs hF k h0 h1 miss fun h2 => ?_
  have hv := S.ready.facts.tree.node a
  set p := nd (surfaceInput y ω) a with hp
  obtain ⟨b, hb⟩ := source_or S.fit hS a
  have p0 : 0 < sideOf p 0 0 := S.ready.pos a 0 0 (by exact_mod_cast zero_le.trans_lt hs)
  have p1 : 0 < sideOf p 1 0 := S.ready.pos a 1 0 (by exact_mod_cast zero_le.trans_lt hs)
  have hP : 0 < perimOf p := add_pos p0 p1
  set B := if k = 0 then sourceOf p * perimOf p + (sideOf p k 0 - l) else sourceOf p * perimOf p - (sideOf p k 0 - l) with hB
  have e : ∀ m : ℤ, put (path p) (src b ((y.primary.limit ω).sources (Encodable.encode a))) k m l = B + m * perimOf p := fun m => by
    rw [← hb, hB]; unfold put; split_ifs <;> rfl
  have f1 : B + ((-⌊B / perimOf p⌋ : ℤ) : ℝ) * perimOf p = Int.fract (B / perimOf p) * perimOf p := by
    rw [Int.fract]; push_cast; field_simp; ring
  obtain ⟨g1, g2⟩ := hG b (-⌊B / perimOf p⌋)
  rw [e] at g1 g2
  refine near_start S.fit hv (S.fine a) k (x := B + ((-⌊B / perimOf p⌋ : ℤ) : ℝ) * perimOf p) (by linarith) (by linarith) (-⌊B / perimOf p⌋) rfl ?_ ?_ (IH _ ?_ ?_ g2)
  all_goals first
    | exact lt_of_le_of_ne (by rw [f1]; exact mul_nonneg (Int.fract_nonneg _) hP.le) g1.symm
    | (rw [f1]; have := mul_lt_mul_of_pos_right (Int.fract_lt_one (B / perimOf p)) hP; rwa [one_mul] at this)

/-- **A place which is not lost lies on a ring.** -/
theorem near_all (S : Calm y ω) (hS : Sourced y ω) (s : Bool) (l : List ℕ) : ∀ x, 0 < x → x < perimOf (nd (surfaceInput y ω) (S48.sideAddress s l)) →
    (∀ t c, ¬ Lost (upPath (y.primary.limit ω) s l) (upSrc (y.primary.limit ω) s l) t c l.length x) →
    Near y ω (fun j => RimAt y ω j (S48.sideAddress s l)) (roof (surfaceInput y ω) (S48.sideAddress s l)) x := by
  induction l using List.reverseRecOn with
  | nil =>
    intro x h0 h1 _
    have hc : S48.sideAddress s [] = [] ∨ P2176.Mark (surfaceInput y ω) (S48.sideAddress s []) := by
      cases s
      · exact .inl rfl
      · exact .inr (.inl rfl)
    rw [roof_self hc]; exact near_rim hc h0 h1
  | append_singleton l i ih =>
    intro x h0 h1 hN
    rw [side_concat] at h1 ⊢
    set a := S48.sideAddress s l with ha
    by_cases hc : P2176.Mark (surfaceInput y ω) (kid a i)
    · rw [roof_self (.inr hc)]; exact near_rim (.inr hc) h0 h1
    have hs : ¬ P1823.SignAt (surfaceInput y ω).1 (kid a i) := fun h => hc (.inr h)
    have hs' : (nd (surfaceInput y ω) (kid a i)).2.1 = false := by
      unfold P1823.SignAt at hs; rw [S.ready.facts.tree.node (kid a i)] at hs
      exact Bool.not_eq_true _ ▸ hs
    rw [roof_kid hs]
    obtain ⟨k, τ, hb⟩ := born_ex S a i
    have hb' := hb
    obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb'
    cases Option.some.inj ((S.ready.facts.node_at a).symm.trans b1)
    cases Option.some.inj ((S.ready.facts.node_at _).symm.trans b2)
    rw [hs'] at b6
    simp only [Bool.false_eq_true, ite_false] at b6
    set p := nd (surfaceInput y ω) a with hp
    set P₀ := perimOf (nd (surfaceInput y ω) (kid a i)) with hP₀
    have nb := P143.leftNeBot b4
    have hL : Function.leftLim (side (path p) k).val τ = sideOf p k τ + P₀ := leftLim_eq_of_tendsto b6
    have pos : 0 < sideOf p k τ := S.ready.pos a k τ b5
    have hJ : J (side (path p) k).val τ := by
      unfold J; rw [hL]; change sideOf p k τ + P₀ ≠ sideOf p k τ; linarith
    have hlev : lev (path p) k τ x = if k = 0 then sideOf p k τ + P₀ - x else sideOf p k τ + x := by
      unfold lev; rw [hL]; rfl
    have l0 : 0 < lev (path p) k τ x := by rw [hlev]; split_ifs <;> linarith
    -- what is not lost
    have key : ∀ (r : ℝ≥0) (m : ℤ) (β : Bool) t c, ¬ ((0 < tot (path p) r ∧ P143.Val (side (path p) k).val r (lev (path p) k τ x)) ∨
        put (path p) (src β ((y.primary.limit ω).sources (Encodable.encode a))) k m (lev (path p) k τ x) = 0 ∨
        Lost (upPath (y.primary.limit ω) s l) (upSrc (y.primary.limit ω) s l) t c l.length (put (path p) (src β ((y.primary.limit ω).sources (Encodable.encode a))) k m (lev (path p) k τ x))) := by
      intro r m β t c h
      refine hN (Function.update t l.length (τ, r)) (Function.update c l.length (k, m, β)) ?_
      rw [List.length_append, List.length_singleton]
      unfold Lost
      have e1 : upPath (y.primary.limit ω) s (l ++ [i]) l.length = path p := by
        unfold upPath; rw [List.take_left' rfl]; rfl
      have e2 : upSrc (y.primary.limit ω) s (l ++ [i]) l.length = (y.primary.limit ω).sources (Encodable.encode a) := by
        unfold upSrc; rw [List.take_left' rfl]
      simp only [Function.update_self, e1, e2]
      refine ⟨hJ, h.imp_right fun h => h.imp_right (lost_congr l.length (fun j hj => ⟨?_, ?_, ?_, ?_⟩) _)⟩
      · unfold upPath; rw [List.take_append_of_le_length hj.le]
      · unfold upSrc; rw [List.take_append_of_le_length hj.le]
      · rw [Function.update_of_ne hj.ne]
      · rw [Function.update_of_ne hj.ne]
    refine near_mother S hb hs' h0 h1 hlev fun s' f h2 h3 h4 => ?_
    have hs1 : (s' : ℝ≥0∞) < lifeOf p := lt_trans (ENNReal.coe_lt_coe.2 h2) b5
    refine near_level S hS ih k l0 (fun β m => ⟨fun h => key 0 m β (fun _ => 0) (fun _ => (0, 0, false)) (.inr (.inl h)), fun t c h => key 0 m β t c (.inr (.inr h))⟩) hs1 h3 h4 fun r hr h => ?_
    have hr1 : (r : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast hr) hs1
    exact key r 0 false (fun _ => 0) (fun _ => (0, 0, false)) (.inl ⟨add_pos (S.ready.pos a 0 r hr1) (S.ready.pos a 1 r hr1), h⟩)

end CriticalFK.P2262
