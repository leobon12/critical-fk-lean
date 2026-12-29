import CriticalFK.P1697Labels

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1159 P1163 P560 P594

theorem same_of_mod {r r' A T : ℝ} (hT : 0 < T) (h0 : 0 < r) (h1 : r < 1) (h0' : 0 < r') (h1' : r' < 1)
    (h : ∃ z : ℤ, r * T - A = z * T) (h' : ∃ z : ℤ, r' * T - A = z * T) : r = r' := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  have h2 : r - r' = ((z - z' : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ hT.ne' (by linarith)
  have h3 : z - z' = 0 := by
    have h4 : ((z - z' : ℤ) : ℝ) < 1 := by linarith
    have h5 : (-1 : ℝ) < ((z - z' : ℤ) : ℝ) := by linarith
    have h4 : z - z' < 1 := by exact_mod_cast h4
    have h5 : -1 < z - z' := by exact_mod_cast h5
    omega
  rw [h3] at h2
  push_cast at h2
  linarith

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- The number N of the target is the label which `LabelFine.target` speaks about. -/
theorem target_label (h : Run c P x m t C) (hA : Aimed t) {e a : S12.Address} {v} (hv : t a = .inr v)
    (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) {N : ℕ}
    (hN : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → d.target (x n).2.1 = d.targetAt (x n).2.1 N) :
    (∃ z : ℤ, labelAt t a N * perimOf (t a) - (sourceOf (t a) * perimOf (t a) + leftOf (t a)) = z * perimOf (t a)) ∧ Present t a N ∧
      ∀ j, j ≠ N → (Present t a j ↔ ∃ k, Inherits t (childAddress a k) ∧ Present t (childAddress a k) j) := by
  have hz := target_spot h hf hv (N := N) (by filter_upwards [hf, hN] with n h1 h2 d h3 using h2 d (h1.trans h3))
  have hp : Present t a N := by
    refine lt_of_le_of_ne (label_le h a N) fun h1 => ?_
    obtain ⟨z, hz⟩ := hz
    rw [h1] at hz
    exact hA.aim a (1 - z) (by push_cast; linarith)
  refine ⟨hz, hp, ?_⟩
  have hno : ∀ k, Inherits t (childAddress a k) → ¬ Present t (childAddress a k) N := by
    intro k hI hj
    obtain ⟨H, g, hF⟩ := h.base
    obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step g hF hv k
    have hk : ∀ᶠ n in atTop, ∃ ev d, (requestTrace (x n) a)[I n]? = some ev ∧ finiteCaller (x n) a = some d ∧
      finiteCaller (x n) (childAddress a k) = some (detachedCaller (x n).2.1 d ev) := hk
    obtain ⟨n, ⟨d, d', u, ev, -, k2, -, k4, -, -, -, -, k9, k10, -⟩, h2⟩ := ((kid_label h hf hI hj hk).and hN).exists
    obtain ⟨s, -, hs⟩ := P964.boundary_slot k9
    exact P1337.target_out k2 ((h2 d k2).trans k10) k4 ⟨s, rfl⟩ hs
  obtain ⟨i, h1, -, h3, h4⟩ := h.fine.extra.labels.target a
  have hi : i = N := by
    by_contra hne
    obtain ⟨k, ⟨h5, h6⟩, -⟩ := h4 N (fun h => hne h.symm) hp
    exact hno k h5 h6
  subst hi
  exact fun j hj => ⟨fun h5 => (h4 j hj h5).exists, fun ⟨k, h5, h6⟩ => h.fine.extra.labels.up a k j h5 h6⟩

/-- What the two children numbers k share. -/
theorem child_same {t t' : S12.PrimaryInput} (hT : TreeGood t) (hT' : TreeGood t') {a a' : S12.Address}
    (h : childrenOf (subtree a t) = childrenOf (subtree a' t')) (k : ℕ) :
    (Inherits t (childAddress a k) ↔ Inherits t' (childAddress a' k)) ∧ perimOf (t (childAddress a k)) = perimOf (t' (childAddress a' k)) ∧
      ∀ j, labelAt t (childAddress a k) j = labelAt t' (childAddress a' k) j := by
  have h1 := congrFun h [k]
  simp only [childrenOf, List.cons_ne_nil, ite_false, subtree, ← childAddress_eq] at h1
  obtain ⟨w, hw, -⟩ := hT.node (childAddress a k)
  obtain ⟨w', hw', -⟩ := hT'.node (childAddress a' k)
  rw [hw, hw'] at h1
  have h2 : w.2 = w'.2 := (Prod.mk.inj (Sum.inr.inj h1)).2
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp only [Inherits, sourceOf, hw, hw', Sum.isRight_inr, Sum.elim_inr, h2]
  · simp only [perimOf, hw, hw', Sum.elim_inr, h2]
  · simp only [labelAt, hw, hw', Sum.elim_inr, h2]

/-- **`P560.Gap8` with the two clauses.** -/
theorem Gap8Repaired_of : Gap8Repaired := by
  intro h1 c _ e P x m P' x' m' t t' C f f' W hA hA' hh hw hk
  have h := W.run
  have h' := W.run'
  have hf := W.at_ e W.mem
  have hf' := W.at' e W.mem
  set a := f e
  set a' := f' e
  obtain ⟨v, hv, -⟩ := h.fine.good.node a
  obtain ⟨v', hv', -⟩ := h'.fine.good.node a'
  rcases explored_cases h h1.1 W.mem hf with he | ⟨i, hi⟩
  swap
  · obtain ⟨b, ι, hb, hent⟩ := P1696.term_spot (h.real 0) hi
    rw [start_case h hf hb hent, start_case h' hf' hb hent]
  -- the data which are known
  have hpath : path v = path v' := by
    simpa only [pathOf, subtree, below_nil, hv, hv', rekey, Sum.map_inr, Sum.elim_inr] using hw
  have hsrc : sourceOf (t a) = sourceOf (t' a') := by
    simp only [headOf, subtree, below_nil, hv, hv', rekey, Sum.map_inr, headFun, Sum.inr.injEq, Prod.mk.injEq] at hh
    simp only [hv, hv', sourceOf, Sum.elim_inr]
    exact hh.2.2.2.1
  have hper : perimOf (t a) = perimOf (t' a') := by
    have e1 : perimOf (t a) = path v 0 0 + path v 0 1 := by rw [hv]; rfl
    have e2 : perimOf (t' a') = path v' 0 0 + path v' 0 1 := by rw [hv']; rfl
    rw [e1, e2, hpath]
  have hleft : leftOf (t a) = leftOf (t' a') := by
    have e1 : leftOf (t a) = path v 0 0 := by rw [hv]; rfl
    have e2 : leftOf (t' a') = path v' 0 0 := by rw [hv']; rfl
    rw [e1, e2, hpath]
  have hc := child_same h.fine.good h'.fine.good hk
  have hT := P1693.per_pos h'.fine.good a'
  obtain ⟨N, hN, hN'⟩ := number_ev h h' he
  obtain ⟨t1, t2, t3⟩ := target_label h hA hv hf hN
  obtain ⟨t1', t2', t3'⟩ := target_label h' hA' hv' hf' hN'
  rw [hsrc, hper, hleft] at t1
  have pos := h.fine.extra.labels.pos a
  have pos' := h'.fine.extra.labels.pos a'
  have key : ∀ j, labelAt t a j = labelAt t' a' j := by
    intro j
    by_cases hj : j = N
    · subst hj
      exact same_of_mod hT (pos _ t2) t2 (pos' _ t2') t2' t1 t1'
    by_cases hp : Present t a j
    · obtain ⟨k, hI, hpk⟩ := (t3 j hj).1 hp
      obtain ⟨c1, c2, c3⟩ := hc k
      have hI' := c1.1 hI
      have hpk' : Present t' (childAddress a' k) j := by unfold Present; rw [← c3 j]; exact hpk
      have hp' := (t3' j hj).2 ⟨k, hI', hpk'⟩
      obtain ⟨τ, s1, s2, s3⟩ := child_spot h hf hv hI hpk
      obtain ⟨τ', s1', s2', s3'⟩ := child_spot h' hf' hv' hI' hpk'
      have hτ : τ = τ' := by
        refine h'.fine.good.ties a' v' hv' τ τ' (hpath ▸ s1) ?_
        rw [← hpath, s2, c2, ← s2', hpath]
      subst hτ
      rw [hsrc, hper, hleft, hpath, c2, c3 j] at s3
      exact same_of_mod hT (pos _ hp) hp (pos' _ hp') hp' s3 s3'
    · have hp' : ¬ Present t' a' j := fun hp' => hp ((t3 j hj).2 (by
        obtain ⟨k, hI, hpk⟩ := (t3' j hj).1 hp'
        obtain ⟨c1, -, c3⟩ := hc k
        exact ⟨k, c1.2 hI, by unfold Present; rw [c3 j]; exact hpk⟩))
      rw [le_antisymm (label_le h a j) (not_lt.1 hp), le_antisymm (label_le h' a' j) (not_lt.1 hp')]
  rw [labelsOf_subtree t hv, labelsOf_subtree t' hv', labels_form h hA hv, labels_form h' hA' hv']
  simp only [key]

/-- `P560.Gap8` as soon as fine trees have the two clauses. -/
theorem Gap8_from (hA : ∀ t, P560.Fine t → Aimed t) : CriticalFK.P560.Gap8 :=
  fun h1 c hc e P x m P' x' m' t t' C f f' W h => Gap8Repaired_of h1 c hc e P x m P' x' m' t t' C f f' W (hA t W.run.fine)
    (hA t' W.run'.fine) h.1 h.2.1 h.2.2

/-- **`P560.Gap8`.** -/
theorem Gap8_of : CriticalFK.P560.Gap8 := Gap8_from fun _ h => ⟨h.extra.labels.aim, h.extra.labels.outside⟩

end CriticalFK.P1697
#print axioms CriticalFK.P1697.Gap8_of
#print axioms CriticalFK.P1697.Gap8Repaired_of
#print axioms CriticalFK.P1697.Gap8_from
