import CriticalFK.P1785Shape

/-! P1785: a recognized root stays recognized when the units are changed and the transmitted labels are numbered
inside the entry. (The lemmas on labels and units are those of `P1786Rules`, repeated here for the root only.) -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1785
open I01 P559 P1291
open P1294 (FirstLabel NearWindow windowTree)

/-! ### Labels -/

theorem relabel_eq {α : Type} {s : ℕ → Option ℕ} {l : ℕ → Unit ⊕ α} {k : ℕ} {x : α} :
    relabel s l k = .inr x ↔ ∃ j, s k = some j ∧ l j = .inr x := by
  unfold relabel
  cases s k <;> simp

theorem transmitted_lt {f : ℕ → Unit ⊕ ℝ} {k l i j : ℕ} (hi : transmitted f k = some i) (hj : transmitted f l = some j) :
    k < l ↔ i < j := by
  rw [P599.transmitted_eq_some] at hi hj
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have := P599.isNumber_lt hj.1 h1
      rw [hi.2, hj.2] at this; omega
    · subst h1; have := hi.2.symm.trans hj.2; omega
  · intro h
    have := P599.isNumber_lt hi.1 h
    rwa [hi.2, hj.2] at this

theorem transmitted_covers (f : ℕ → Unit ⊕ ℝ) {j : ℕ} {ρ : ℝ} (h : f j = .inr ρ) (h1 : ρ < 1) :
    ∃ k, transmitted f k = some j :=
  ⟨_, (P599.transmitted_eq_some f _ j).2 ⟨by simp [h, onRim, h1], rfl⟩⟩

theorem firstLabel_relabel {f : ℕ → Unit ⊕ ℝ} {k : ℕ} {r : ℝ} :
    FirstLabel (relabel (transmitted f) f) k r ↔ ∃ j, transmitted f k = some j ∧ FirstLabel f j r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨j, hj, hl⟩ := relabel_eq.1 h1
    refine ⟨j, hj, hl, h2, h3, fun i hi x hx hin => ?_⟩
    obtain ⟨k', hk'⟩ := transmitted_covers f hx hin.2
    exact h4 k' ((transmitted_lt hk' hj).2 hi) x (relabel_eq.2 ⟨i, hk', hx⟩) hin
  · rintro ⟨j, hj, hl, h2, h3, h4⟩
    refine ⟨relabel_eq.2 ⟨j, hj, hl⟩, h2, h3, fun k' hk' x hx => ?_⟩
    obtain ⟨i, hi, hix⟩ := relabel_eq.1 hx
    exact h4 i ((transmitted_lt hi hj).1 hk') x hix

theorem first_normal {e : EntryMode} (he : e.1 = false) (r : ℝ) :
    (∃ k, FirstLabel (normalMode e).2.2.1 k r) ↔ ∃ j, FirstLabel e.2.2.1 j r := by
  have : (normalMode e).2.2.1 = relabel (transmitted e.2.2.1) e.2.2.1 := by
    unfold normalMode; rw [ite_eq_right (by simp [he])]
  rw [this]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, -, h⟩ := firstLabel_relabel.1 hk
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    obtain ⟨k, hk⟩ := transmitted_covers _ h.1 h.2.2.1
    exact ⟨k, firstLabel_relabel.2 ⟨j, hk, h⟩⟩

theorem normal_flag (e : EntryMode) : (normalMode e).1 = e.1 := by unfold normalMode; split_ifs <;> rfl
theorem normal_signs (e : EntryMode) : (normalMode e).2.1 = e.2.1 := by unfold normalMode; split_ifs <;> rfl

/-! ### Units -/

theorem lt_div {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (T : ℝ≥0∞) :
    (t : ℝ≥0∞) < T / ENNReal.ofReal r ↔ ((Real.toNNReal r * t : ℝ≥0) : ℝ≥0∞) < T := by
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by simpa using hr)) (.inl ENNReal.ofReal_ne_top),
    ENNReal.coe_mul, mul_comm]
  rfl

theorem le_div {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (T : ℝ≥0∞) :
    T / ENNReal.ofReal r ≤ (t : ℝ≥0∞) ↔ T ≤ ((Real.toNNReal r * t : ℝ≥0) : ℝ≥0∞) := by
  rw [← not_lt, ← not_lt, lt_div hr]

theorem rootPath_convert {r : ℝ} (hr : 0 < r) (Q : S12.PrimaryInput) (t : ℝ≥0) :
    rootPath (convertTree r Q) t = r⁻¹ • rootPath Q (Real.toNNReal r * t) := by
  unfold rootPath convertTree
  cases Q [] with
  | inl u => ext i; fin_cases i <;> simp [stepWordPath, GMCTilings.stepPath, F05.peelingTime]
  | inr v => exact P597.convertPath_apply r hr _ t

theorem rootDuration_convert (r : ℝ) (Q : S12.PrimaryInput) :
    rootDuration (convertTree r Q) = rootDuration Q / ENNReal.ofReal r := by
  unfold rootDuration convertTree
  cases Q [] with
  | inl u => simp
  | inr v => rfl

theorem per_convert (r : ℝ) (u : BlockPayload) (i : ℕ) : per (convertPayload r u) i = r⁻¹ * per u i := by
  show (if 3 = 2 ∨ 3 = 3 then (u.1 i).2.2.1 3 / r else (u.1 i).2.2.1 3) = _
  rw [ite_eq_left (.inr rfl), div_eq_inv_mul]; rfl

theorem normal_path (e : EntryMode) (T : S12.PrimaryInput) : rootPath (normalTree e T) = rootPath T := by
  unfold rootPath normalTree
  cases T [] with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_duration (e : EntryMode) (T : S12.PrimaryInput) : rootDuration (normalTree e T) = rootDuration T := by
  unfold rootDuration normalTree
  cases T [] with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

variable {t : Bool} {i : ℕ} {u : BlockPayload} {e : EntryMode} {T : S12.PrimaryInput} {r p : ℝ}

theorem Live.convert (hr : 0 < r) (h : Live i u T p) :
    Live i (convertPayload r u) (convertTree r (normalTree e T)) p := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have path (q : ℝ≥0) : rootPath (convertTree r (normalTree e T)) q = r⁻¹ • rootPath T (Real.toNNReal r * q) := by
    rw [rootPath_convert hr, normal_path]
  have dur : rootDuration (convertTree r (normalTree e T)) = rootDuration T / ENNReal.ofReal r := by
    rw [rootDuration_convert, normal_duration]
  refine ⟨?_, fun q hq => ?_, fun ε hε => ?_, fun q hq => ?_⟩
  · rw [path, mul_zero, h.start, per_convert, smul_smul]
  · rw [dur, lt_div hr] at hq
    obtain ⟨δ, hδ, hb⟩ := h.up _ hq
    refine ⟨r⁻¹ * δ, mul_pos hi hδ, fun s hs a => ?_⟩
    rw [path]
    exact mul_le_mul_of_nonneg_left (hb _ (mul_le_mul_right hs _) a) hi.le
  · obtain ⟨δ, hδ, hb⟩ := h.low (r * ε) (mul_pos hr hε)
    refine ⟨(Real.toNNReal r)⁻¹ * δ, by positivity, fun q hq a => ?_⟩
    rw [dur, le_div hr, mul_add, mul_inv_cancel_left₀ hρ.ne'] at hq
    rw [path, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hi, inv_mul_le_iff₀ hr]
    exact hb _ hq a
  · rw [dur, lt_div hr] at hq
    obtain ⟨δ, hδ, hb⟩ := h.share _ hq
    refine ⟨δ, hδ, fun l l' h1 h2 h3 h4 s hs => ?_⟩
    have := hb l l' h1 h2 h3 h4 (Real.toNNReal r * s) (mul_le_mul_right hs _)
    change rootPath (convertTree r (windowTree u i l l')) s - rootPath (convertTree r (windowTree u i l l')) 0 = _
    rw [rootPath_convert hr, rootPath_convert hr, path, path, mul_zero, ← smul_sub, ← smul_sub, this]

theorem Old.convert (hr : 0 < r) (he : e.1 = false) (h : Old t i u e T) :
    Old t i (convertPayload r u) (normalMode e) (convertTree r (normalTree e T)) := by
  obtain ⟨⟨v, hv, a1, a2, a3, a4⟩, hc⟩ := h
  have hi : r⁻¹ ≠ 0 := (inv_pos.2 hr).ne'
  have path (q : ℝ≥0) : rootPath (convertTree r (normalTree e T)) q = r⁻¹ • rootPath T (Real.toNNReal r * q) := by
    rw [rootPath_convert hr, normal_path]
  have dur : rootDuration (convertTree r (normalTree e T)) = rootDuration T / ENNReal.ofReal r := by
    rw [rootDuration_convert, normal_duration]
  refine ⟨⟨convertNode r (relabelNode (transmitted e.2.2.1) v), ?_, a1, ?_, a3, ?_⟩, ?_⟩
  · have : normalTree e T [] = .inr (relabelNode (transmitted e.2.2.1) v) := by
      unfold normalTree
      rw [hv]
      refine ite_eq_left ⟨he, fun k _ => ?_⟩
      rw [List.take_nil, hv]; exact a3
    unfold convertTree; rw [this]; rfl
  · refine a2.trans ?_
    unfold signs; rw [normal_signs]
  · have : (normalMode e).2.2 = (relabel (transmitted e.2.2.1) e.2.2.1, relabelPairs (transmitted e.2.2.1) e.2.2.2) := by
      unfold normalMode; rw [ite_eq_right (by simp [he])]
    rw [this]
    exact Prod.ext (congrArg (relabel _) (congrArg Prod.fst a4)) (congrArg (relabelPairs _) (congrArg Prod.snd a4))
  · rcases hc with ⟨n, d, p⟩ | ⟨z, d, p⟩ | ⟨z, j, p, f, L⟩
    · refine .inl ⟨?_, by rw [dur, d, ENNReal.zero_div], fun q => by rw [path, p, per_convert, smul_smul]⟩
      rintro ⟨k, p, hk⟩
      obtain ⟨j, hj⟩ := (first_normal he p).1 ⟨k, hk⟩
      exact n ⟨j, p, hj⟩
    · exact .inr (.inl ⟨by rw [per_convert, z, mul_zero], by rw [dur, d, ENNReal.zero_div], fun q => by rw [path, p, smul_zero]⟩)
    · obtain ⟨k, hk⟩ := (first_normal he p).2 ⟨j, f⟩
      exact .inr (.inr ⟨by rw [per_convert]; exact mul_ne_zero hi z, k, p, hk, L.convert hr⟩)

theorem New.convert (he : e.1 = true) (h : New i u e T) :
    New i (convertPayload r u) (normalMode e) (convertTree r (normalTree e T)) := by
  have hT : normalTree e T [] = T [] := by
    unfold normalTree
    cases T [] with
    | inl u => rfl
    | inr v => exact ite_eq_right fun h => by rw [he] at h; exact absurd h.1 (by simp)
  let g : Unit ⊕ (ℕ × ℝ × ℝ≥0∞ × S12.SidePath × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) → _ :=
    Sum.map (id : Unit → Unit) fun v => (v.1, v.2.1, v.2.2.1 / ENNReal.ofReal r, convertPath r v.2.2.2.1, v.2.2.2.2)
  have hg (x : Unit ⊕ S12.PrimaryNode) : core (x.map id (convertNode r)) = g (core x) := by cases x <;> rfl
  refine ⟨?_, fun v hv => ?_⟩
  · show core ((normalTree e T []).map id (convertNode r)) = core ((payloadTree u i 0 []).map id (convertNode r))
    rw [hT, hg, hg, h.1]
  · change (normalTree e T []).map id (convertNode r) = .inr v at hv
    rw [hT] at hv
    cases hw : T [] with
    | inl x => rw [hw] at hv; cases hv
    | inr w =>
      rw [hw] at hv
      obtain rfl := Sum.inr.inj hv
      rw [normal_signs]
      exact h.2 w hw

/-- **Units and numbering do not matter.** -/
theorem Rec.convert (hr : 0 < r) (h : Rec t i u e T) :
    Rec t i (convertPayload r u) (normalMode e) (convertTree r (normalTree e T)) :=
  ⟨fun he => (h.1 (normal_flag e ▸ he)).convert (normal_flag e ▸ he),
    fun he => (h.2 (normal_flag e ▸ he)).convert hr (normal_flag e ▸ he)⟩

end CriticalFK.P1785
