import CriticalFK.P491Flags

/-! Tolerance monotonicity, including the recorded-perimeter clause. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma jump_mono {ε ε' : ℝ} (h : ε ≤ ε') {k : ℕ} {b : S08.SideLengths}
    {w : List F14.Step} {i : ℕ} {v : S07.CornerPath} {t : ℝ≥0} {a : S07.Side}
    (hn : JumpNear ε k b w i v t a) : JumpNear ε' k b w i v t a := by
  obtain ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hn
  refine ⟨s, c, h1, h2, h3, h4, h5.trans_le h, h6.trans_le h, h7.trans_le h, h8.trans_le h, ?_⟩
  cases s with
  | bridge => trivial
  | face a r => exact fun ⟨i, hi, h10⟩ => h9 ⟨i, hi, h.trans_lt h10⟩

lemma path_mono {ε ε' : ℝ} (h : ε ≤ ε') {k : ℕ} {b : S08.SideLengths}
    {w : List F14.Step} {v : S07.CornerPath} (H : PathNear ε k b w v) : PathNear ε' k b w v := by
  obtain ⟨t, h1, h2, h3, l, h4⟩ := H
  exact ⟨t, h1, h2.trans_le h, h3.trans_le h, l, fun s hs =>
    ⟨(h4 s hs).1.trans_le h, (h4 s hs).2.trans_le h⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

lemma tree_mono {ε ε' : ℝ} (h : ε ≤ ε') : ∀ d x cell ω view,
    TreeNear T ε d x cell ω view → TreeNear T ε' d x cell ω view
  | 0, x, cell, ω, view, H =>
    ⟨H.1.trans_le h, fun a z hz => (H.2 a z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩
  | d + 1, x, cell, ω, view, H => by
    obtain ⟨⟨h1, h2⟩, b, w, l, h3, h4, m, h5, h6, h7, h8⟩ := H
    refine ⟨⟨h1.trans_le h, fun a z hz => (h2 a z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩,
      b, w, l, h3, path_mono h h4, ?_⟩
    let g : {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε' ≤ c.perimeter} →
        {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter} :=
      fun n => ⟨n.1, n.2.imp fun c hc => ⟨hc.1, h.trans hc.2⟩⟩
    refine ⟨fun n => m (g n), fun n n' hn => Subtype.ext (by
        have hh := congrArg Subtype.val (h5 hn); exact hh),
      fun n c hc => ?_, fun i p hp hi => ?_, fun n => ?_⟩
    · obtain ⟨a, ha, hn⟩ := h6 (g n) c hc
      exact ⟨a, ha, jump_mono h hn⟩
    · by_cases hex : ∃ n, m n = i
      · obtain ⟨n, hn⟩ := hex
        obtain ⟨c, hc, hce⟩ := n.property
        have hlt : c.perimeter < ε' := by
          by_contra hle
          exact hi ⟨n.1, c, hc, not_lt.1 hle⟩ hn
        obtain ⟨p', hp', hr, _⟩ := h8 n
        rw [hn, hp] at hp'
        obtain rfl := Option.some.inj hp'
        have hh := (abs_lt.1 (hr c hc)).2
        linarith
      · push Not at hex
        exact (h7 i p hp hex).trans_le (by linarith)
    · obtain ⟨p, hp, hr, H⟩ := h8 (g n)
      exact ⟨p, hp, fun c hc => (hr c hc).trans_le h, tree_mono h d _ _ _ _ H⟩

lemma tree_large_finite {ε : ℝ} {d : ℕ} {x : FDisk} {cell} {ω : Ω} {view}
    (h : TreeNear T ε (d + 1) x cell ω view) :
    {n | ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter}.Finite := by
  obtain ⟨_, b, w, l, _, _, m, hm, _, _, hc⟩ := h
  let f : {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter} → Fin l.length :=
    fun n => ⟨m n, by obtain ⟨p, hp, _⟩ := hc n; exact (List.getElem?_eq_some_iff.1 hp).1⟩
  have : Finite {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter} :=
    Finite.of_injective f (fun n n' h => hm (congrArg Fin.val h))
  exact Set.finite_coe_iff.mp this

end CriticalFK.P491
