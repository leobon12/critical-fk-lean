import CriticalFK.P1471Rope
import CriticalFK.P1694Site

/-! P1471: where the entry of a terminal stands: it is a caller of the tree, stopped at an end of a window before the lifetime; and its children are
children of this caller with fixed numbers. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

theorem child_get (x : PalmSample) {a : S12.Address} {ca} (h : finiteCaller x a = some ca) (n : ℕ) :
    finiteCaller x (P873.child a n) = (callerChildren x.2.1 ca)[n]? := by rw [P873.finiteCaller_child, h]; rfl

/-- **The entry of a terminal.** -/
theorem term_stand (K : Line c P x t H m) {b : Option (Fin c.blocks)} {i : ℕ} (hb : TermIndex c b i) :
    ∃ (l : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (θ : ℝ≥0), t l = .inr v ∧ P1374.End (seqData P x t H) () l v f θ ∧
      (θ : ℝ) < (life v).toReal ∧
      (∀ᶠ j in atTop, ∃ d ca z, cutEntry c (x j) (P j) m b i = some d ∧ finiteCaller (x j) l = some ca ∧
        P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z ∧ range d.disk.dart = range z.disk.dart ∧
        d.disk.cell = z.disk.cell) ∧
      ∀ r : ℕ, ∃ n : ℕ, ∀ᶠ j in atTop, ∃ d e, cutEntry c (x j) (P j) m b i = some d ∧ (callerChildren (x j).2.1 d)[r]? = some e ∧
        finiteCaller (x j) (P873.child l n) = some e := by
  obtain ⟨i', n, s, hreq, hread⟩ := P1694.read_both (K.real 0) hb
  have g := K.good.base
  have hV := K.legal.at hreq
  obtain ⟨l, v, hv, hf⟩ := follow_at g (m := fun _ => m) K.real hreq
  have hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) l := hf
  obtain ⟨f, θ, hE, hne, hs⟩ := P1160.end_of g K.vals hv hf K.legal.positive K.off (hV.mono fun j hj => hj.2.2.2.1)
  have hs : ∀ᶠ j in atTop, requestStep (x j) (P j) (reqs c) m n s = f j := hs
  have hst : ∀ᶠ j in atTop, (mosaicState (x j) n (f j)).isSome := by
    filter_upwards [hV, hs] with j h1 h2
    rw [← h2]; exact h1.2.1
  have early : (θ : ℝ) < (life v).toReal := (P1160.end_life g hv hf hE hst).lt_of_ne hne
  have key : ∀ᶠ j in atTop, ∃ d ca z, cutEntry c (x j) (P j) m b i = some d ∧ finiteCaller (x j) l = some ca ∧
        P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z ∧
        ((d = ca ∧ f j = 0) ∨ d = P1291.stopped (x := (x j).2.1) ca z) := by
    filter_upwards [hs, hf] with j h1 h2
    obtain ⟨ca, hc⟩ := caller_at (m := fun _ => m) K.real hreq j
    have hc : mosaicCaller (x j) n = some ca := hc
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (valid_at (m := fun _ => m) K.real hreq j).2.2.1
    have hz : mosaicState (x j) n (requestStep (x j) (P j) (reqs c) m n s) = some z := hz
    obtain ⟨d, hd⟩ : ∃ d, terminalEntry (x j) (piece c (x j) (P j) m i' (.terminal n s)) = some d := by
      have e1 : (piece c (x j) (P j) m i' (.terminal n s)).request.address = n := rfl
      have e3 : (piece c (x j) (P j) m i' (.terminal n s)).after = some z := hz
      unfold terminalEntry MosaicPiece.terminalCell
      simp only [e1, e3, hc, Option.map_some, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨ca', z', h3, h4, h5⟩ := P1665.entry_cases hd
    cases hc.symm.trans h3
    cases hz.symm.trans h4
    rw [h1] at h4 h5
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at h4
    exact ⟨d, ca, z, (hread _ _ _).1.trans hd, h2.symm.trans hc, h4, h5⟩
  refine ⟨l, v, f, θ, hv, hE, early, ?_, fun r => ?_⟩
  · filter_upwards [key] with j ⟨d, ca, z, h1, h2, h3, h4⟩
    refine ⟨d, ca, z, h1, h2, h3, ?_⟩
    have hx : P872.Exact z.disk := by
      have hc := P872.exact_caller _ _ h2
      unfold P872.before at h3
      split_ifs at h3 with h0
      · cases h3; exact hc
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h3
        exact (P872.exact_after hc (List.mem_of_getElem? he')).2
    rcases h4 with ⟨rfl, h0⟩ | rfl
    · rw [h0] at h3
      cases h3
      exact ⟨rfl, rfl⟩
    · exact reroot_same z.disk hx _
  · by_cases hs0 : s = .start
    · have h0 : ∀ᶠ j in atTop, f j = 0 := hs.mono fun j h => by rw [← h, hs0]; rfl
      have hall : ∀ k, Kept x l f k := fun k I _ => h0.mono fun j h => by rw [h]; exact Nat.zero_le _
      have hn : Nat.nth (Kept x l f) r = r := by
        have : Kept x l f = fun _ => True := funext fun k => propext (Iff.intro (fun _ => trivial) (fun _ => hall k))
        rw [this]; exact Nat.nth_true r
      refine ⟨r, ?_⟩
      have h1 := kid_ev K.good hv hE early r
      rw [hn] at h1
      filter_upwards [key, h1, K.good.full (P873.child l r)] with j ⟨d, ca, z, q1, q2, q3, q4⟩ h2 ⟨e, q5, _⟩
      have q5 : finiteCaller (x j) (P873.child l r) = some e := q5
      rcases q4 with ⟨rfl, -⟩ | rfl
      · exact ⟨d, e, q1, (child_get _ q2 r).symm.trans q5, q5⟩
      · obtain ⟨e', h3, h4⟩ := h2 ca z q2 q3
        exact ⟨_, e', q1, h3, h4⟩
    · refine ⟨Nat.nth (Kept x l f) r, ?_⟩
      filter_upwards [key, kid_ev K.good hv hE early r, hs] with j ⟨d, ca, z, q1, q2, q3, q4⟩ h2 h3
      rcases q4 with ⟨-, h0⟩ | rfl
      · have h5 : 0 < requestStep (x j) (P j) (reqs c) m n s := (valid_at (m := fun _ => m) K.real hreq j).2.2.2.2 hs0
        omega
      · obtain ⟨e', h3, h4⟩ := h2 ca z q2 q3
        exact ⟨_, e', q1, h3, h4⟩

end
end CriticalFK.P1471
#print axioms CriticalFK.P1471.term_stand
