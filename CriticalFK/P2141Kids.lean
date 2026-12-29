import CriticalFK.P1471Where
import CriticalFK.P1579

/-! P2141: for large sizes the child with a fixed rank of a caller below an entry of a chart is cut off by a step of its exploration; it is not the
last survivor (which is small). For the entry of a terminal: its caller goes on after the stop, and the steps are the steps of the caller of the tree. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2141
open S08 I01 P1153 P1159 P1163 P560 P1696 P1471

/-- The child number r of d is cut off by a step. -/
def Born {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (r : ℕ) : Prop :=
  ∀ e, (callerChildren x d)[r]? = some e → ∃ ev ∈ callerTrace x d, e = detachedCaller x d ev

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

theorem trace_eq {y : PalmSample} {A : S12.Address} {ca} (hc : finiteCaller y A = some ca) : requestTrace y A = callerTrace y.2.1 ca := by
  simp only [requestTrace, hc, Option.map_some, Option.getD_some]

/-- Callers of the tree. -/
theorem tree_born (K : Good P x t H) (A : S12.Address) (r : ℕ) : ∀ᶠ j in atTop, ∀ ca, finiteCaller (x j) A = some ca → Born (x j).2.1 ca r := by
  obtain ⟨v, hv, -⟩ := K.fine.good.node A
  obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step K.base K.full hv r
  have hI : Cuts x A r I := hI
  filter_upwards [hI] with j ⟨ev, ca', h1, h2, h3⟩ ca hc e he
  cases hc.symm.trans h2
  rw [child_get _ hc, he] at h3
  rw [trace_eq hc] at h1
  exact ⟨ev, List.mem_of_getElem? h1, Option.some.inj h3⟩

/-- The entry of a terminal. -/
theorem term_born (K : Line c P x t H m) (hbit : ∀ j, (x j).2.2.2 = false) {b : Option (Fin c.blocks)} {i : ℕ} (hb : TermIndex c b i) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ d, cutEntry c (x j) (P j) m b i = some d → Born (x j).2.1 d r := by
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
  have hinf := kept_infinite K.good hv hE early
  obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step K.good.base K.good.full hv (Nat.nth (Kept x l f) r)
  have hI : Cuts x l (Nat.nth (Kept x l f) r) I := hI
  have hk : ∀ᶠ j in atTop, f j ≤ I j := Nat.nth_mem_of_infinite hinf r I hI
  filter_upwards [hs, hf, hI, hk, kid_ev K.good hv hE early r, tree_born K.good l r] with j h1 h2 ⟨ev, ca', g1, g2, g3⟩ g4 g5 g6 d hd e he
  obtain ⟨ca, hc⟩ := caller_at (m := fun _ => m) K.real hreq j
  have hc : mosaicCaller (x j) n = some ca := hc
  have hval := (P1291.mosaic_good (hbit j) hc).1
  rw [(hread _ _ _).1] at hd
  obtain ⟨ca₁, z, h3, h4, h5⟩ := P1665.entry_cases hd
  cases hc.symm.trans h3
  rw [h1] at h4 h5
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at h4
  have hcl := h2.symm.trans hc
  cases hcl.symm.trans g2
  rcases h5 with ⟨rfl, -⟩ | rfl
  · exact g6 _ hcl e he
  · obtain ⟨d', q1, q2⟩ := g5 _ z hcl h4
    cases he.symm.trans q1
    rw [q2] at g3
    rw [trace_eq hcl] at g1
    obtain ⟨-, -, q3⟩ := P1579.stopped_all hval h4
    obtain ⟨q4, q5⟩ := q3 (I j - f j) ev (by rw [Nat.add_sub_cancel' g4]; exact g1)
    exact ⟨ev, List.mem_of_getElem? q4, by rw [q5]; exact Option.some.inj g3⟩

/-- **Callers below an entry.** -/
theorem entry_born (K : Line c P x t H m) (hbit : ∀ j, (x j).2.2.2 = false) (b : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ d ca, cutEntry c (x j) (P j) m b i = some d → descendCaller (x j).2.1 d a = some ca → Born (x j).2.1 ca r := by
  by_cases hT : TermIndex c b i
  · cases a with
    | nil =>
      filter_upwards [term_born K hbit hT r] with j hj d ca hd hc
      cases Option.some.inj hc
      exact hj d hd
    | cons r₀ a =>
      obtain ⟨l, -, -, -, -, -, -, -, h5⟩ := term_stand K hT
      obtain ⟨n, hn⟩ := h5 r₀
      filter_upwards [hn, tree_born K.good (P560.below (P873.child l n) a) r] with j ⟨d', e, q1, q2, q3⟩ hj d ca hd hc
      cases hd.symm.trans q1
      simp only [descendCaller, q2, Option.bind_some] at hc
      exact hj ca (by rw [P560.finiteCaller_below, q3]; exact hc)
  · rcases sweep_stand K hT with h | ⟨l, h⟩
    · filter_upwards [h] with j hj d ca hd
      rw [hj] at hd; cases hd
    · filter_upwards [h, tree_born K.good (P560.below l a) r] with j h1 hj d ca hd hc
      exact hj ca (by rw [P560.finiteCaller_below, ← h1, hd]; exact hc)

end
end CriticalFK.P2141
#print axioms CriticalFK.P2141.entry_born
