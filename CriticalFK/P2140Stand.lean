import CriticalFK.P2140Near
import CriticalFK.P1471Sweep
import CriticalFK.P2144Two
import CriticalFK.P2143Entry

/-! P2140: which callers below an entry belong to a family. An entry which continues a list is a caller of the tree, whole (`node_family`) or stopped
before the end of its route (`stop_family`); and the steps of its route are balanced. The nodes of the finite cuts converge (`flow_at`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2140
open I01 S08 S48 P1153 P1159 P560 P1696
open P1291 (stopped)
open P1879 (Fam lim Neat Long Stops)
open P1471 (Line Rope)

/-- **Nodes of the finite cuts.** -/
theorem flow_at {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : MosaicMarks} {C : ChartCut c} (hP : Tendsto P atTop atTop)
    (hC : Tendsto (fun j => finiteChartCut c (x j) (P j) m) atTop (𝓝 C)) {b : Option (Fin c.blocks)} {i : ℕ} {a : S12.Address} {w}
    (hw : C.2.2 b i a = .inr w) :
    Flow x P (fun j => (cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a) (Encodable.encode a) w := by
  have hc : Continuous fun A : ChartCut c => A.2.2 b i a := by fun_prop
  have h1 := (hc.tendsto _).comp hC
  simp only [hw] at h1
  have e : ∀ j, (finiteChartCut c (x j) (P j) m).2.2 b i a = match (cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a with
      | none => .inl ()
      | some d => .inr (callerNode (x j).2.1 d (Encodable.encode a) (P j) (pairAreaUnit (P j))) := fun j => by
    simp only [finiteChartCut]
    cases cutEntry c (x j) (P j) m b i with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.getD_some, Option.bind_some, callerTree]
      cases descendCaller (x j).2.1 d a <;> rfl
  have h2 : ∀ᶠ j in atTop, ∃ d, (cutEntry c (x j) (P j) m b i).bind (fun d => descendCaller (x j).2.1 d a) = some d := by
    filter_upwards [h1 (isOpen_range_inr.mem_nhds ⟨w, rfl⟩)] with j ⟨u, hu⟩
    simp only [Function.comp, e] at hu
    cases hd : (cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a with
    | none => rw [hd] at hu; cases hu
    | some d => exact ⟨d, rfl⟩
  refine ⟨hP, h2, (IsOpenEmbedding.inr.toIsEmbedding.tendsto_nhds_iff).2 (h1.congr' ?_)⟩
  filter_upwards [h2] with j ⟨d, hd⟩
  simp only [Function.comp, e, hd, Option.map_some, Option.getD_some]

/-- The caller which enters a terminal: fresh and whole, or stopped. -/
theorem entry_cases {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {n t} {d}
    (hd : terminalEntry x (readMosaicPiece x P q m i (.terminal n t)) = some d) :
    ∃ c z, mosaicCaller x n = some c ∧ mosaicState x n (requestStep x P q m n t) = some z ∧ ((d = c ∧ c.fresh = true) ∨ d = stopped (x := x.2.1) c z) := by
  unfold terminalEntry at hd
  obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc'' : mosaicCaller x (readMosaicPiece x P q m i (.terminal n t)).request.address = some c' := hc'
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
  refine ⟨c', z, hc', hz, ?_⟩
  split_ifs at hd with h3
  · exact .inl ⟨(Option.some.inj hd).symm, h3.2⟩
  · right
    rw [ite_eq_right (by
      rintro ⟨q1, q2⟩
      exact h3 ⟨q1, by simpa [hc''] using q2⟩)] at hD
    subst hD
    exact (Option.some.inj hd).symm

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

/-- **The entry of a terminal**: fresh, or a stopped caller. -/
theorem term_stop (K : Line c P x t H m) {b : Option (Fin c.blocks)} {i : ℕ} (hb : TermIndex c b i) :
    ∃ (l : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (θ : ℝ≥0), t l = .inr v ∧ P1374.End (seqData P x t H) () l v f θ ∧
      (θ : ℝ) < (life v).toReal ∧
      ∀ᶠ j in atTop, ∃ d ca z, cutEntry c (x j) (P j) m b i = some d ∧ finiteCaller (x j) l = some ca ∧
        P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z ∧ ((d = ca ∧ ca.fresh = true) ∨ d = stopped (x := (x j).2.1) ca z) := by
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
  refine ⟨l, v, f, θ, hv, hE, (P1160.end_life g hv hf hE hst).lt_of_ne hne, ?_⟩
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
  obtain ⟨ca', z', h3, h4, h5⟩ := entry_cases hd
  cases hc.symm.trans h3
  cases hz.symm.trans h4
  rw [h1] at h4
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at h4
  exact ⟨d, ca, z, (hread _ _ _).1.trans hd, h2.symm.trans hc, h4, h5⟩
end

/-! ### Families -/

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What is used of the callers G j: they belong to a family, and their steps are balanced. -/
structure Kindred (p : PrimaryData Ω) (ω : Ω) (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) : Prop where
  fam : ∃ s b E, Fam p ω s b E ∧ ∀ᶠ j in atTop, ∀ c, G j = some c → E j c

/-- The steps of the callers G j are balanced. -/
def Even (p : PrimaryData Ω) (ω : Ω) (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ e ∈ callerTrace (p.finite j ω).2.1 c, ∀ side runs,
      e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * p.scale j

variable {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))}

theorem even_node (hS : Seq p.scale (fun j => p.finite j ω) (p.limit ω).tree) {A : S12.Address} (h : ∀ᶠ j in atTop, G j = finiteCaller (p.finite j ω) A) :
    Even p ω G := fun ε hε => by
  filter_upwards [h, hS.ring A ε hε] with j h1 h2 c hc e he
  refine h2 e ?_
  rw [requestTrace, ← h1, hc]; exact he

/-- **Whole callers of the tree** which continue a list. -/
theorem node_family (T : P1697.Typ p ω) (hN : ∀ s, Neat (lim p ω s)) {A : S12.Address} (h : ∀ᶠ j in atTop, G j = finiteCaller (p.finite j ω) A)
    (hf : ∃ᶠ j in atTop, ∃ c, G j = some c ∧ c.fresh = false) : Kindred p ω G := by
  obtain ⟨s, a, rfl⟩ := P1691.exists_side A
  obtain ⟨b, hb⟩ := P2144.exists_born T s a
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨j, ⟨c, h1, h2⟩, h3, h4⟩ := (hf.and_eventually (h.and (P1879.fresh_ev T s a))).exists
    exact hb.root ((h4 c (h3.symm.trans h1)).1 h2)
  exact ⟨s, b, _, P1879.fam_node T (hN s) hb hne, h.mono fun j hj c hc => hj.symm.trans hc⟩

/-- Steps of a stopped caller are steps of the whole caller. -/
theorem stopped_sub {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : P656.CallerValid c) {l : ℕ} {z}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : ∀ e ∈ callerTrace x (stopped (x := x) c z), e ∈ callerTrace x c := fun e he => by
  cases ht : (stopped (x := x) c z).target x with
  | none => unfold callerTrace at he; rw [ht] at he; cases he
  | some t => rw [(P1291.stopped_trace hc hz ht).1] at he; exact List.mem_of_mem_drop he

/-- **Stopped callers** are a family. -/
theorem stop_family (T : P1697.Typ p ω) (hN : ∀ s, Neat (lim p ω s)) (HH : P1878.Hold p ω)
    (hS : Seq p.scale (fun j => p.finite j ω) (p.limit ω).tree) {M : ℕ} {Hp : ∀ j, Placement (p.finite (j + M) ω)}
    (g : P1374.Base (seqData (fun j => p.scale (j + M)) (fun j => p.finite (j + M) ω) (p.limit ω).tree Hp) ()) {l : S12.Address} {v f} {θ : ℝ≥0}
    (hv : (p.limit ω).tree l = .inr v) (hE : P1374.End (seqData (fun j => p.scale (j + M)) (fun j => p.finite (j + M) ω) (p.limit ω).tree Hp) () l v f θ)
    (hθ : (θ : ℝ) < (life v).toReal)
    (h : ∀ᶠ j in atTop, ∀ d, G (j + M) = some d → ∃ ca z, finiteCaller (p.finite (j + M) ω) l = some ca ∧
        P872.before (P872.start (p.finite (j + M) ω).2.1 ca) (callerTrace (p.finite (j + M) ω).2.1 ca) (f j) = some z ∧ d = stopped (x := (p.finite (j + M) ω).2.1) ca z) :
    Kindred p ω G ∧ Even p ω G := by
  obtain ⟨s, a, rfl⟩ := P1691.exists_side l
  obtain ⟨b, hb⟩ := P2144.exists_born T s a
  obtain ⟨u, h1, h2⟩ := exists_between hθ
  set S : ℕ → ℕ := fun j => f (j - M) with hSd
  have eS : ∀ j, S (j + M) = f j := fun j => by simp [hSd]
  have hL : Long p ω (sideAddress s a) S := by
    refine P2144.long_early T HH hv h2 ((P1471.shift_ev (Q := fun j => (S j : ℝ) ≤ u * F05.peelingTime (p.scale j)) M).1 ?_)
    have h3 := P1374.End.tendsto g hv hE
    filter_upwards [h3.eventually_lt_const h1, (P1471.shift_ev (Q := fun j => 1 < p.scale j) M).2 (T.base.scale.eventually_gt_atTop 1)] with j h4 hP
    rw [eS]
    exact ((div_lt_iff₀ (P163.clock_pos hP)).1 h4).le
  have h : ∀ᶠ j in atTop, ∀ d, G j = some d → Stops p ω (sideAddress s a) S j d := by
    refine (P1471.shift_ev (Q := fun j => ∀ d, G j = some d → Stops p ω (sideAddress s a) S j d) M).1 (h.mono fun j hj d hd => ?_)
    obtain ⟨ca, z, q1, q2, q3⟩ := hj d hd
    exact ⟨ca, z, q1, by rw [eS]; exact q2, q3⟩
  refine ⟨⟨s, b, _, P1879.fam_stop T (hN s) hb hL, h⟩, fun ε hε => ?_⟩
  filter_upwards [h, hS.ring (sideAddress s a) ε hε] with j j1 j2 c hc e he
  obtain ⟨ca, z, q1, q2, rfl⟩ := j1 c hc
  refine j2 e ?_
  rw [requestTrace, q1]
  exact stopped_sub (P964.finite_valid q1) q2 e he

/-- **Entries which continue a list.** -/
theorem entry_family (T : P1697.Typ p ω) (hN : ∀ s, Neat (lim p ω s)) (HH : P1878.Hold p ω)
    (hS : Seq p.scale (fun j => p.finite j ω) (p.limit ω).tree) (hH : ∀ j, Nonempty (Placement (p.finite j ω))) {c : FiniteChartCode} {m : MosaicMarks}
    (hR : Rope c p.scale (fun j => p.finite j ω) (p.limit ω).tree m) {b : Option (Fin c.blocks)} {i : ℕ}
    (h0 : ∀ᶠ j in atTop, ∃ d, cutEntry c (p.finite j ω) (p.scale j) m b i = some d ∧ d.fresh = false) :
    Kindred p ω (fun j => cutEntry c (p.finite j ω) (p.scale j) m b i) ∧ Even p ω fun j => cutEntry c (p.finite j ω) (p.scale j) m b i := by
  obtain ⟨M, hM⟩ := hR.line
  have K := hM fun j => (hH _).some
  by_cases hb : TermIndex c b i
  · obtain ⟨l, v, f, θ, hv, hE, hθ, hs⟩ := term_stop K hb
    refine stop_family T hN HH hS K.good.base hv hE hθ ?_
    filter_upwards [hs, (P1471.shift_ev (Q := fun j => ∃ d, cutEntry c (p.finite j ω) (p.scale j) m b i = some d ∧ d.fresh = false) M).2 h0]
      with j ⟨d, ca, z, q1, q2, q3, q4⟩ ⟨d', q5, q6⟩ d'' hd
    cases q1.symm.trans q5
    cases q1.symm.trans hd
    rcases q4 with ⟨rfl, q4⟩ | q4
    · rw [q6] at q4; cases q4
    · exact ⟨ca, z, q2, q3, q4⟩
  · rcases P1471.sweep_stand K hb with h | ⟨l, h⟩
    · have h := (P1471.shift_ev (Q := fun j => cutEntry c (p.finite j ω) (p.scale j) m b i = none) M).1 h
      obtain ⟨j, ⟨d, h1, -⟩, h2⟩ := (h0.and h).exists
      rw [h1] at h2; cases h2
    · have h := (P1471.shift_ev (Q := fun j => cutEntry c (p.finite j ω) (p.scale j) m b i = finiteCaller (p.finite j ω) l) M).1 h
      exact ⟨node_family T hN h (h0.frequently), even_node hS h⟩
end

end CriticalFK.P2140
