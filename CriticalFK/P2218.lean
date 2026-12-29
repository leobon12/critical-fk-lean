import CriticalFK.P2218Rim
import CriticalFK.P2217

/-! P2218: **`P2178.Gap2`**, close slots have close edges. Fix c > 0. Callers far down the tree have cells of diameter less than c (`P2178.small`), so their rims have the bound c; `Ctx.rnd_up` brings this bound up to every caller (`rnd_all`),
without a further loss. The sides at any time follow from the rims of the children by `Ctx.side_pair`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178 P143
open P1798 (sg state_ex state_next)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- From families along filters to one bound for all pairs. -/
theorem even_of (hs : Tendsto y.primary.scale atTop atTop) {S : ℕ → ℕ → ℕ → Prop} (h : ∀ c : ℝ, 0 < c → ∀ U : Filter ℕ, U ≤ atTop → ∀ n m ℓ ℓ' : ℕ → ℕ, (∀ᶠ j in U, S j (n j) (ℓ j)) → (∀ᶠ j in U, S j (m j) (ℓ' j)) →
    Tendsto (fun j => |(n j : ℝ) - m j| / y.primary.scale j) U (𝓝 0) → Cl y ω U c ℓ ℓ') : Even y ω S := by
  intro ε hε
  by_contra hn
  push Not at hn
  have h1 : ∀ N : ℕ, ∃ᶠ j in atTop, 0 < y.primary.scale j ∧ ∃ d : ℕ × ℕ × ℕ × ℕ, S j d.1 d.2.2.1 ∧ S j d.2.1 d.2.2.2 ∧ |(d.1 : ℝ) - d.2.1| ≤ 1 / ((N : ℝ) + 1) * y.primary.scale j ∧
      ∃ w ∈ trace y ω j d.2.2.1, ∃ w' ∈ trace y ω j d.2.2.2, ε ≤ dist w w' := fun N => by
    refine ((hn (1 / ((N : ℝ) + 1)) (by positivity)).and_eventually (hs.eventually_gt_atTop 0)).mono fun j ⟨⟨n, m, ℓ, ℓ', a1, a2, a3, w, a4, w', a5, a6⟩, h⟩ => ?_
    exact ⟨h, (n, m, ℓ, ℓ'), a1, a2, a3, w, a4, w', a5, a6⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose h0 d a1 a2 a3 a4 using h2
  let e : ℕ → ℕ × ℕ × ℕ × ℕ := fun j => d (Function.invFun φ j)
  have he : ∀ N, e (φ N) = d N := fun N => by simp only [e, Function.leftInverse_invFun hφ.injective N]
  have hU : map φ atTop ≤ atTop := hφ.tendsto_atTop
  have h3 := h (ε / 2) (half_pos hε) (map φ atTop) hU (fun j => (e j).1) (fun j => (e j).2.1) (fun j => (e j).2.2.1) (fun j => (e j).2.2.2)
    (eventually_map.2 (.of_forall fun N => by rw [he]; exact a1 N)) (eventually_map.2 (.of_forall fun N => by rw [he]; exact a2 N)) (by
      rw [tendsto_map'_iff]
      refine squeeze_zero (fun N => div_nonneg (abs_nonneg _) (h0 N).le) (fun N => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [Function.comp, he]
      exact (div_le_iff₀ (h0 N)).2 (a3 N)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (eventually_map.1 h3).exists
  simp only [he] at hN
  obtain ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, h5⟩ := a4 N
  have := hN q hq q' hq'
  linarith

/-- The context of each caller. -/
theorem ctx_of (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) (a : S12.Address) : ∃ n, Ctx y ω a (nd (surfaceInput y ω) a) n := by
  have F := P2066.facts_of S
  have h := (hF a).1
  have hv : (y.primary.limit ω).tree a = _ := F.tree.node a
  unfold P1160.val at h; rw [hv] at h
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests a
  exact ⟨n, S, hv, h, hn⟩

theorem child_length (a : S12.Address) (i : ℕ) : (P873.child a i).length = a.length + 1 := by
  rw [← P2066.kid_child]
  have := foldl_length [i] a
  simpa using this

/-- **The bound on all rims.** -/
theorem rnd_all (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) {c : ℝ} (hc : 0 < c) (a : S12.Address) : Rnd y ω c a := by
  obtain ⟨N, hN⟩ := small S hc
  have key : ∀ (d : ℕ) (a : S12.Address), N ≤ a.length + d → Rnd y ω c a := by
    intro d
    induction d with
    | zero =>
      intro a ha U hU n m ℓ ℓ' h1 h2 _ η hη
      filter_upwards [h1, h2, hU (cell_core S a (half_pos hη))] with j a1 a2 a3 q hq q' hq'
      obtain ⟨z, b1, b2⟩ := a3 _ ((P2217.trace_in a1).2 (mem_image_of_mem _ hq))
      obtain ⟨z', b1', b2'⟩ := a3 _ ((P2217.trace_in a2).2 (mem_image_of_mem _ hq'))
      have b3 := hN a (by omega) z b1 z' b1'
      rw [dist_comm] at b2'
      linarith [dist_triangle (gaugePlacement .marks y ω j q) z (gaugePlacement .marks y ω j q'), dist_triangle z z' (gaugePlacement .marks y ω j q')]
    | succ d ih =>
      intro a ha
      obtain ⟨n, C⟩ := ctx_of S hF a
      exact C.rnd_up hc.le fun i => ih _ (by rw [child_length]; omega)
  exact key N a (by omega)

/-- A slot by its number from the tip: next to a slot by its height. -/
theorem slot_height {a n : S12.Address} {k : Fin 2} {j N m ℓ : ℕ} (hf : mosaicCaller (y.primary.finite j ω) n = finiteCaller (y.primary.finite j ω) a) (h0 : 0 < (requestTrace (y.primary.finite j ω) a).length)
    (hl : 0 < Len (y.primary.finite j ω) a k N) (h : SlotAt y ω j a N k m ℓ) : ∃ d : ℕ × ℕ, On (y.primary.finite j ω) a k N d.1 d.2 ∧ Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 1 ℓ d.2 ∧
      (d.1 + m = Len (y.primary.finite j ω) a k N ∨ (m = 0 ∧ d.1 + 1 = Len (y.primary.finite j ω) a k N)) := by
  obtain ⟨z, h1, h2⟩ := h
  have hlen := len_of (k := k) h1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨l, o⟩ := on_of (k := k) h1 (show Len (y.primary.finite j ω) a k N - 1 < Len (y.primary.finite j ω) a k N by omega)
    have e : z.frame.active = ℓ := by
      simp only [sideLabels, List.zipIdx_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, and_true] at h2
      exact h2
    exact ⟨(_, l), o, Link.one (top_meet hf h0 o (by omega) ⟨z, h1, e⟩).symm, .inr ⟨rfl, by dsimp only; omega⟩⟩
  · have h3 : m ≤ (z.frame.sideList (sg k)).length := by
      have h4 := (List.getElem?_eq_some_iff.1 h2).1
      have e : sideName k = sg k := rfl
      rw [e] at h4
      simp only [sideLabels, List.length_zipIdx, List.length_cons, List.length_reverse] at h4
      omega
    have h4 := P2217.label_back z.frame k hm h3 h2
    exact ⟨((z.frame.sideList (sg k)).length - m, ℓ), ⟨z, h1, h4⟩, Link.le (Nat.zero_le _) rfl, .inl (by dsimp only; omega)⟩

/-- The sides are long before the end. -/
theorem Ctx.len_pos {a : S12.Address} {v n} (C : Ctx y ω a v n) {k : Fin 2} {s : ℝ≥0} {f : ℕ → ℕ} (hs : (s : ℝ≥0∞) < life v) (hf : Time y atTop f s) : ∀ᶠ j in atTop, 0 < Len (y.primary.finite j ω) a k (f j) := by
  refine Filter.mem_iff_ultrafilter.2 fun V hV => ?_
  obtain ⟨k', hne, -⟩ := other k
  have no : ¬ (sw v k s ≤ 0 ∨ Function.leftLim (sw v k) s ≤ 0) := fun h => C.fine s s 0 hs ⟨k, k', hne, .inr (.inl h)⟩
  push Not at no
  have key : ∀ x : ℝ, 0 < x → Hgt y V (fun j => Len (y.primary.finite j ω) a k (f j)) x → ∀ᶠ j in V, 0 < Len (y.primary.finite j ω) a k (f j) := fun x hx h => by
    filter_upwards [h.eventually_const_lt hx] with j hj
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hj
  have hf' : Time y V f s := hf.mono_left hV
  by_cases h0 : G (path v) s = 0
  · exact key _ no.1 (lim_flat C.base C.tree C.fine hs h0 hV hf' k)
  · obtain ⟨I, hI⟩ := jump_at C.base C.tree hs h0
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (V : Filter ℕ)) fun j => le_or_gt (f j) (I j)) with q | q
    · exact key _ no.2 (lim_before C.base C.tree hs h0 hI hV hf' q k)
    · exact key _ no.1 (lim_after C.base C.tree hs h0 hI hV hf' q k)

/-- **The two clauses at one good sample.** -/
theorem smooth_of (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) : Smooth y ω := by
  have F := P2066.facts_of S
  have hsc := S.sam.fine.base.scale
  refine ⟨fun a p s f hp hs hf k => ?_, fun a => even_of hsc fun c hc => rnd_all S hF hc a⟩
  cases Option.some.inj ((F.node_at a).symm.trans hp)
  obtain ⟨n₀, C⟩ := ctx_of S hF a
  refine even_of hsc fun c hc U hU n m ℓ ℓ' h1 h2 hd => ?_
  have hp := C.len_pos (k := k) hs hf
  have sk : ∀ {m ℓ : ℕ → ℕ}, (∀ᶠ j in U, SlotAt y ω j a (f j) k (m j) (ℓ j)) → ∃ d : ℕ → ℕ × ℕ, ∀ᶠ j in U, On (y.primary.finite j ω) a k (f j) (d j).1 (d j).2 ∧ Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 1 (ℓ j) (d j).2 ∧
      ((d j).1 + m j = Len (y.primary.finite j ω) a k (f j) ∨ (m j = 0 ∧ (d j).1 + 1 = Len (y.primary.finite j ω) a k (f j))) := fun h => by
    have h' := (h.and (Filter.Eventually.filter_mono hU hp)).and (Filter.Eventually.filter_mono hU C.ev)
    exact Filter.skolem.1 (h'.mono fun j ⟨⟨a1, a2⟩, a3, a4⟩ => slot_height a3 a4 a2 a1)
  obtain ⟨d, e1⟩ := sk h1
  obtain ⟨d', e2⟩ := sk h2
  have real : ∀ {u m : ℕ → ℕ}, (∀ᶠ j in U, On (y.primary.finite j ω) a k (f j) (u j) (m j)) → ∀ᶠ j in U, (edge y ω j (m j)).Nonempty := fun hw => by
    filter_upwards [hw, hU C.ev] with j c2 ⟨c3, c4⟩
    obtain ⟨z, hz, -⟩ := id c2
    exact (on_cell c3 c4 c2 hz).1
  have o1 := e1.mono fun j h => h.1
  have o2 := e2.mono fun j h => h.1
  refine ((Cl.link S hU 1 (e1.mono fun j h => h.2.1)).left (C.side_pair hc.le (fun i => rnd_all S hF hc _) hU hs (hf.mono_left hU) o1 o2 ?_) (real o1)).right (Cl.link S hU 1 (e2.mono fun j h => h.2.1)).symm (real o2)
  have h3 := hd.add (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsc).mono_left hU)
  rw [add_zero] at h3
  refine diff_le hsc hU (d := fun j => |(n j : ℝ) - m j| + 1) (h3.congr fun j => (add_div _ _ _).symm) ?_
  filter_upwards [e1, e2] with j ⟨_, _, b1⟩ ⟨_, _, b2⟩
  refine ⟨abs_nonneg _, ?_⟩
  generalize Len (y.primary.finite j ω) a k (f j) = L at b1 b2
  have t1 := le_abs_self ((n j : ℝ) - m j)
  have t2 := neg_abs_le ((n j : ℝ) - m j)
  have cast : ∀ {x n : ℕ}, (x + n = L ∨ (n = 0 ∧ x + 1 = L)) → (x : ℝ) + n ≤ L ∧ (L : ℝ) ≤ x + n + 1 := fun h => by
    constructor
    · exact_mod_cast (show _ + _ ≤ L by omega)
    · exact_mod_cast (show L ≤ _ + _ + 1 by omega)
  obtain ⟨c1, c2⟩ := cast b1
  obtain ⟨c3, c4⟩ := cast b2
  rw [abs_le]; constructor <;> linarith

/-- **`P2178.Gap2`: close slots have close edges.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap2 := fun _ _ _ _ hy => by
  filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy] with ω a1 a2 using smooth_of a1 a2

end CriticalFK.P2218
#check (CriticalFK.P2218.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2178.Gap2)
#print axioms CriticalFK.P2218.Gap2_of
