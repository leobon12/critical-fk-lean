import CriticalFK.P2070Chain
import CriticalFK.K16Wiring

/-! P2070: a code with a list of the form of a normal code, equal interfaces and equal numbers of branches is normal (`normal_of`), and the walk agrees at all pairs of realizations (`walk_all`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P865 (Occurs Under Served isBridge isRing kid firstAt innerAt)
open P873 (child)
open P1995 (SameForm SameRequest TwinWalk)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {a a' n n' : S12.Address}

/-- The two codes, before the second one is known to be normal. -/
structure Pre (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c' : FiniteChartCode) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) : Prop where
  form : SameForm (reqs c) (reqs c')
  real : c.Realized x P m
  real' : c'.Realized x' P' m'
  chains : P865.Chains c
  chains' : P865.Chains c'
  walk : TwinWalk c x P m c' x' P' m'

theorem Pre.symm (B : Pre c x P m c' x' P' m') : Pre c' x' P' m' c x P m := ⟨form_symm B.form, B.real', B.real, B.chains', B.chains, twinWalk_symm B.form B.real B.real' B.walk⟩

/-- `child_mate` without normality of the second code. -/
theorem Pre.child (B : Pre c x P m c' x' P' m') (hK : Mate c c' a a') {s : ℕ} (h : Known c (child a s)) : ∃ s', Mate c c' (child a s) (child a' s') := by
  obtain ⟨b, hb⟩ := mate_of B.form h
  have hl := mate_length B.form hb
  obtain ⟨n, hn⟩ : ∃ n, P873.child a s = a ++ [n] := by
    unfold P873.child; split_ifs with h0
    · exact ⟨s + 1, by simp [h0]⟩
    · exact ⟨s, rfl⟩
  rw [hn] at hl
  obtain ⟨b0, n', rfl⟩ : ∃ b0 n, b = b0 ++ [n] := by
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, n, rfl⟩
    · simp at hl
    · exact ⟨b0, n, by simp⟩
  have hl0 : b0.length = a.length := by simpa using hl
  obtain rfl : b0 = a' := by
    have := mate_take B.form hb a.length
    rw [hn, List.take_left, ← hl0, List.take_left] at this
    exact (mate_inj B.form this hK).1 rfl
  rcases P1805.next_cases b0 n' with ⟨rfl, rfl⟩ | ⟨s', hs⟩
  swap
  · exact ⟨s', hs ▸ hb⟩
  exfalso
  obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hl0.symm)
  obtain ⟨r, h1, h2⟩ := h
  have hne : P873.child ([] : S12.Address) s ≠ [] := by simp [P873.child]
  have hocc : Occurs (P866.reqs c) (P873.child [] s) :=
    ⟨r, h1, by rintro ⟨_, _, rfl⟩; exact hne (List.prefix_nil.1 h2), P1805.under_prefix hne h2⟩
  obtain ⟨i, r0, k1, k2, k3, k4⟩ := P1805.first_born B.real B.chains hocc (hocc.up (.single ⟨s, rfl⟩))
  obtain ⟨r0', l1, l2, -⟩ := form_get B.form k1
  obtain ⟨j, t, t', l, q1, q2, q3, q4, q5⟩ := id hb
  have C := (B.walk.born i r0 j t t' l k1 k2 q1 q2 q3).1 (q4 ▸ k4)
  rw [← q5] at C
  refine root_not_born B.real' B.chains' (mate_symm B.form hb).known l1 (by rw [SR.jump l2]; exact k2) ?_ C
  exact (mate_inj B.form (mate_address B.form k1 l1) hK).1 k3

theorem occurs_known (h : Occurs (reqs c) a) : Known c a := let ⟨r, h1, _, h3⟩ := h; ⟨r, h1, P1804.prefix_of_under h3⟩

theorem Pre.occurs (B : Pre c x P m c' x' P' m') {s s' : ℕ} (h : Mate c c' (P873.child a s) (P873.child a' s')) (ho : Occurs (reqs c) (P873.child a s)) : Occurs (reqs c') (P873.child a' s') := by
  have hne : ∀ a s, P873.child a s ≠ [] := fun a s h => by simpa [P873.child_length] using congrArg List.length h
  obtain ⟨r, h1, h2⟩ := (mate_symm B.form h).known
  exact ⟨r, h1, by rintro ⟨_, _, rfl⟩; exact hne _ _ (List.prefix_nil.1 h2), P1805.under_prefix (hne _ _) h2⟩

/-- The kind of a child is the kind of the jump which cuts it off. -/
theorem kind_of (hx : c.Realized x P m) (hC : P865.Chains c) {s : ℕ} (ho : Occurs (reqs c) (child a s)) {i r} (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) (hB : P866.Born c x P m i (child a s)) :
    P865.OfKind false s ↔ isBridge r = true := by
  have A := P865.adm_of hx.1
  obtain ⟨_, _, i0, t0, h0, -⟩ := hC _ ho
  obtain ⟨_, _, i1, t1, h1, -⟩ := hC _ (ho.up (.single ⟨s, rfl⟩))
  obtain ⟨d, hd, -⟩ := A.darts h0
  obtain ⟨f, κ, ρ, l, e, k0, -, k2, k3, k4⟩ := P865.child_data hd
  obtain ⟨_, e', h5, -, h6⟩ := P1800.jump_event hx hi hj
  obtain ⟨e1, d1, g1, g2, g3⟩ := hB
  cases h5.symm.trans g1
  cases hd.symm.trans g2
  obtain ⟨ha, hl⟩ := K16.birth_step hx h0 ⟨i1, t1, h1⟩ hd k2 k3 (P1800.occurs_moves hi (by rintro ⟨_, _, rfl⟩; cases hj)) h6 g3
  rw [ha, hl] at h6
  obtain rfl := Option.some.inj (h6.symm.trans k2)
  have hk : P865.OfKind false s ↔ f = false := by
    unfold P865.OfKind
    rw [k0]
    constructor
    · rintro ⟨_, _, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1
    · rintro rfl; exact ⟨_, _, rfl⟩
  rw [hk]
  rcases P865.jump_kind A hi hj ha (e := e') (by rw [show firstAt x P m (mosaicRequests c.key.requests) i = l from hl]; exact k2) with ⟨⟨a, b, hs⟩, h, -⟩ | ⟨⟨a, b, hs⟩, h, -⟩
  · rw [hs] at k4; rw [h]; simpa using k4
  · rw [hs] at k4; rw [h, k4]; simp

theorem Pre.kind (B : Pre c x P m c' x' P' m') (hK : Mate c c' a a') {s s' : ℕ} (h : Mate c c' (P873.child a s) (P873.child a' s')) (ho : Occurs (reqs c) (P873.child a s)) :
    P865.OfKind false s ↔ P865.OfKind false s' := by
  obtain ⟨i, r, k1, k2, k3, k4⟩ := P1805.first_born B.real B.chains ho (ho.up (.single ⟨s, rfl⟩))
  obtain ⟨r', l1, l2, -⟩ := form_get B.form k1
  obtain ⟨j, t, t', l, q1, q2, q3, q4, q5⟩ := id h
  have C := (B.walk.born i r j t t' l k1 k2 q1 q2 q3).1 (q4 ▸ k4)
  rw [← q5] at C
  rw [kind_of B.real B.chains ho k1 k2 k4, kind_of B.real' B.chains' (B.occurs h ho) l1 (by rw [SR.jump l2]; exact k2) C]
  cases r <;> cases r' <;> first | rfl | exact l2.elim

/-- **Names.** -/
theorem names_mate (B : Pre c x P m c' x' P' m') (h0 : Occurs (reqs c) []) (hN : P865.Names c) (hc : CutOnce (reqs c')) : P865.Names c' := by
  obtain ⟨κ', -, hκ⟩ := hc
  intro n' I J hS'
  have hf' := form_symm B.form
  obtain ⟨n, hn, -⟩ := occurs_mate B.form h0 (P865.occurs_terminal hS'.choose_spec.choose_spec.1 .refl)
  have hn' := mate_symm B.form hn
  have hS : Served (reqs c) n I J := served_mate hf' (marks_separate B.real) hn' hS'
  obtain ⟨κ, ranks, nd, len, hk⟩ := hN n I J hS
  have pick : ∀ ρ ∈ ranks, ∃ ρ', Mate c c' (child n (kid false κ ρ)) (child n' (kid false (κ' n') ρ')) ∧ Occurs (reqs c) (child n (kid false κ ρ)) := by
    intro ρ hρ
    obtain ⟨k1, k2⟩ := (hk _).2 ⟨ρ, hρ, rfl⟩
    obtain ⟨s', hs⟩ := B.child hn (occurs_known k2)
    have ho := B.occurs hs k2
    obtain ⟨f, ρ', rfl⟩ := hκ n' s' ho
    obtain ⟨_, _, h⟩ := (B.kind hn hs k2).1 k1
    rw [P865.kid_decode] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨ρ', hs, k2⟩
  choose! g hg using pick
  refine ⟨κ' n', ranks.map g, ?_, ?_, fun s' => ⟨?_, ?_⟩⟩
  · refine List.Nodup.map_on (fun ρ h1 ρ1 h2 e => ?_) nd
    have := (mate_inj B.form (hg ρ h1).1 (hg ρ1 h2).1).2 (by rw [e])
    have := congrArg (Encodable.decode (α := Bool × ℚ × ℕ)) (P865.child_inj this)
    rw [P865.kid_decode, P865.kid_decode] at this
    simpa using this
  · rw [List.length_map, len]
    congr 1
    refine List.filter_congr fun i _ => ?_
    cases hi : (reqs c)[i]? with
    | none =>
      have : (reqs c')[i]? = none := by rw [List.getElem?_eq_none_iff, B.form.length]; exact List.getElem?_eq_none_iff.1 hi
      rw [this]
    | some r =>
      obtain ⟨r', g1, g2, -⟩ := form_get B.form hi
      rw [g1]
      cases r <;> cases r' <;> first | rfl | exact g2.elim
  · rintro ⟨k1, k2⟩
    obtain ⟨s, hs⟩ := B.symm.child hn' (occurs_known k2)
    have ho := B.symm.occurs hs k2
    have hs' := mate_symm hf' hs
    obtain ⟨ρ, hρ, rfl⟩ := (hk s).1 ⟨(B.symm.kind hn' hs k2).1 k1, ho⟩
    exact ⟨g ρ, List.mem_map.2 ⟨ρ, hρ, rfl⟩, P865.child_inj ((mate_inj B.form hs' (hg ρ hρ).1).1 rfl)⟩
  · rintro ⟨_, h, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h
    exact ⟨⟨_, _, P865.kid_decode _ _ _⟩, B.occurs (hg ρ hρ).1 (hg ρ hρ).2⟩

/-! ### Links -/

theorem ports_length (hf : SameForm (reqs c) (reqs c')) (o : Bool) : chartPorts c'.key.requests o = chartPorts c.key.requests o := by
  unfold chartPorts; rw [hf.length]

/-- A common slot at one realization of c gives one at every realization of c'. -/
theorem common_mate (hf : SameForm (reqs c) (reqs c')) (hb : c'.transports.map List.length = c.transports.map List.length) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m')
    {i i' y y' : ℕ} (hy : y = 0 ∨ y = 1) (hy' : y' = 0 ∨ y' = 1)
    (h : ∃ a b l, (l, a) ∈ chartInterface x P c.key.requests m (i, true, y) ∧ (l, b) ∈ chartInterface x P c.key.requests m (i', false, y')) :
    ∃ a b l, (l, a) ∈ chartInterface x' P' c'.key.requests m' (i, true, y) ∧ (l, b) ∈ chartInterface x' P' c'.key.requests m' (i', false, y') := by
  have key : ∀ (s t : List (ℕ × ℕ)) rev, (∃ a b l, (l, a) ∈ s ∧ (l, b) ∈ t) ↔ (transportSignature s t rev).length ≠ 0 := by
    intro s t rev
    rw [P965.signature_length, Ne, List.length_eq_zero_iff, values_eq, List.dedup_eq_nil, List.map_eq_nil_iff]
    constructor
    · rintro ⟨a, b, l, h1, h2⟩ h0
      have : (((l, a), (l, b)) : (ℕ × ℕ) × (ℕ × ℕ)) ∈ pairs s t := List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h2, by simp⟩, rfl⟩⟩
      rw [h0] at this; cases this
    · intro h0
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h0
      obtain ⟨⟨l, a⟩, h1, h2⟩ := List.mem_flatMap.1 hz
      obtain ⟨⟨l', b⟩, h3, -⟩ := List.mem_map.1 h2
      obtain ⟨h4, h5⟩ := List.mem_filter.1 h3
      obtain rfl : l' = l := of_decide_eq_true h5
      exact ⟨a, b, l', h1, h4⟩
  have h1 : i < (P865.reqs c).length := let ⟨_, _, _, h, _⟩ := h; P1801.port_lt h
  have h2 : i' < (P865.reqs c).length := let ⟨_, _, _, _, h⟩ := h; P1801.port_lt h
  have e := hb
  rw [← congrArg FiniteChartCode.transports hx.2, ← congrArg FiniteChartCode.transports hx'.2] at e
  simp only [finiteChartCode, List.map_flatMap, List.map_map] at e
  rw [ports_length hf, ports_length hf] at e
  have := P1629.flat_inj e.symm (i, true, y) (P1629.port_range h1 true hy) (i', false, y') (P1629.port_range h2 false hy')
  simp only [Function.comp] at this
  rw [key _ _ (transportReversed (chartInterface x P c.key.requests m (i, true, y)) (chartInterface x P c.key.requests m (i', false, y')))] at h
  rw [key _ _ (transportReversed (chartInterface x' P' c'.key.requests m' (i, true, y)) (chartInterface x' P' c'.key.requests m' (i', false, y')))]
  rwa [← this]

/-- An empty interface is empty at all realizations of both codes. -/
theorem empty_mate (hf : SameForm (reqs c) (reqs c')) (hp : c'.ports = c.ports) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {q : BoundaryPort} (hq : q ∈ P1801.prts c)
    (h : chartInterface x P c.key.requests m q = []) : chartInterface x' P' c'.key.requests m' q = [] := by
  have hpr : P1801.prts c' = P1801.prts c := by unfold P1801.prts; rw [ports_length hf, ports_length hf]
  have e := code_rows hx'
  rw [hp, code_rows hx, hpr] at e
  have e := List.map_inj_left.1 e q hq
  have h1 : P1800.labels x P c.key.requests m q = [] := by unfold P1800.labels; rw [h]; rfl
  have h2 := (P1800.row_empty (P1800.labels_mem hq)).1 h1
  have h3 := (P1800.row_empty (P1800.labels_mem (hpr ▸ hq : q ∈ P1801.prts c'))).2 (by rw [show P1800.row _ _ = _ from e.symm]; exact h2)
  exact List.map_eq_nil_iff.1 h3

open P1800 in
/-- The inner side of a slice of a ring is empty iff its interface is (inside of `P1804.inner_zero`). -/
theorem inner_empty (hx : c.Realized x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) :
    innerAt x P m (reqs c) i = 0 ↔ chartInterface x P c.key.requests m (i, true, 1) = [] := by
  have A := P865.adm_of hx.1
  have hv := A.valid i r hi
  have arc0 : ∀ (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ), (P965.arc B f u v).zipIdx = [] ↔ v ≤ u := by
    intro B f u v
    rw [← List.length_eq_zero_iff, List.length_zipIdx, P965.arc, List.length_map, List.length_range']; omega
  obtain ⟨z, e, s, runs, h1, h2, h3, h4, h5, -, h6, -⟩ := P1648.face_read hi hr hv
  have hf : firstAt x P m (reqs c) i = requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) := by
    simp [requestStep, (P865.jump_step hi (P865.ring_jump hr).1 hv).1]
  have he := h1.2
  rw [← hf] at he
  have hz := h1.1
  rw [← hf] at hz
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← P865.firstAt_eq hi]; exact he) h3
  rw [← o1, ← o2] at h4 h6
  rw [← o2] at h5
  rw [P1804.inner_ring hi hr hv he h3, P1804.st_eq hi, P1804.sp_eq hi, h6, arc0]
  obtain ⟨d, hd⟩ := P865.caller_of hv (P865.ring_jump hr).2
  obtain ⟨z', hz', hpe, -⟩ := P872.step_data hd he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, f, k1, k2, k3, -⟩ := P1172.event_face hpe h3
  have hF : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f := ⟨f, k1, k2, k3⟩
  rw [P1681.inner_face h3 hF (h4.le.trans h5), P1681.inner_face h3 hF h5]
  have a1 := P1629.take_le runs (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStart
  have a2 := P1629.take_le runs (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStop
  have a3 : (runs.take (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStart).sum ≤ (runs.take (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStop).sum := by
    have := P1629.take_le (runs.take (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStop) (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStart
    rwa [List.take_take, min_eq_left h4.le] at this
  simp only [P866.reqs, P865.reqs] at a1 a2 a3 ⊢
  split_ifs <;> omega

theorem links_mate (B : Pre c x P m c' x' P' m') (hL : P865.Links c) (hp : c'.ports = c.ports) (hb : c'.transports.map List.length = c.transports.map List.length) : P865.Links c' := by
  intro i r' hi' hr'
  obtain ⟨r, hi, hsr, -⟩ := form_get (form_symm B.form) hi'
  have hsr := sameRequest_symm hsr
  have hr : isRing r = true := by cases r <;> cases r' <;> first | rfl | exact hsr.elim | cases hr'
  have hma := mate_address B.form hi hi'
  rcases hL i r hi hr with ⟨s, i1, r1, y, k1, k2, k3, k4⟩ | h
  · left
    have hne : ∀ a s, child a s ≠ [] := fun a s h => by simpa [P873.child_length] using congrArg List.length h
    have hK : Known c (child r.address s) := ⟨r1, List.mem_of_getElem? k1, P1804.prefix_of_under k3⟩
    obtain ⟨s', hs⟩ := B.child hma hK
    obtain ⟨r1', l1, l2, -⟩ := form_get B.form k1
    refine ⟨s', i1, r1', y, l1, ?_, ?_, ?_⟩
    · rintro ⟨t, u, rfl⟩; cases r1 <;> first | exact l2.elim | exact k2 ⟨_, _, rfl⟩
    · exact P1805.under_prefix (hne _ _) ((prefix_iff B.form (mate_address B.form k1 l1) hs).1 (P1804.prefix_of_under k3))
    · intro x1 P1 m1 h1
      have h := k4 x P m B.real
      have hy : y = 0 ∨ y = 1 := by
        obtain ⟨_, b, l, -, h⟩ := h
        have : (i1, false, y) ∈ P1801.prts c := by
          by_contra hn; rw [P1801.other_nil hn] at h; cases h
        exact (P1801.port_shape this).2
      exact common_mate B.form hb B.real h1 (.inr rfl) hy h
  · right
    intro x1 P1 m1 h1
    have hq : (i, true, 1) ∈ P1801.prts c := P1800.port_mem (List.getElem?_eq_some_iff.1 hi).1 true (.inr rfl)
    rw [inner_empty h1 hi' hr']
    refine empty_mate B.form hp B.real h1 hq ?_
    rw [← inner_empty B.real hi hr]
    exact h _ _ _ B.real

/-! ### Result -/

/-- **The second code is normal.** -/
theorem normal_of (hf : SameForm (reqs c) (reqs c')) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hw : TwinWalk c x P m c' x' P' m') (H : P1629.Normal c) (h0 : Occurs (reqs c) [])
    (hc : CutOnce (reqs c')) (hp : c'.ports = c.ports) (hb : c'.transports.map List.length = c.transports.map List.length) : P1629.Normal c' :=
  have B : Pre c x P m c' x' P' m' := ⟨hf, hx, hx', H.chains, chains_mate hf hx' H.chains h0, hw⟩
  ⟨form_mate hf hx hx' H.form h0 hc, names_mate B h0 H.names hc, links_mate B H.links hp hb⟩

/-- **The walk agrees at all pairs.** -/
theorem walk_all {x0 x0' : PalmSample} {P0 P0' : ℝ} {m0 m0' : MosaicMarks} (hf : SameForm (reqs c) (reqs c')) (S : Steady c) (S' : Steady c') (hx0 : c.Realized x0 P0 m0) (hx0' : c'.Realized x0' P0' m0')
    (hw : TwinWalk c x0 P0 m0 c' x0' P0' m0') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') : TwinWalk c x P m c' x' P' m' := by
  have A := S.1 _ _ _ _ _ _ hx hx0
  have A' := S'.1 _ _ _ _ _ _ hx0' hx'
  have go : ∀ {i r}, (reqs c)[i]? = some r → ∃ r', (reqs c')[i]? = some r' ∧ SameRequest r r' := fun h => let ⟨r', h1, h2, _⟩ := form_get hf h; ⟨r', h1, h2⟩
  have cen : ∀ {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}, (reqs c)[i]? = some r → r.isChunk = true → moves r = false → firstStep c x P m i = 0 := by
    intro c x P m i r h1 h2 h3
    cases r <;> simp only [MosaicRequest.isChunk, moves, Bool.false_eq_true, reduceCtorEq] at h2 h3
    rw [P1803.firstStep_eq h1, P865.firstAt_eq h1]; rfl
  have ord : ∀ i i' r r', (reqs c)[i]? = some r → (reqs c)[i']? = some r' → moves r = true → moves r' = true → r.address = r'.address →
      (firstStep c x P m i ≤ firstStep c x P m i' ↔ firstStep c' x' P' m' i ≤ firstStep c' x' P' m' i') := by
    intro i i' r r' h1 h2 h3 h4 h5
    obtain ⟨r1, g1, g2⟩ := go h1
    obtain ⟨r2, k1, k2⟩ := go h2
    exact (A.order i i' r r' h1 h2 h3 h4 h5).trans ((hw.order i i' r r' h1 h2 h3 h4 h5).trans
      (A'.order i i' r1 r2 g1 k1 (by rw [SR.moves g2]; exact h3) (by rw [SR.moves k2]; exact h4) ((form_address hf h1 h2 g1 k1).2 h5)))
  refine ⟨ord, fun i i' r r' h1 h2 h3 h4 h5 h6 h7 => ?_, fun i r h1 h2 => ?_, fun i r j s s' l h1 h2 h3 h4 h5 => ?_, fun j s s' l h1 h2 h3 => ?_⟩
  · obtain ⟨r1, g1, g2⟩ := go h1
    obtain ⟨r2, k1, k2⟩ := go h2
    have e0 : ∀ {c1 : FiniteChartCode} {x1 : PalmSample} {P1 : ℝ} {m1 : MosaicMarks} {s1 s2 : MosaicRequest}, (reqs c1)[i]? = some s1 → (reqs c1)[i']? = some s2 → SameRequest r s1 → SameRequest r' s2 →
        ((moves r = true → moves r' = true → (firstStep c x P m i ≤ firstStep c x P m i' ↔ firstStep c1 x1 P1 m1 i ≤ firstStep c1 x1 P1 m1 i')) ∧
          (moves r = true → moves r' = true → (firstStep c x P m i' ≤ firstStep c x P m i ↔ firstStep c1 x1 P1 m1 i' ≤ firstStep c1 x1 P1 m1 i))) → firstStep c1 x1 P1 m1 i = firstStep c1 x1 P1 m1 i' := by
      intro c1 x1 P1 m1 s1 s2 q1 q2 q3 q4 q5
      cases hm : moves r with
      | true =>
        have o1 := q5.1 hm (h5 ▸ hm)
        have o2 := q5.2 hm (h5 ▸ hm)
        omega
      | false => rw [cen q1 (by rw [SR.chunk q3]; exact h3) (by rw [SR.moves q3]; exact hm), cen q2 (by rw [SR.chunk q4]; exact h4) (by rw [SR.moves q4, ← h5]; exact hm)]
    have rf : ∀ r : MosaicRequest, SameRequest r r := fun r => by
      have tr : ∀ t, P1995.SameTime t t := fun t => by cases t <;> trivial
      cases r <;> first | trivial | exact ⟨tr _, tr _⟩ | exact tr _
    have f0 : firstStep c x0 P0 m0 i = firstStep c x0 P0 m0 i' := e0 h1 h2 (rf r) (rf r')
      ⟨fun a b => A.order i i' r r' h1 h2 a b h6, fun a b => A.order i' i r' r h2 h1 b a h6.symm⟩
    have f1 : firstStep c' x' P' m' i = firstStep c' x' P' m' i' := e0 g1 k1 g2 k2 ⟨fun a b => ord i i' r r' h1 h2 a b h6, fun a b => ord i' i r' r h2 h1 b a h6.symm⟩
    obtain ⟨w1, w2⟩ := hw.ring i i' r r' h1 h2 h3 h4 h5 h6 f0
    exact ⟨f1, (A.ring i i' r r' h1 h2 h3 h4 h5 h6 h7).trans (w2.trans (A'.ring i i' r1 r2 g1 k1 (by rw [SR.chunk g2]; exact h3) (by rw [SR.chunk k2]; exact h4)
      (by rw [SR.moves g2, SR.moves k2]; exact h5) ((form_address hf h1 h2 g1 k1).2 h6) w1))⟩
  · obtain ⟨r1, g1, g2⟩ := go h1
    exact (A.side i r h1 h2).trans ((hw.side i r h1 h2).trans (A'.side i r1 g1 (by rw [SR.jump g2]; exact h2)))
  · obtain ⟨r1, g1, g2⟩ := go h1
    exact (A.born i r _ h1 h2 ⟨s, List.mem_of_getElem? h3, List.take_prefix _ _⟩).trans ((hw.born i r j s s' l h1 h2 h3 h4 h5).trans
      (A'.born i r1 _ g1 (by rw [SR.jump g2]; exact h2) ⟨s', List.mem_of_getElem? h4, List.take_prefix _ _⟩))
  · exact (A.fresh _ ⟨s, List.mem_of_getElem? h1, List.take_prefix _ _⟩).trans ((hw.fresh j s s' l h1 h2 h3).trans (A'.fresh _ ⟨s', List.mem_of_getElem? h2, List.take_prefix _ _⟩))

end CriticalFK.P2070
