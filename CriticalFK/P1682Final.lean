import CriticalFK.P1682Own

/-! P1682: **the assembly at one sample**: a combination of items of smaller order than the scale is trivial. The caller with a coefficient ≠ 0 which lies deepest
in the tree is eliminated first. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 P1681

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n : S12.Address}

/-- Names of requests are determined by the address in the limit tree. -/
theorem name_unique (S : Spot p ω h m) {n n' A : S12.Address} (h1 : ∃ r ∈ mosaicRequests h, n <+: r.address) (h2 : ∃ r ∈ mosaicRequests h, n' <+: r.address)
    (f1 : P873.Follows p ω n A) (f2 : P873.Follows p ω n' A) : n = n' := by
  obtain ⟨r, hr, hp⟩ := h1
  obtain ⟨r', hr', hp'⟩ := h2
  obtain ⟨j, q1, q2, ⟨c, q3, -⟩, q4⟩ := (f1.and (f2.and ((full S.site.ready A).and S.site.adm))).exists
  have t1 := List.prefix_iff_eq_take.1 hp
  have t2 := List.prefix_iff_eq_take.1 hp'
  have := q4.2.2.2.2.2.2.2.2.2 r hr r' hr' n.length hp.length_le n'.length hp'.length_le c c (by rw [← t1]; exact q1.trans q3) (by rw [← t2]; exact q2.trans q3) rfl
  rwa [← t1, ← t2] at this

/-- The caller of a request exists. -/
theorem here_req (S : Spot p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) : Here p ω r.address := by
  refine (S.legal.at hr).mono fun j hj => ?_
  have h1 := hj.2.1
  cases r with
  | bridge n ε | face n ε | chunk n ε t u =>
    simp only [readMosaicPiece, MosaicRequest.address] at h1
    split at h1
    · simp at h1
    · exact P1311.state_caller h1
  | _ => exact P1311.state_caller h1

/-- Every item which is no slice of the central ring has a caller. -/
theorem owner_of (S : Spot p ω h m) {x : Item} (hok : x.Ok p (ω, m) h) (hx : ¬ x.Central h) : ∃ n A, Owner p ω h x n A := by
  have fin : ∀ n, (x.On h n ∨ x = .source n ∨ x = .target n) → (∃ r ∈ mosaicRequests h, n <+: r.address) → Here p ω n → ∃ n A, Owner p ω h x n A :=
    fun n h1 h2 h3 => by
      obtain ⟨A, v, hv, hf⟩ := follow S.site.ready.base n h3
      exact ⟨n, A, h1, h2, ⟨v, hv⟩, hf⟩
  have req : ∀ {i : ℕ} {r : MosaicRequest}, (mosaicRequests h)[i]? = some r → x.On h r.address → ∃ n A, Owner p ω h x n A := fun hr h1 =>
    fin _ (.inl h1) ⟨_, List.mem_of_getElem? hr, List.prefix_rfl⟩ (here_req S hr)
  cases x with
  | sweep i s => obtain ⟨n, t, u, hr⟩ := hok; exact req hr ⟨_, hr, rfl⟩
  | bridge i => obtain ⟨n, ε, hr⟩ := hok; exact req hr ⟨_, hr, rfl⟩
  | ring i =>
    obtain ⟨r, hr, hc⟩ := hok
    cases r with
    | face n ε => exact req hr (.inl ⟨ε, hr⟩)
    | chunk n ε t u => exact req hr (.inr ⟨ε, t, u, hr⟩)
    | central t u => exact absurd ⟨t, u, hr⟩ hx
    | _ => simp [MosaicRequest.isChunk] at hc
  | source n => exact fin n (.inr (.inl rfl)) hok.1 (hok.2.mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩)
  | target n =>
    obtain ⟨⟨r, hr, rfl⟩, h1⟩ := hok
    exact fin _ (.inr (.inr rfl)) ⟨r, hr, List.prefix_rfl⟩ (h1.mono fun j hj => Option.isSome_iff_exists.1 hj.1)

/-- In a list without repetition a sum over one item is one term. -/
theorem sum_one {l : List (ℤ × Item)} (hl : (l.map Prod.snd).Nodup) {q : ℤ × Item} (hq : q ∈ l) (g : ℤ → ℤ) :
    (l.map fun r => if r.2 = q.2 then g r.1 else 0).sum = g q.1 := by
  induction l with
  | nil => simp at hq
  | cons r l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [ite_eq_left rfl, List.sum_eq_zero, add_zero]
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact ite_eq_right fun e => hl.1 (List.mem_map.2 ⟨s, hs, e⟩)
    · rw [ih hl.2 hq, ite_eq_right fun e => hl.1 (List.mem_map.2 ⟨q, hq, e.symm⟩), zero_add]

/-- **A combination of items of smaller order than the scale is trivial.** -/
theorem all_zero (S : Full p ω h m) {l : List (ℤ × Item)} (hl : (l.map Prod.snd).Nodup) (hok : ∀ q ∈ l, q.2.Ok p (ω, m) h)
    (h0 : Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum) atTop (𝓝 0)) : ∀ q ∈ l, q.1 = 0 := by
  have T := S.spot
  obtain ⟨hk, h1⟩ := marks_out T (fun q hq => splits_of T S.place (hok q hq)) h0
  obtain ⟨o1, o2⟩ := S.own l hl hok hk
  -- the items with a caller
  have step : ∀ q ∈ l, ¬ q.2.Central h → q.1 = 0 := by
    by_contra hne
    push Not at hne
    have ow : ∀ q : {q : ℤ × Item // q ∈ l ∧ ¬ q.2.Central h}, ∃ B : S12.Address × S12.Address, Owner p ω h q.1.2 B.1 B.2 := fun q => by
      obtain ⟨n, A, h⟩ := owner_of T (hok _ q.2.1) q.2.2
      exact ⟨(n, A), h⟩
    choose B hB using ow
    let I : Finset {q : ℤ × Item // q ∈ l ∧ ¬ q.2.Central h} := (l.toFinset.subtype fun q => q ∈ l ∧ ¬ q.2.Central h).filter fun q => q.1.1 ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨q, q1, q2, q3⟩ := hne
      exact ⟨⟨q, q1, q2⟩, by simp [I, q1, q3]⟩
    obtain ⟨q₀, hq₀, hmax⟩ := I.exists_max_image (fun q => dep (B q).2) hI
    have hq0 : q₀.1.1 ≠ 0 := (Finset.mem_filter.1 hq₀).2
    obtain ⟨hx, hnm, ⟨v, hv⟩, hf⟩ := hB q₀
    set n := (B q₀).1
    set A := (B q₀).2
    obtain ⟨ε, q', f, y, hT⟩ : ∃ ε q f y, (Item.target n).Ok p (ω, m) h → Place p ω h m n ε q f y := by
      by_cases h2 : (Item.target n).Ok p (ω, m) h
      · obtain ⟨ε, q, f, y, h3⟩ := S.place n h2; exact ⟨ε, q, f, y, fun _ => h3⟩
      · exact ⟨0, 0, 0, fun _ => 0, fun h3 => absurd h3 h2⟩
    obtain ⟨e1, e2⟩ := pathAt_eq hv
    obtain ⟨f', hs⟩ : ∃ f₁ : ℤ, Tendsto (fun j => (f : ℝ) * (sourceAt (p.finite j ω) n : ℝ) / p.scale j) atTop
        (𝓝 (f₁ * (p.limit ω).sources (Encodable.encode A) * (p.limit ω).perimeter A)) := by
      rcases source_lim T.site hv hf with h2 | h2
      · exact ⟨0, tendsto_const_nhds.congr' (h2.mono fun j hj => by simp [hj])⟩
      · exact ⟨f, ((h2.const_mul (f : ℝ)).congr fun j => by ring).trans_eq (by rw [e2, mul_assoc])⟩
    obtain ⟨c, g, C, h2, h3, h4, h5⟩ := sum_val (p := p) (ω := ω) (h := h) (m := m) (n := n) (A := A) (ε := ε) (f' := f') l fun q hq => by
      by_cases hz : q.1 = 0
      · rw [hz]; exact zero_val A q.2 ε f'
      by_cases hc : q.2.Central h
      · exact central_val T hc ε f' q.1
      obtain hO := hB ⟨q, hq, hc⟩
      have hd := hmax ⟨q, hq, hc⟩ (by simp [I, hq, hz])
      by_cases hA : (B ⟨q, hq, hc⟩).2 = A
      · have hn : (B ⟨q, hq, hc⟩).1 = n := name_unique T hO.2.1 hnm (hA ▸ hO.2.2.2) hf
        obtain ⟨c, g, C, H, -⟩ := own_val T hv hf hT hs (hok q hq) (hn ▸ hO.1) q.1
        exact ⟨c, g, C, H⟩
      · refine other_val T S.place (hok q hq) hO hd hA (fun hn => hA ?_) ε f' q.1
        exact names T.site.ready (hn ▸ hO.2.2.2) hf
    have h6 := tendsto_nhds_unique h5 h1
    have hpos : 0 < (p.limit ω).perimeter A := by
      obtain ⟨v', hv', hg⟩ := P964.present T.site.ready.conv.good A
      cases hv.symm.trans hv'
      rw [e2]; exact hg.start
    have cuts : ∀ q ∈ own h n c l, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2 := fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact start_cuts c q hq
      · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hq; exact own_cuts q hr
    obtain ⟨h7, d, -, h8⟩ := S.elim A (own h n c l, g) C h2 hpos (fun k => by
      rw [e1]
      exact ⟨(T.site.lows n A v hv hf).1 _ (cuts _ (List.get_mem _ k)).1, (T.site.lows n A v hv hf).1 _ (cuts _ (List.get_mem _ k)).2⟩) h6
    rw [e1] at h8
    obtain ⟨h9, h10⟩ := o1 n A v hv hf c d h8
    have h7' : g = 0 := h7
    -- the target
    have ht : ∀ q ∈ l, q.2 = .target n → q.1 = 0 := fun q hq e => by
      have h11 := sum_one hl hq fun z => z * ε
      rw [e] at h11
      rw [← h3, h10, sub_self] at h11
      have hε : ε ≠ 0 := by
        rcases (hT (e ▸ hok q hq)).1 with h | h <;> rw [h] <;> decide
      exact (mul_eq_zero.1 h11.symm).resolve_right hε
    rcases hx with hx | hx | hx
    · exact hq0 (h9 _ q₀.2.1 hx)
    · have h11 := sum_one hl q₀.2.1 fun z => z
      rw [hx] at h11
      refine hq0 (h11.symm.trans (Eq.trans ?_ (h4.symm.trans h7')))
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      by_cases h12 : r.2 = .source n
      · rw [ite_eq_left h12, ite_eq_left h12]
      · rw [ite_eq_right h12, ite_eq_right h12]
        by_cases h13 : r.2 = .target n
        · rw [ite_eq_left h13, ht r hr h13, zero_mul]
        · rw [ite_eq_right h13]
    · exact hq0 (ht _ q₀.2.1 hx)
  -- the central ring
  intro q hq
  by_cases hc : q.2.Central h
  swap
  · exact step q hq hc
  refine o2 ?_ q hq hc
  have key : ∀ l : List (ℤ × Item), (∀ q ∈ l, ¬ q.2.Central h → q.1 = 0) → Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum)
      atTop (𝓝 (loopCoeff h l * (p.limit ω).perimeter [])) := fun l => by
    induction l with
    | nil => intro _; simp [loopCoeff]
    | cons r l ih =>
      intro h2
      have h3 := ih fun q hq => h2 q (List.mem_cons_of_mem _ hq)
      have h4 : loopCoeff h (r :: l) = loopCoeff h [r] + loopCoeff h l := by simp [loopCoeff]
      have h5 : Tendsto (fun j => (r.1 : ℝ) * (r.2.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j) atTop (𝓝 (loopCoeff h [r] * (p.limit ω).perimeter [])) := by
        by_cases hr : r.2.Central h
        · obtain ⟨e, x⟩ := r
          cases x with
          | ring i =>
            obtain ⟨t, u, hr⟩ := hr
            refine ((T.site.ready.base.blue.const_mul ((e * stopCoeff t u : ℤ) : ℝ)).congr fun j => ?_).trans_eq (congrArg 𝓝 ?_)
            · simp only [Item.bare, hr, ringLen_central hr]; push_cast; ring
            · simp [loopCoeff, hr]
          | _ => exact hr.elim
        · have h6 := h2 r List.mem_cons_self hr
          have h7 : loopCoeff h [r] = 0 := by
            obtain ⟨e, x⟩ := r
            obtain rfl : e = 0 := h6
            cases x <;> simp [loopCoeff]
            split <;> simp
          rw [h6, h7]; simp
      refine ((h5.add h3).congr fun j => by rw [List.map_cons, List.sum_cons]).trans_eq (congrArg 𝓝 ?_)
      rw [h4]; push_cast; ring
  have h2 := tendsto_nhds_unique (key l step) h1
  exact_mod_cast (mul_eq_zero.1 h2).resolve_right T.site.ready.base.len.ne'

/-- Every combination of items has a limit in the unit of the scale. -/
theorem form_lim (S : Full p ω h m) {l : List (ℤ × Item)} (hok : ∀ q ∈ l, q.2.Ok p (ω, m) h) :
    ∃ L : ℝ, Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum) atTop (𝓝 L) := by
  have T := S.spot
  -- one item with whole rings
  have bare : ∀ x : Item, x.Ok p (ω, m) h → ∃ L : ℝ, Tendsto (fun j => (1 : ℤ) * (x.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j) atTop (𝓝 L) := fun x hx => by
    by_cases hc : x.Central h
    · obtain ⟨c, g, C, H⟩ := central_val T (n := []) (A := []) hc 1 0 1
      exact ⟨_, H.lim⟩
    obtain ⟨n, A, hO⟩ := owner_of T hx hc
    obtain ⟨n', hn', A', hd, hA⟩ : ∃ n', n ≠ n' ∧ ∃ A', dep A ≤ dep A' ∧ A ≠ A' :=
      ⟨n ++ [0], by simp, S48.sideAddress false (List.replicate (dep A + 1) 0), by unfold dep; rw [P1679.sideOf_sideAddress]; simp,
        fun e => by have := congrArg dep e; unfold dep at this; rw [P1679.sideOf_sideAddress] at this; simp at this⟩
    obtain ⟨c, g, C, H⟩ := other_val T S.place (A := A') (n := n') hx hO hd hA hn' 1 0 1
    exact ⟨_, H.lim⟩
  -- the cuts by marks
  have cut : ∀ l : List Cut3, (∀ a ∈ l, Good3 h a) → ∃ L : ℝ, Tendsto (fun j => (l.map (cutVal (p.finite j ω) (p.scale j) h m)).sum / p.scale j) atTop (𝓝 L) := fun l => by
    induction l with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons a l ih =>
      intro hl
      obtain ⟨L, hL⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨r, hr, hc, -⟩ := hl a List.mem_cons_self
      obtain ⟨y, -, hy, -⟩ := ring_limits T.site.ready T.slice T.legal hr hc
      exact ⟨_, ((hy.const_mul ((a.1 : ℝ) * mosaicTime m a.2.2)).add hL).congr fun j => by rw [List.map_cons, List.sum_cons, cutVal]; ring⟩
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons q l ih =>
    obtain ⟨L, hL⟩ := ih fun r hr => hok r (List.mem_cons_of_mem _ hr)
    obtain ⟨L₁, h1⟩ := bare q.2 (hok q List.mem_cons_self)
    obtain ⟨L₂, h2⟩ := cut ((cutsOf h q.1 q.2).filter fun a => ∃ k, IsMark k a) fun a ha => cutsOf_good (List.mem_filter.1 ha).1
    refine ⟨_, ((((bare_diff T q.1 q.2).add (h1.const_mul (q.1 : ℝ))).add h2).add hL).congr fun j => ?_⟩
    rw [List.map_cons, List.sum_cons]; push_cast; ring

end CriticalFK.P1682
#print axioms CriticalFK.P1682.all_zero
#print axioms CriticalFK.P1682.form_lim
