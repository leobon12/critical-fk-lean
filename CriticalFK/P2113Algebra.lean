import CriticalFK.P2113Pair
import CriticalFK.P1645Final

/-! P2113: **if a reading of one run is eventually constant, the reading of the other run with the same name is eventually the same constant** (readings without ring numbers). The elimination of `P1680` is run once, on A, in the
quotient by the pairs which agree: a constant reading of A is an integer combination of side minima which are equal in pairs, and these are equal in B too (`Match`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 S48

/-- The side minima of B with the names N have the coincidences of those of A, and the callers of B are fresh where those of A are. -/
structure Match (A B : Run) (N : S12.Address → S12.Address → Prop) : Prop where
  zero : ∀ {n n' t t' u u' s}, N n n' → TwinCut A.h B.h n n' t t' → TwinCut A.h B.h n n' u u' → (∀ᶠ j in atTop, A.low n t u s j = 0) → ∀ᶠ j in atTop, B.low n' t' u' s j = 0
  same : ∀ {n n' t t' u u' v v' w w' s}, N n n' → TwinCut A.h B.h n n' t t' → TwinCut A.h B.h n n' u u' → TwinCut A.h B.h n n' v v' → TwinCut A.h B.h n n' w w' →
    (∀ᶠ j in atTop, A.low n t u s j = A.low n v w s j) → ∀ᶠ j in atTop, B.low n' t' u' s j = B.low n' v' w' s j
  source : ∀ {n n'}, N n n' → (∀ᶠ j in atTop, A.source n j = 0) → ∀ᶠ j in atTop, B.source n' j = 0
  rimA : ∀ {n n'}, N n n' → ∀ᶠ j in atTop, A.rim n j = A.low n .start .start .left j + A.low n .start .start .right j + 2
  rimB : ∀ {n n'}, N n n' → ∀ᶠ j in atTop, B.rim n' j = B.low n' .start .start .left j + B.low n' .start .start .right j + 2
  up : ∀ {n n' k k' i}, A.Bridge i n k → B.Bridge i n' k' → N n n'
  one : ∀ {n₁ n₂ k i₁ i₂}, A.Bridge i₁ n₁ k → A.Bridge i₂ n₂ k → n₁ = n₂
  one' : ∀ {n₁ n₂ k i₁ i₂}, B.Bridge i₁ n₁ k → B.Bridge i₂ n₂ k → n₁ = n₂

/-- Two cuts by their names in A and in B. -/
abbrev Term := ℤ × F14.Side × (MosaicTime × MosaicTime) × MosaicTime × MosaicTime
def fA (q : Term) : ℤ × F14.Side × MosaicTime × MosaicTime := (q.1, q.2.1, q.2.2.1.1, q.2.2.2.1)

def sumA (A : Run) (n : S12.Address) (c : List Term) (j : ℕ) : ℤ := (c.map fun q => q.1 * A.low n q.2.2.1.1 q.2.2.2.1 q.2.1 j).sum
def sumB (B : Run) (n : S12.Address) (c : List Term) (j : ℕ) : ℤ := (c.map fun q => q.1 * B.low n q.2.2.1.2 q.2.2.2.2 q.2.1 j).sum

/-- The parts of a pair of readings: side minima, the source, and the rest, which agrees or is read at the parents. -/
structure Pieces (A B : Run) (n n' : S12.Address) (y y' : ℕ → ℤ) (c : List Term) (f : ℤ) (z z' : ℕ → ℤ) : Prop where
  cuts : ∀ q ∈ c, TwinCut A.h B.h n n' q.2.2.1.1 q.2.2.1.2 ∧ TwinCut A.h B.h n n' q.2.2.2.1 q.2.2.2.2
  eq : y =ᶠ[atTop] fun j => sumA A n c j + f * A.source n j + z j
  eq' : y' =ᶠ[atTop] fun j => sumB B n' c j + f * B.source n' j + z' j
  rest : Agree z z' ∨ ∃ i n₁ n₁', A.Bridge i n₁ n ∧ B.Bridge i n₁' n' ∧ Both A B NoRing n₁ n₁' z z'

variable {A B : Run} {N : S12.Address → S12.Address → Prop}

theorem pieces_of (M : Match A B N) {n n' y y'} (H : Both A B NoRing n n' y y') : ∃ c f z z', Pieces A B n n' y y' c f z z' := by
  induction H with
  | const n n' c => exact ⟨[], 0, _, _, by simp, .of_forall fun j => by simp [sumA], .of_forall fun j => by simp [sumB], .inl (.const c)⟩
  | @low n n' t t' u u' s a b => exact ⟨[(1, s, (t, t'), u, u')], 0, _, _, by simp [a, b], .of_forall fun j => by simp [sumA], .of_forall fun j => by simp [sumB], .inl (.const 0)⟩
  | source n n' => exact ⟨[], 1, _, _, by simp, .of_forall fun j => by simp [sumA], .of_forall fun j => by simp [sumB], .inl (.const 0)⟩
  | @sub n n' y₁ y₁' y₂ y₂' _ _ i₁ i₂ =>
    obtain ⟨c₁, f₁, r₁, r₁', P₁⟩ := i₁
    obtain ⟨c₂, f₂, r₂, r₂', P₂⟩ := i₂
    have neg : ∀ (g : Term → ℤ) (c : List Term), ((c₁ ++ c.map fun q => (-q.1, q.2) : List Term).map fun q => q.1 * g (0, q.2)).sum = (c₁.map fun q => q.1 * g (0, q.2)).sum - (c.map fun q => q.1 * g (0, q.2)).sum := fun g c => by
      induction c with
      | nil => simp
      | cons q c ih =>
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
        linarith
    refine ⟨c₁ ++ c₂.map fun q => (-q.1, q.2), f₁ - f₂, fun j => r₁ j - r₂ j, fun j => r₁' j - r₂' j, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with h1 | h1
      · exact P₁.cuts q h1
      · obtain ⟨q', h2, rfl⟩ := List.mem_map.1 h1
        exact P₂.cuts q' h2
    · filter_upwards [P₁.eq, P₂.eq] with j h1 h2
      have h3 := neg (fun q => A.low n q.2.2.1.1 q.2.2.2.1 q.2.1 j) c₂
      simp only [sumA] at h1 h2 ⊢
      rw [h1, h2]; linear_combination -h3
    · filter_upwards [P₁.eq', P₂.eq'] with j h1 h2
      have h3 := neg (fun q => B.low n' q.2.2.1.2 q.2.2.2.2 q.2.1 j) c₂
      simp only [sumB] at h1 h2 ⊢
      rw [h1, h2]; linear_combination -h3
    · rcases P₁.rest with H₁ | ⟨i₁, n₁, n₁', a₁, b₁, s₁⟩ <;> rcases P₂.rest with H₂ | ⟨i₂, n₂, n₂', a₂, b₂, s₂⟩
      · exact .inl (H₁.sub H₂)
      · obtain ⟨c, h1, h2⟩ := H₁
        exact .inr ⟨i₂, n₂, n₂', a₂, b₂, ((Both.const n₂ n₂' c).sub s₂).congr (h1.mono fun _ hj => by simp only [hj]) (h2.mono fun _ hj => by simp only [hj])⟩
      · obtain ⟨c, h1, h2⟩ := H₂
        exact .inr ⟨i₁, n₁, n₁', a₁, b₁, (s₁.sub (Both.const n₁ n₁' c)).congr (h1.mono fun _ hj => by simp only [hj]) (h2.mono fun _ hj => by simp only [hj])⟩
      · obtain rfl := M.one a₁ a₂
        obtain rfl := M.one' b₁ b₂
        exact .inr ⟨i₁, n₁, n₁', a₁, b₁, s₁.sub s₂⟩
  | congr _ a b i =>
    obtain ⟨c, f, r, r', P⟩ := i
    exact ⟨c, f, r, r', P.cuts, a.symm.trans P.eq, b.symm.trans P.eq', P.rest⟩
  | @up n n' k k' i y y' H a b _ => exact ⟨[], 0, y, y', by simp, .of_forall fun j => by simp [sumA], .of_forall fun j => by simp [sumB], .inr ⟨i, n, n', a, b, H⟩⟩
  | ring h => exact h.elim

/-- The rim is a reading. -/
theorem rim_both (M : Match A B N) {n n'} (hn : N n n') {L} : Both A B L n n' (A.rim n) (B.rim n') :=
  (((Both.low .left .start .start).add (Both.low .right .start .start)).addc 2).congr ((M.rimA hn).mono fun j h => h.symm) ((M.rimB hn).mono fun j h => h.symm)

/-- The rim of a bridge child is a reading at the parents. -/
def RimUp (A B : Run) : Prop := ∀ {i n₁ n₁' n n'}, A.Bridge i n₁ n → B.Bridge i n₁' n' → Both A B NoRing n₁ n₁' (A.rim n) (B.rim n')

section elimination
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

theorem parent_of {i n n'} (H : (run p (ω, m) h).Bridge i n n') : Parent p ω h m n n' := by
  obtain ⟨⟨r, h1, h2, h3⟩, h4⟩ := H
  exact ⟨i, r, h1, h2, h3, h4⟩

/-- **The step at one caller.** -/
theorem lows_agree (S : Site p ω h m) (S3 : P1644.Set3 p ω m) {n n' : S12.Address} {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (M : Match (run p (ω, m) h) B N) (hn : N n n')
    {c : List Term} (hc : ∀ q ∈ c, TwinCut h B.h n n' q.2.2.1.1 q.2.2.1.2 ∧ TwinCut h B.h n n' q.2.2.2.1 q.2.2.2.2) {d : ℤ}
    (H : Cancels (fun k => ((c.map fA).get k).2.1) (fun k => ((c.map fA).get k).1) (fun k => limLow h m (path v) ((c.map fA).get k).2.1 ((c.map fA).get k).2.2.1 ((c.map fA).get k).2.2.2)
      (fun s => sideVal (path v) s 0) d) : Agree (fun j => sumA (run p (ω, m) h) n c j - d * (run p (ω, m) h).rim n j) fun j => sumB B n' c j - d * B.rim n' j := by
  set A := run p (ω, m) h with hA
  have g := S.ready.base
  -- equal limits: equal numbers in both runs
  have pos : ∀ {s t u}, IsCut h n t → IsCut h n u → limLow h m (path v) s t u = 0 → ∀ᶠ j in atTop, A.low n t u s j = 0 := by
    intro s t u ht hu h0
    rcases window_or S3 hv hf S.adm ht hu s with ev | ⟨f, f', x, y, W, ev⟩
    · exact ev
    · obtain ⟨b, hb, h2⟩ := P1644.mn_limit g hv (S3.fine a v hv) W (P1644.num s)
      have h1 := ((S.lows n a v hv hf).2 s t u ht hu).congr' (f₂ := fun j => (P1644.mn p ω a f f' (P1644.num s) j : ℝ) / p.scale j) (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
      rw [h0] at h1
      exact absurd (tendsto_nhds_unique h2 h1) hb.ne'
  have two : ∀ {s t u t' u'}, IsCut h n t → IsCut h n u → IsCut h n t' → IsCut h n u' → limLow h m (path v) s t u = limLow h m (path v) s t' u' → ∀ᶠ j in atTop, A.low n t u s j = A.low n t' u' s j := by
    intro s t u t' u' q1 q2 q3 q4 he
    by_cases h0 : limLow h m (path v) s t u = 0
    · filter_upwards [pos q1 q2 h0, pos q3 q4 (he ▸ h0)] with j r1 r2 using r1.trans r2.symm
    rcases window_or S3 hv hf S.adm q1 q2 s with ev | ⟨f, f', x, y, W, ev⟩
    · exact absurd (tendsto_nhds_unique ((S.lows n a v hv hf).2 s t u q1 q2) (tendsto_const_nhds.congr' (ev.mono fun j hj => by simp [hj]))) h0
    rcases window_or S3 hv hf S.adm q3 q4 s with ev' | ⟨f₂, f₂', x₂, y₂, W₂, ev'⟩
    · exact absurd (he.trans (tendsto_nhds_unique ((S.lows n a v hv hf).2 s t' u' q3 q4) (tendsto_const_nhds.congr' (ev'.mono fun j hj => by simp [hj])))) h0
    have l1 := ((S.lows n a v hv hf).2 s t u q1 q2).congr' (f₂ := fun j => (P1644.mn p ω a f f' (P1644.num s) j : ℝ) / p.scale j) (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
    have l2 := ((S.lows n a v hv hf).2 s t' u' q3 q4).congr' (f₂ := fun j => (P1644.mn p ω a f₂ f₂' (P1644.num s) j : ℝ) / p.scale j) (ev'.mono fun j hj => by simp only [hj, Int.cast_natCast])
    rw [← he] at l2
    filter_upwards [ev, ev', not_frequently.1 (P1644.no_less g hv (S3.fine a v hv) W W₂ (P1644.num s) l1 l2), not_frequently.1 (P1644.no_less g hv (S3.fine a v hv) W₂ W (P1644.num s) l2 l1)] with j r1 r2 r3 r4
    have r5 : P1644.mn p ω a f f' (P1644.num s) j = P1644.mn p ω a f₂ f₂' (P1644.num s) j := by omega
    exact r1.trans ((congrArg Nat.cast r5).trans r2.symm)
  have hlen : (c.map fA).length = c.length := List.length_map _
  let q : Fin (c.map fA).length → Term := fun k => c.get (k.cast hlen)
  have hq : ∀ k, (c.map fA).get k = fA (q k) := fun k => by simp [q]
  have cut := fun k => hc (q k) (List.get_mem c _)
  have st : TwinCut h B.h n n' .start .start := .start
  let u : Fin (c.map fA).length → (ℕ → ℤ) × (ℕ → ℤ) := fun k => (A.low n (q k).2.2.1.1 (q k).2.2.2.1 (q k).2.1, B.low n' (q k).2.2.1.2 (q k).2.2.2.2 (q k).2.1)
  let w : F14.Side → (ℕ → ℤ) × (ℕ → ℤ) := fun s => (A.low n .start .start s, B.low n' .start .start s)
  have eqs : ∀ {s t t' u u' t₁ t₁' u₁ u₁'}, TwinCut h B.h n n' t t' → TwinCut h B.h n n' u u' → TwinCut h B.h n n' t₁ t₁' → TwinCut h B.h n n' u₁ u₁' → limLow h m (path v) s t u = limLow h m (path v) s t₁ u₁ →
      Agree (fun j => A.low n t u s j - A.low n t₁ u₁ s j) fun j => B.low n' t' u' s j - B.low n' t₁' u₁' s j := fun a b a' b' he => by
    have h1 := two a.cut b.cut a'.cut b'.cut he
    exact ⟨0, h1.mono fun j hj => sub_eq_zero.2 hj, (M.same hn a b a' b' h1).mono fun j hj => sub_eq_zero.2 hj⟩
  have zer : ∀ {s t t' u u'}, TwinCut h B.h n n' t t' → TwinCut h B.h n n' u u' → limLow h m (path v) s t u = 0 → Agree (A.low n t u s) (B.low n' t' u' s) := fun a b he =>
    have h1 := pos a.cut b.cut he
    ⟨0, h1, M.zero hn a b h1⟩
  have key : (∑ k, ((c.map fA).get k).1 • u k) - d • (w .left + w .right) ∈ agreeGroup := by
    refine cancel_group agreeGroup H u w (fun k hk => ?_) (fun k k' e1 e2 => ?_) (fun k e => ?_) (fun s e => zer st st ((start_low _ _).trans e))
    · rw [hq] at hk; exact zer (cut k).1 (cut k).2 hk
    · rw [hq, hq] at e1 e2
      have e1 : (q k).2.1 = (q k').2.1 := e1
      have := eqs (s := (q k).2.1) (cut k).1 (cut k).2 (cut k').1 (cut k').2 (by simpa only [fA, e1] using e2)
      change Agree (fun j => A.low n _ _ (q k).2.1 j - A.low n _ _ (q k').2.1 j) fun j => B.low n' _ _ (q k).2.1 j - B.low n' _ _ (q k').2.1 j
      rw [← e1]; exact this
    · rw [hq] at e ⊢
      exact eqs (cut k).1 (cut k).2 st st (e.trans (start_low _ _).symm)
  have sums : ∀ (g : Term → ℤ), (∑ k, ((c.map fA).get k).1 * g (q k)) = (c.map fun q => q.1 * g q).sum := fun g => by
    have e1 : (c.map fun q => q.1 * g q).sum = ∑ k : Fin c.length, (c.get k).1 * g (c.get k) := by rw [← Fin.sum_univ_fun_getElem]; rfl
    rw [e1, ← (finCongr hlen).sum_comp]
    exact Finset.sum_congr rfl fun k _ => by rw [hq]; rfl
  have key : Agree _ _ := key
  refine (key.sub (.const (2 * d))).congr ?_ ?_
  · filter_upwards [M.rimA hn] with j hj
    have := sums fun q => A.low n q.2.2.1.1 q.2.2.2.1 q.2.1 j
    simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, Prod.fst_add, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, w, sumA] at this ⊢
    rw [this, hj]; ring
  · filter_upwards [M.rimB hn] with j hj
    have := sums fun q => B.low n' q.2.2.1.2 q.2.2.2.2 q.2.1 j
    simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, Prod.snd_add, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, w, sumB] at this ⊢
    rw [this, hj]; ring

/-- **Transfer without ring numbers.** -/
theorem transfer (S : Site p ω h m) (S3 : P1644.Set3 p ω m) (M : Match (run p (ω, m) h) B N) (R : RimUp (run p (ω, m) h) B) (s : Bool) : ∀ (K : ℕ) (b : List ℕ), b.length = K → ∀ n n' y y', N n n' →
    P873.Follows p ω n (sideAddress s b) → Both (run p (ω, m) h) B NoRing n n' y y' → Fixed y → Agree y y' := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rintro b rfl n n' y y' hn hf hy hfix
    obtain ⟨c, f, z, z', P⟩ := pieces_of M hy
    have cuts : ∀ q ∈ c.map fA, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2 := fun q hq => by
      obtain ⟨q', h1, rfl⟩ := List.mem_map.1 hq
      exact ⟨(P.cuts q' h1).1.cut, (P.cuts q' h1).2.cut⟩
    have sums : ∀ j, lowsAt p ω h m n (c.map fA) j = sumA (run p (ω, m) h) n c j := fun j => by
      unfold lowsAt sumA; rw [List.map_map]; rfl
    have Q : Parts p ω h m n y (c.map fA) f z := by
      refine ⟨cuts, P.eq.mono fun j hj => by rw [hj]; simp only [sums]; rfl, ?_⟩
      rcases P.rest with H | ⟨i, n₁, n₁', a₁, -, H⟩
      · exact .inl H.fixed
      · exact .inr ⟨n₁, parent_of a₁, H.seen⟩
    obtain ⟨v, hv, hg⟩ := P964.present S.ready.conv.good (sideAddress s b)
    obtain ⟨C, h1, h2⟩ := rest_code S (fun b' _ => has_code S s _ b' rfl) hf Q
    obtain ⟨f', h4, h3⟩ := level_lim S hv hf Q
    have lim := (h3.add h2).congr' (f₂ := fun j => (y j : ℝ) / p.scale j) (Q.eq.mono fun j hj => by simp only [hj]; push_cast; ring)
    have h0 := tendsto_nhds_unique lim (fixed_limit S.ready.base.scale hfix)
    obtain ⟨e1, e2⟩ := pathAt_eq hv
    have hl : 0 < tot (path v) 0 := hg.start
    have E := S.elim s b (c.map fA, f') C h1
    rw [e1, e2] at E
    obtain ⟨hf0, d, h5, h6⟩ := E hl (fun k => ⟨(S.lows n _ v hv hf).1 _ (cuts _ (List.get_mem (c.map fA) k)).1, (S.lows n _ v hv hf).1 _ (cuts _ (List.get_mem (c.map fA) k)).2⟩) (by rw [e1] at h0; exact h0)
    have hL := lows_agree S S3 hv hf M hn P.cuts h6
    have hf0 : f' = 0 := hf0
    -- the source drops out in both runs
    have hs : Agree (fun j => f * (run p (ω, m) h).source n j) fun j => f * B.source n' j := by
      by_cases hz : f = 0
      · exact (Agree.const 0).congr (.of_forall fun _ => by simp [hz]) (.of_forall fun _ => by simp [hz])
      · have q1 : ∀ᶠ j in atTop, (run p (ω, m) h).source n j = 0 := h4.mono fun j hj => by
          rw [hf0, zero_mul] at hj; exact (mul_eq_zero.1 hj).resolve_left hz
        exact ⟨0, q1.mono fun j hj => mul_eq_zero_of_right f hj, (M.source hn q1).mono fun j hj => mul_eq_zero_of_right f hj⟩
    have join : Agree (fun j => d * (run p (ω, m) h).rim n j + z j) (fun j => d * B.rim n' j + z' j) → Agree y y' := fun H => by
      refine ((hL.add hs).add H).congr ?_ ?_
      · filter_upwards [P.eq] with j hj; rw [hj]; ring
      · filter_upwards [P.eq'] with j hj; rw [hj]; ring
    rcases P.rest with H | ⟨i, n₁, n₁', a₁, b₁, H⟩
    · have h7 := tendsto_nhds_unique h2 (fixed_limit S.ready.base.scale H.fixed)
      rw [h7, neg_zero] at h5
      have hd : d = 0 := by exact_mod_cast (mul_eq_zero.1 h5.symm).resolve_right hl.ne'
      exact join (H.congr (.of_forall fun j => by simp [hd]) (.of_forall fun j => by simp [hd]))
    · obtain ⟨b', i', rfl, hf'⟩ := (parent_of a₁).kid_side S.ready hf
      refine join (ih _ (by simp) b' rfl n₁ n₁' _ _ (M.up a₁ b₁) hf' (((R a₁ b₁).zsmul d).add H) ?_)
      -- y is constant, and so is the part of the caller
      obtain ⟨c₀, k0⟩ := hfix
      obtain ⟨c₁, k1, -⟩ := hL.add hs
      refine ⟨c₀ - c₁, ?_⟩
      filter_upwards [k0, k1, P.eq] with j q0 q1 q2
      rw [q2] at q0
      linarith

/-- The same for any name. -/
theorem transfer_all (S : Site p ω h m) (S3 : P1644.Set3 p ω m) (M : Match (run p (ω, m) h) B N) (R : RimUp (run p (ω, m) h) B) {n n' y y'} (hn : N n n') (hh : Here p ω n)
    (H : Both (run p (ω, m) h) B NoRing n n' y y') (hf : Fixed y) : Agree y y' := by
  obtain ⟨a, v, -, h1⟩ := follow S.ready.base n hh
  rw [← P661.sideAddress_sideOf a] at h1
  exact transfer S S3 M R _ _ _ rfl n n' y y' hn h1 H hf

end elimination

end CriticalFK.P2113
#print axioms CriticalFK.P2113.transfer_all
