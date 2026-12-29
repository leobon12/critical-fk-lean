import CriticalFK.P1738Count
import CriticalFK.P1674Limit

/-! P1738: **the side values at the cuts of one caller in the limit**: at different times they are different, never 0, and a jump moves a side. All of it is in
`P1644.Set3`; two marks with different numbers are different times. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1738
open I01 S08 P965 P1153 P1374 P143 P1644 P1645 P1681 P1682

/-! ## Marks -/

/-- Different marks are different times. -/
def Distinct (m : MosaicMarks) : Prop := ∀ (lo hi lo' hi' : ℚ) (k k' : ℕ), lo < hi → k ≠ k' → mosaicTime m (.mark lo hi k) ≠ mosaicTime m (.mark lo' hi' k')

theorem distinct_ae : ∀ᵐ m ∂mosaicMarkLaw, Distinct m := by
  refine ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun lo' => ae_all_iff.2 fun hi' => ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ?_
  by_cases h1 : lo < hi
  swap; · exact .of_forall fun m h => absurd h h1
  by_cases h2 : k = k'
  · exact .of_forall fun m _ h => absurd h2 h
  have hq : ((4, [], k') : SeedKey) ≠ (4, [], k) := fun e => h2 (by injection e with _ e; injection e with _ e; exact e.symm)
  have h3 : seedsLaw {u : Seeds | (lo : ℝ) + ((hi : ℝ) - lo) * u (4, [], k) = lo' + ((hi' : ℝ) - lo') * u (4, [], k')} = 0 := by
    refine single_null (4, [], k) (measurableSet_eq_fun (by fun_prop) (by fun_prop)) fun u hu v hv huv => ?_
    have h4 : ((hi : ℝ) - lo) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h1.ne')
    have hu : (lo : ℝ) + ((hi : ℝ) - lo) * u (4, [], k) = lo' + ((hi' : ℝ) - lo') * u (4, [], k') := hu
    have hv : (lo : ℝ) + ((hi : ℝ) - lo) * v (4, [], k) = lo' + ((hi' : ℝ) - lo') * v (4, [], k') := hv
    rw [huv _ hq, ← hv] at hu
    exact mul_left_cancel₀ h4 (add_left_cancel hu)
  have h4 : ∀ᵐ m ∂mosaicMarkLaw, m.1 ∉ {u : Seeds | (lo : ℝ) + ((hi : ℝ) - lo) * u (4, [], k) = lo' + ((hi' : ℝ) - lo') * u (4, [], k')} :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 h3)
  exact h4.mono fun m hm _ _ e => hm e

/-! ## One path -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode}

/-- A time which is the start, a jump, or allowed for a mark. -/
def Special (v : S12.PrimaryNode) (τ : ℝ≥0) : Prop :=
  (τ : ℝ≥0∞) < life v ∧ (τ = 0 ∨ G (path v) τ ≠ 0 ∨ 0 < τ ∧ G (path v) τ = 0 ∧ (τ : ℝ) ∉ Rares (side (path v), life v))

theorem other (i : Fin 2) : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩

theorem not_before (hF : Fine (side (path v), life v)) {τ τ' : ℝ≥0} (h1 : Special v τ) (h2 : Special v τ') {i : Fin 2} {X : ℝ} (v1 : Val (sw v i) τ X)
    (v2 : Val (sw v i) τ' X) : ¬ τ < τ' := fun hlt => by
  obtain ⟨j, hj⟩ := other i
  rcases h1 with ⟨l1, rfl | h1 | ⟨h0, h1, h3⟩⟩
  · exact hF 0 τ' X h2.1 ⟨i, j, hj, .inr (.inr (.inr (.inr (.inr ⟨hlt, .inl ⟨v1, .inl rfl⟩, v2⟩))))⟩
  · obtain ⟨i', hi'⟩ := jump_some h1
    by_cases hi : i' = i
    · subst hi
      exact hF τ τ' X h2.1 ⟨i', j, hj, .inr (.inr (.inr (.inr (.inr ⟨hlt, .inl ⟨v1, .inr (.inl hi')⟩, v2⟩))))⟩
    · exact hF τ τ' X h2.1 ⟨i, i', Ne.symm hi, .inr (.inr (.inr (.inr (.inr ⟨hlt, .inr ⟨hi', v1⟩, v2⟩))))⟩
  · have e : sw v i τ = X := v1.elim id fun e => (flat hF l1 h1 i).symm.trans e
    refine h3 ⟨by exact_mod_cast h0, by rw [Real.toNNReal_coe]; exact l1, τ', h2.1, i, .inr ⟨by rw [Real.toNNReal_coe]; exact hlt.ne', ?_⟩⟩
    rw [Real.toNNReal_coe]
    change Val (sw v i) τ' (sw v i τ)
    rw [e]; exact v2

/-- **One side takes one value at one time.** -/
theorem one_time (hF : Fine (side (path v), life v)) {τ τ' : ℝ≥0} (h1 : Special v τ) (h2 : Special v τ') {i : Fin 2} {X : ℝ} (v1 : Val (sw v i) τ X)
    (v2 : Val (sw v i) τ' X) : τ = τ' := by
  rcases lt_trichotomy τ τ' with h | h | h
  exacts [absurd h (not_before hF h1 h2 v1 v2), h, absurd h (not_before hF h2 h1 v2 v1)]

theorem val_pos (hF : Fine (side (path v), life v)) {τ : ℝ≥0} (h1 : (τ : ℝ≥0∞) < life v) {i : Fin 2} {X : ℝ} (v1 : Val (sw v i) τ X) : 0 < X := by
  obtain ⟨j, hj⟩ := other i
  by_contra hX
  exact hF 0 τ 0 h1 ⟨i, j, hj, .inr (.inl (v1.imp (fun e => e.trans_le (not_lt.1 hX)) fun e => e.trans_le (not_lt.1 hX)))⟩

/-! ## Cuts -/

/-- What `LowsConverge` says of one caller. -/
def LowsAt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (v : S12.PrimaryNode) : Prop :=
  ∀ s t u, IsCut h n t → IsCut h n u →
    Tendsto (fun j => (lowAt (fun j => p.finite j ω) p.scale h m n t u s j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u))

/-- A cut in the limit. -/
structure Place (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n a : S12.Address) (v : S12.PrimaryNode) (t : MosaicTime) (τ : ℝ≥0) : Prop where
  special : Special v τ
  jump : t.isJumpCut = true → G (path v) τ ≠ 0 ∧ ∃ I, At p ω a v I τ ∧ ∀ᶠ j in atTop, base (p.finite j ω) (p.scale j) h m n t = I j
  flat : t.isJumpCut = false → G (path v) τ = 0 ∧ (t = .start ∧ τ = 0 ∨ ∃ lo hi k, t = .mark lo hi k ∧ lo < hi ∧ 0 < τ ∧ (τ : ℝ) = mosaicTime m t)
  val : ∀ s, Val (sw v (num s)) τ (limLow h m (path v) s t t)
  before : ∀ i, t = .beforeJump i → ∀ s, limLow h m (path v) s t t = Function.leftLim (sw v (num s)) τ
  after : ∀ i, t = .afterJump i → ∀ s, limLow h m (path v) s t t = sw v (num s) τ

/-- The side at a cut, divided by the scale, tends to its limit. -/
theorem side_lim (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hl : LowsAt p ω h m n v) {t : MosaicTime} (ht : IsCut h n t)
    {f : ℕ → ℕ} (h1 : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j ∧ f j ≤ (mosaicTrace (p.finite j ω) n).length)
    (s : F14.Side) : Tendsto (fun j => (len p ω a j (f j) (num s) : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t t)) := by
  refine (hl s t t ht ht).congr' ?_
  filter_upwards [h1, hf, call_ev S.ready.base hv] with j ⟨q1, q2⟩ q3 ⟨c, hc⟩
  rw [low_side, q1, sideLen_eq (q3.trans hc) q3 q2]
  simp

theorem place_jump (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hadm : eventuallyAdmissible p ω h m)
    (hl : LowsAt p ω h m n v) {i : ℕ} {r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) :
    ∃ τ, Place p ω h m n a v (.beforeJump i) τ ∧ Place p ω h m n a v (.afterJump i) τ := by
  have g := S.ready.base
  have L : P1311.Legal p ω m h := hadm.mono fun j hj => hj.2.1
  have h1 := (L.at hr).mono fun j hV => jump_ok hr ha hj hV
  obtain ⟨I, τ, -, h2, h3, h4⟩ := designated_limit g hv hf L.positive (i := i) (h1.mono fun j ⟨k, h2, _⟩ => by rw [h2]; rfl)
  have G0 := P1160.node_good S.ready.conv.good hv
  have hlt : (τ : ℝ≥0∞) < life v := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (g.life a v hv), ENNReal.coe_toReal]; exact G0.last τ h2
  have sp : Special v τ := ⟨hlt, .inr (.inl h2)⟩
  have b1 : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i) = I j ∧ I j ≤ (mosaicTrace (p.finite j ω) n).length := by
    filter_upwards [h1, h4] with j ⟨k, q1, q2⟩ q3
    rw [q3] at q1; cases q1
    exact ⟨by simp only [requestStep, q3, Option.getD_some], q2.le⟩
  have b2 : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.afterJump i) = I j + 1 ∧ I j + 1 ≤ (mosaicTrace (p.finite j ω) n).length := by
    filter_upwards [h1, h4] with j ⟨k, q1, q2⟩ q3
    rw [q3] at q1; cases q1
    exact ⟨by simp only [requestStep, q3, Option.map_some, Option.getD_some], q2⟩
  have e1 : ∀ s, limLow h m (path v) s (.beforeJump i) (.beforeJump i) = Function.leftLim (sw v (num s)) τ := fun s =>
    tendsto_nhds_unique (side_lim S hv hf hl (.before hr ha hj) b1 s) (lim_before g hv hlt h2 h3 le_rfl (at_tendsto g hv h3) (.of_forall fun _ => le_rfl) _)
  have e2 : ∀ s, limLow h m (path v) s (.afterJump i) (.afterJump i) = sw v (num s) τ := fun s =>
    tendsto_nhds_unique (side_lim S hv hf hl (.after hr ha hj) b2 s)
      (lim_after g hv hlt h2 h3 le_rfl ((at_next h2 h3).tendsto g hv) (.of_forall fun j => Nat.lt_succ_self _) _)
  exact ⟨τ, ⟨sp, fun _ => ⟨h2, I, h3, b1.mono fun j hj => hj.1⟩, by simp [MosaicTime.isJumpCut], fun s => .inr (e1 s).symm, fun _ _ => e1, by simp⟩,
    ⟨sp, fun _ => ⟨h2, I, h3, b1.mono fun j hj => hj.1⟩, by simp [MosaicTime.isJumpCut], fun s => .inl (e2 s).symm, by simp, fun _ _ => e2⟩⟩

/-- **Every cut has its place.** -/
theorem place_of (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hadm : eventuallyAdmissible p ω h m)
    (hl : LowsAt p ω h m n v) {t : MosaicTime} (ht : IsCut h n t) : ∃ τ, Place p ω h m n a v t τ := by
  have g := S.ready.base
  have L : P1311.Legal p ω m h := hadm.mono fun j hj => hj.2.1
  have F := S.fine a v hv
  have jmp : ∀ i, (∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome) →
      ∃ τ, Place p ω h m n a v (.beforeJump i) τ ∧ Place p ω h m n a v (.afterJump i) τ := fun i hi => by
    obtain ⟨j, hj⟩ := hi.exists
    obtain ⟨r, q1, q2, q3⟩ := designated_request hj
    exact place_jump S hv hf hadm hl q1 q2 q3
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
    filter_upwards [hf, call_ev g hv] with j h1 ⟨c, hc⟩ using ⟨c, h1.trans hc⟩
  obtain ⟨f, s₀, C, e⟩ := cut_all S hv hf hc L ht
  have G0 := P1160.node_good S.ready.conv.good hv
  have valid : (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) → ∃ τ, Place p ω h m n a v t τ := fun hval => by
    cases t with
    | stop => obtain ⟨j, hj⟩ := hval.exists; exact absurd rfl hj.2.1
    | beforeJump i => obtain ⟨τ, h1, -⟩ := jmp i (hval.mono fun j hj => hj.2.2 i (.inl rfl)); exact ⟨τ, h1⟩
    | afterJump i => obtain ⟨τ, -, h1⟩ := jmp i (hval.mono fun j hj => hj.2.2 i (.inr rfl)); exact ⟨τ, h1⟩
    | start =>
      have hlt : ((0 : ℝ≥0) : ℝ≥0∞) < life v := G0.life_pos
      refine ⟨0, ⟨hlt, .inl rfl⟩, by simp [MosaicTime.isJumpCut], fun _ => ⟨G_zero _, .inl ⟨rfl, rfl⟩⟩, fun s => .inl ?_, by simp, by simp⟩
      rw [P1680.start_low]; cases s <;> rfl
    | mark lo hi k =>
      obtain ⟨j, hj⟩ := hval.exists
      obtain ⟨b1, b2, b3, -⟩ := hj.1
      have hpos : 0 < mosaicTime m (.mark lo hi k) := b1.trans_lt b3
      have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
      rw [Real.coe_toNNReal _ hpos.le] at h6
      have e0 : (s₀ : ℝ) = mosaicTime m (.mark lo hi k) := tendsto_nhds_unique (C.fin.tendsto g hv) (h6.congr' (e.mono fun j hj => by
        change _ = (f j : ℝ) / T p j
        rw [← hj.1]; rfl))
      have h7 : G (path v) s₀ = 0 := by
        have := (S.ready.quiet lo hi k b2 a v hv).1
        rwa [← e0, Real.toNNReal_coe] at this
      have h8 : 0 < s₀ := by rw [← NNReal.coe_pos, e0]; exact hpos
      refine ⟨s₀, ⟨C.lt, .inr (.inr ⟨h8, h7, C.mark h7 h8⟩)⟩, by simp [MosaicTime.isJumpCut], fun _ => ⟨h7, .inr ⟨lo, hi, k, rfl, b2, h8, e0⟩⟩, fun s => .inl ?_,
        by simp, by simp⟩
      exact tendsto_nhds_unique (lim_flat g hv F C.lt h7 le_rfl (C.fin.tendsto g hv) (num s)) (side_lim S hv hf hl ht e s)
  cases ht with
  | start => exact valid (.of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩)
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact valid ((L.at hi).mono fun j hj => hj.2.2.2.1)
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact valid ((L.at hi).mono fun j hj => hj.2.2.2.2.1)
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact valid ((L.at hi).mono fun j hj => hj.2.2.2.1)
  | before hr ha hj => obtain ⟨τ, h1, -⟩ := place_jump S hv hf hadm hl hr ha hj; exact ⟨τ, h1⟩
  | after hr ha hj => obtain ⟨τ, -, h1⟩ := place_jump S hv hf hadm hl hr ha hj; exact ⟨τ, h1⟩

/-- A caller has finitely many cuts. -/
theorem cuts_finite (h : ℕ) (n : S12.Address) : {t | IsCut h n t}.Finite := by
  refine (List.finite_toSet (.start :: ((mosaicRequests h).flatMap MosaicRequest.times ++
    (List.range (mosaicRequests h).length).flatMap fun i => [.beforeJump i, .afterJump i]))).subset ?_
  intro t ht
  have lt : ∀ {i : ℕ} {r}, (mosaicRequests h)[i]? = some r → i < (mosaicRequests h).length := fun hr => (List.getElem?_eq_some_iff.1 hr).1
  simp only [mem_ofPred_eq, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  cases ht with
  | start => exact .inl rfl
  | sweep_first hr => exact .inr (.inl ⟨_, hr, by simp [MosaicRequest.times]⟩)
  | sweep_last hr => exact .inr (.inl ⟨_, hr, by simp [MosaicRequest.times]⟩)
  | stop hr => exact .inr (.inl ⟨_, hr, by simp [MosaicRequest.times]⟩)
  | before hr => exact .inr (.inr ⟨_, lt hr, by simp⟩)
  | after hr => exact .inr (.inr ⟨_, lt hr, by simp⟩)

/-- A mark which is a cut stands in a request. -/
theorem mark_request {lo hi k} (ht : IsCut h n (.mark lo hi k)) : ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ .mark lo hi k ∈ r.times := by
  cases ht with
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact ⟨i, _, hi, by simp [MosaicRequest.times]⟩
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact ⟨i, _, hi, by simp [MosaicRequest.times]⟩
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact ⟨i, _, hi, by simp [MosaicRequest.times]⟩

/-- **The limits separate the cuts at all large sizes.** -/
theorem snap_ev (S : Set3 p ω m) (D : Distinct m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hadm : eventuallyAdmissible p ω h m)
    (hl : LowsAt p ω h m n v) : ∀ᶠ j in atTop, Snap (p.finite j ω) (p.scale j) h m n (limLow h m (path v)) := by
  have g := S.ready.base
  have F := S.fine a v hv
  have pl := fun {t} (ht : IsCut h n t) => place_of S hv hf hadm hl ht
  have same : ∀ᶠ j in atTop, ∀ t ∈ {t | IsCut h n t}, ∀ t' ∈ {t | IsCut h n t}, ∀ s, limLow h m (path v) s t t = limLow h m (path v) s t' t' →
      base (p.finite j ω) (p.scale j) h m n t = base (p.finite j ω) (p.scale j) h m n t' ∧ t.isJumpCut = t'.isJumpCut := by
    refine (eventually_all_finite (cuts_finite h n)).2 fun t ht => (eventually_all_finite (cuts_finite h n)).2 fun t' ht' => ?_
    by_cases he : ∃ s, limLow h m (path v) s t t = limLow h m (path v) s t' t'
    swap
    · exact .of_forall fun j s e => absurd ⟨s, e⟩ he
    obtain ⟨s, he⟩ := he
    obtain ⟨τ, H⟩ := pl ht
    obtain ⟨τ', H'⟩ := pl ht'
    obtain rfl : τ = τ' := one_time F H.special H'.special (H.val s) (he ▸ H'.val s)
    cases h1 : t.isJumpCut <;> cases h2 : t'.isJumpCut
    · obtain ⟨-, h3⟩ := H.flat h1
      obtain ⟨-, h4⟩ := H'.flat h2
      suffices e : t = t' by subst e; exact .of_forall fun j _ _ => ⟨rfl, rfl⟩
      rcases h3 with ⟨rfl, h3⟩ | ⟨lo, hi, k, rfl, l1, l2, l3⟩ <;> rcases h4 with ⟨rfl, h4⟩ | ⟨lo', hi', k', rfl, l1', l2', l3'⟩
      · rfl
      · exact absurd h3 l2'.ne'
      · exact absurd h4 l2.ne'
      · have hk : k = k' := by
          by_contra hk
          exact D lo hi lo' hi' k k' l1 hk (l3.symm.trans l3')
        subst hk
        obtain ⟨i, r, q1, q2⟩ := mark_request ht
        obtain ⟨i', r', q1', q2'⟩ := mark_request ht'
        obtain ⟨rfl, rfl, -⟩ := hadm.exists.choose_spec.1.2.2 i i' r r' q1 q1' lo hi lo' hi' k q2 q2'
        rfl
    · exact absurd (H.flat h1).1 (H'.jump h2).1
    · exact absurd (H'.flat h2).1 (H.jump h1).1
    · obtain ⟨-, I, q1, q2⟩ := H.jump h1
      obtain ⟨-, I', q1', q2'⟩ := H'.jump h2
      filter_upwards [q2, q2', q1.same g hv q1'] with j r1 r2 r3 _ _
      exact ⟨by rw [r1, r2, r3], rfl⟩
  filter_upwards [hadm, same] with j h1 h2
  refine ⟨h1, fun s t ht => ?_, fun s t t' ht ht' e => h2 t ht t' ht' s e, fun i r hr ha hj => ?_⟩
  · obtain ⟨τ, H⟩ := pl ht
    exact (val_pos F H.special.1 (H.val s)).ne'
  · obtain ⟨τ, H⟩ := pl (.after hr ha hj)
    obtain ⟨i₀, hi₀⟩ := jump_some (H.jump rfl).1
    obtain ⟨s, rfl⟩ : ∃ s, num s = i₀ := by fin_cases i₀; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
    refine ⟨s, fun i' r' hr' ha' hj' _ e => ?_⟩
    obtain ⟨τ', H'⟩ := pl (.before hr' ha' hj')
    obtain rfl : τ' = τ := one_time F H'.special H.special (H'.val s) (e ▸ H.val s)
    rw [H'.before i' rfl, H.after i rfl] at e
    exact hi₀ e

end CriticalFK.P1738
#print axioms CriticalFK.P1738.snap_ev
#print axioms CriticalFK.P1738.distinct_ae
