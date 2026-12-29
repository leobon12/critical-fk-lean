import CriticalFK.P2142Near
import CriticalFK.P2142Tail
import CriticalFK.P2141Size
import CriticalFK.P1294Match

/-! P2142: the conditions `Close` for one row of the table, for all large sizes. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153 P1159 P1163 P560 P1696 P1471 P1374
open P2046 (Table Listed cuts stateAt)

/-- `Close` for the row (a,w,Bs), whose caller is c. -/
structure RowClose {k : ℕ} (x : FiniteSample k) (h : Table) (a : S12.Address) (Bs : List RationalBall) (c : FanCaller (ST1.representative x.1.1))
    (f : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (K : RationalBall → Set ST3.Sphere) (δ : ℝ) : Prop where
  step : ∀ m e z, (callerTrace x c)[m]? = some e → stateAt x c m = some z →
    m ∉ cuts x h c a → ∀ B, Bs[(cuts x h c a ∩ Iio m).ncard]? = some B → ∀ s ∈ z.disk.sides, s ∉ e.after.disk.sides →
      ∀ y ∈ tutteSideTrace _ s, Nigh (K B) δ (f y)
  whole : cuts x h c a = ∅ → ∀ B, Bs[(cuts x h c a).ncard]? = some B → ∀ y ∈ c.disk.cell, Nigh (K B) δ (f y)
  rest : ∀ l ∈ cuts x h c a, (∀ i ∈ cuts x h c a, i ≤ l) →
    ∀ B, Bs[(cuts x h c a).ncard]? = some B → ∀ e, (callerTrace x c)[l]? = some e → ∀ y ∈ e.after.disk.cell, Nigh (K B) δ (f y)
  tip : ∀ l ∈ cuts x h c a, ∀ B, Bs[(cuts x h c a ∩ Iio l).ncard]? = some B →
    ∀ z, stateAt x c l = some z → ∀ y ∈ activeEdgeTrace z, Nigh (K B) δ (f y)
  turn : ∀ l ∈ cuts x h c a, ∀ z, stateAt x c l = some z → P490.Turn z.disk.filling (fun b => sideOrigin _ (z.disk.dart b))

theorem close_of {k : ℕ} {x : FiniteSample k} {h : Table} {d : FanCaller (ST1.representative x.1.1)}
    {f : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere} {K : RationalBall → Set ST3.Sphere} {δ : ℝ}
    (H : ∀ r ∈ h, ∀ c, descendCaller x d r.1 = some c → RowClose x h r.1 r.2.2 c f K δ) : Close x h d f K δ :=
  ⟨fun _ _ _ c hr hc => (H _ hr c hc).step, fun _ _ _ c hr hc => (H _ hr c hc).whole, fun _ _ _ c hr hc => (H _ hr c hc).rest,
    fun _ _ _ c hr hc => (H _ hr c hc).tip, fun _ _ _ c hr hc => (H _ hr c hc).turn⟩

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}
  {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {w v : S12.PrimaryNode} {l : S12.Address}
  {f : ℕ → ℕ} {θ : ℝ≥0} {κ : ℕ → ℕ} {I : ℕ → ℕ → ℕ} {τ : ℕ → ℝ≥0}

theorem Seat.time_inj (T : Seat P x t H E w l v f θ κ I τ) {r r' : ℕ} (h : τ r = τ r') : r = r' := by
  have h1 := T.rank r
  rw [h] at h1
  exact h1.rank_unique (T.rank r')

/-- The listed steps are the steps of the seat. -/
theorem row_facts (K : Line c P x t H m) (T : Seat P x t H E w l v f θ κ I τ) (h : Table) (a : S12.Address) :
    ∀ᶠ j in atTop, ∀ d0 d, descendCaller (x j).2.1 d0 a = some d → E j = some d → P2141.Sized (x j).2.1 h d0 →
      (∃ ca, Tail (x j) l (f j) d ca) ∧ cuts (x j).2.1 h d a = (fun i => I i j - f j) '' {i | Listed h a i} ∧
        (∀ i, Listed h a i → f j < I i j ∧ ∃ e, (requestTrace (x j) l)[I i j]? = some e) ∧ InjOn (fun i => I i j) {i | Listed h a i} := by
  have hL := P2141.listed_finite h a
  have h1 : ∀ᶠ j in atTop, ∀ i ∈ {i | Listed h a i}, f j < I i j := (eventually_all_finite hL).2 fun i _ => T.after K i
  have h2 := (eventually_all_finite hL).2 fun i _ => T.kid i
  have h3 := (eventually_all_finite hL).2 fun i _ => T.cut i
  have h4 := (eventually_all_finite hL).2 fun i _ => K.good.full (P873.child l (κ i))
  have h5 : ∀ᶠ j in atTop, ∀ i ∈ {i | Listed h a i}, ∀ i' ∈ {i | Listed h a i}, I i j = I i' j → i = i' :=
    (eventually_all_finite hL).2 fun i _ => (eventually_all_finite hL).2 fun i' _ => by
      by_cases hii : i = i'
      · exact .of_forall fun _ _ => hii
      · rcases lt_or_gt_of_ne (fun h => hii (T.time_inj h) : τ i ≠ τ i') with h | h
        · exact (T.strict K h).mono fun j hj h' => absurd h' hj.ne
        · exact (T.strict K h).mono fun j hj h' => absurd h' hj.ne'
  filter_upwards [T.spot, h1, h2, h3, h4, h5] with j ⟨d', ca, z, a1, a2, a3, a4⟩ b1 b2 b3 b4 b5 d0 d hd hE hS
  obtain rfl : d = d' := Option.some.inj (hE.symm.trans a1)
  have G := tail_of a2 a3 a4
  have key : ∀ i, Listed h a i → ∀ w Bs, (a ++ [i],w,Bs) ∈ h → P2046.stepOf (x j).2.1 d w = some (I i j - f j) := by
    intro i hi w Bs hr
    obtain ⟨l0, e, q1, q2, -, q3⟩ := P2141.step_found hS hr hd
    obtain ⟨e', q4, q5⟩ := b2 i hi d hE
    cases q3.symm.trans q4
    obtain ⟨e'', ca', q6, q7, q8⟩ := b3 i hi
    cases a2.symm.trans q7
    obtain ⟨d2, q9, q10⟩ := b4 i hi
    have q9 : finiteCaller (x j) (P873.child l (κ i)) = some d2 := q9
    rw [G.kid l0 e q2] at q5
    have g1 := congrArg FanCaller.disk (Option.some.inj (q5.symm.trans q8))
    have g2 := congrArg FanCaller.disk (Option.some.inj (q5.symm.trans q9))
    rw [P505.detachedCaller_disk] at g2
    rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at g1
    rw [← g2] at q10
    have g3 := step_eq ((G.trace l0).symm.trans q2) q6 q10 subset_rfl (by rw [g1])
    rw [q1, ← g3, Nat.add_sub_cancel_left]
  refine ⟨⟨ca, G⟩, ?_, fun i hi => ⟨b1 i hi, ?_⟩, fun i hi i' hi' h => b5 i hi i' hi' h⟩
  · ext n
    constructor
    · rintro ⟨i, w, Bs, hr, hn⟩
      exact ⟨i, ⟨w, Bs, hr⟩, Option.some.inj ((key i ⟨w, Bs, hr⟩ w Bs hr).symm.trans hn)⟩
    · rintro ⟨i, ⟨w, Bs, hr⟩, rfl⟩
      exact ⟨i, w, Bs, hr, key i ⟨w, Bs, hr⟩ w Bs hr⟩
  · obtain ⟨e'', ca', q6, -⟩ := b3 i hi
    exact ⟨e'', q6⟩

/-- The set of the ball which stands in the list at the number of the births in S. -/
def ballSet (KK : RationalBall → Set ST3.Sphere) (Bs : List RationalBall) (S : Set ℕ) : Set ST3.Sphere := {q | ∀ B, Bs[S.ncard]? = some B → q ∈ KK B}

/-- **One row.** -/
theorem row_close (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (h : Table) (a : S12.Address)
    (Bs : List RationalBall) {KK : RationalBall → Set ST3.Sphere} (hU : Kids x H l κ τ {i | Listed h a i} (ballSet KK Bs)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ d0 d, descendCaller (x j).2.1 d0 a = some d → E j = some d → P2141.Sized (x j).2.1 h d0 → RowClose (x j).2.1 h a Bs d (H j) KK δ := by
  have hL := P2141.listed_finite h a
  filter_upwards [row_facts K T h a, gone_near K hR T hL hU hδ, stay_near K hR T hL hU hδ, tip_near K hR T hL hU hδ] with j a1 a2 a3 a4 d0 d hd hE hS
  obtain ⟨⟨ca, G⟩, b1, b2, b3⟩ := a1 d0 d hd hE hS
  have sub_inj : InjOn (fun i => I i j - f j) {i | Listed h a i} := fun i hi i' hi' h' => by
    refine b3 hi hi' ?_
    have q1 := (b2 i hi).1
    have q2 := (b2 i' hi').1
    dsimp only at h' ⊢
    omega
  have low : ∀ n, (cuts (x j).2.1 h d a ∩ Iio n).ncard = {i | i ∈ {i | Listed h a i} ∧ I i j < f j + n}.ncard := fun n => by
    rw [← (Set.InjOn.ncard_image (sub_inj.mono fun i hi => hi.1) : ((fun i => I i j - f j) '' {i | i ∈ {i | Listed h a i} ∧ I i j < f j + n}).ncard = _), b1]
    congr 1
    ext n'
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h2⟩
      have h2 : I i j - f j < n := h2
      exact ⟨i, ⟨hi, by omega⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
      have := (b2 i hi).1
      exact ⟨⟨i, hi, rfl⟩, show I i j - f j < n by omega⟩
  have all : (cuts (x j).2.1 h d a).ncard = {i | Listed h a i}.ncard := by rw [b1, sub_inj.ncard_image]
  have out : ∀ {S : Set ℕ} {B q}, Bs[S.ncard]? = some B → Nigh (ballSet KK Bs S) δ q → Nigh (KK B) δ q := fun hB ⟨p, h1, h2⟩ => ⟨p, h1 _ hB, h2⟩
  have cutAt : ∀ n ∈ cuts (x j).2.1 h d a, ∃ i, Listed h a i ∧ f j + n = I i j ∧ 0 < n := fun n hn => by
    rw [b1] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    have := (b2 i hi).1
    exact ⟨i, hi, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨fun n e z he hz hn B hB s hs hs' y hy => ?_, fun h0 B hB y hy => ?_, fun n hn hmax B hB e he y hy => ?_, fun n hn B hB z hz y hy => ?_, fun n hn z hz => ?_⟩
  · rw [low] at hB
    obtain ⟨z', h1, h2, -⟩ := G.state n z hz
    have he' := (G.trace n).symm.trans he
    obtain ⟨h3, h4, -⟩ := request_fair h1 he'
    refine out hB (a2 (f j + n) (Nat.le_add_right _ _) (fun i hi h5 => hn ?_) y ⟨f j + n, e, le_rfl, Nat.lt_succ_self _, he', ?_⟩)
    · rw [b1]
      exact ⟨i, hi, by dsimp only; omega⟩
    · rcases gone_sub h4 h3 (h2 s hs) hs' hy with h5 | h5
      · exact .inl h5
      · exact .inr ⟨z', h1, h5⟩
  · rw [all] at hB
    obtain ⟨z', h1, h2⟩ := G.disk
    refine out hB (a3 (f j) (.inl ⟨?_, rfl⟩) z' h1 y (h2 ▸ hy))
    rw [b1] at h0
    exact image_eq_empty.1 h0
  · rw [all] at hB
    obtain ⟨i, hi, h1, h2⟩ := cutAt n hn
    refine out hB (a3 (I i j + 1) (.inr ⟨i, hi, fun i' hi' => ?_, rfl⟩) e.after ?_ y hy)
    · have h3 := hmax (I i' j - f j) (by rw [b1]; exact ⟨i', hi', rfl⟩)
      have := (b2 i' hi').1
      omega
    · have he' := (G.trace n).symm.trans he
      rw [← h1]
      simp only [requestTrace, G.caller, Option.map_some, Option.getD_some] at he'
      simp [requestState, G.caller, he']
  · rw [low] at hB
    obtain ⟨i, hi, h1, h2⟩ := cutAt n hn
    obtain ⟨z', h3, -, h4⟩ := G.state n z hz
    cases h4 h2
    rw [h1] at h3 hB
    exact out hB (a4 i hi z h3 y hy)
  · obtain ⟨i, hi, h1, h2⟩ := cutAt n hn
    obtain ⟨z', h3, -, h4⟩ := G.state n z hz
    cases h4 h2
    obtain ⟨e, he⟩ := (b2 i hi).2
    rw [h1] at h3
    exact (request_fair h3 he).2.2.turn

end CriticalFK.P2142
#print axioms CriticalFK.P2142.row_close
