import CriticalFK.P2124Dense
import CriticalFK.P1159Words

/-! P2124: **a fresh disk behind a large bridge of a primary caller is far from the old slots**, at almost every sample. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P799 P1153 P1291 P1879
open P1691 (exists_side Goes Here)
open P1880 (lb)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A label inside is present, not at the active slot. -/
theorem label_here (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {k : ℕ} (hk : lb v k < 1) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∃ u, d.targetAt (p.finite j ω).2.1 k = some u ∧ u ∈ d.originalRim ∧
      u ∈ d.disk.boundary ∧ 0 < d.disk.boundary.idxOf u := by
  have hlim := P1697.label_lim' H.typ A k
  have e1 : P560.labelAt (p.limit ω).tree A k = lb v k := by unfold P560.labelAt; rw [hv]; rfl
  obtain ⟨q, a, rfl⟩ := exists_side A
  have e2 : P1691.lab (lim p ω q) a k = lb v k := (P1691.lab_eq _ _ _ _).symm.trans e1
  have h1 : Here (lim p ω q) a k := by unfold Here; rw [e2]; exact hk
  have h2 := (H.neat q).labels.pos a k h1
  rw [e2] at h2
  rw [e1] at hlim
  filter_upwards [here_ev H.typ q a k, hlim.eventually_const_lt h2] with j h3 h4 d hd
  obtain ⟨u, u1, u2, u3⟩ := h3 d hd
  refine ⟨u, u1, u2, u3.2 h1, Nat.pos_of_ne_zero fun h0 => ?_⟩
  have h5 := P1697.label_fin (P := p.scale j) (U := pairAreaUnit (p.scale j)) hd u1
  rw [h0, Nat.cast_zero, zero_div] at h5
  have h4 : 0 < P560.labelAt (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) (sideAddress q a) k := h4
  rw [h5] at h4; exact lt_irrefl _ h4

/-- What a step near the time t shows. -/
def NearStep {k : ℕ} (x : FiniteSample k) (P : ℝ) (d : FanCaller (ST1.representative x.1.1)) (w : S12.SidePath) (t : ℝ≥0) (s : F14.Side) (δ : ℝ)
    (n : ℕ) (e : PeelEvent (ST1.representative x.1.1)) : Prop :=
  |((e.after.frame.lengths.get s : ℕ) : ℝ) / P - sideV w s t| ≤ δ ∧
    (∀ m ≤ n, valley w s t - δ ≤ ((P661.callerSides x d m).get s : ℝ) / P) ∧ ∃ m ≤ n, ((P661.callerSides x d m).get s : ℝ) / P ≤ valley w s t + δ

/-- **One time.** -/
theorem time_slack (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (hcl : Clean v) {t : ℝ≥0} (ht : 0 < t)
    (hl : (t : ℝ≥0∞) < life v) {s : F14.Side} (hJ : sideV (path v) s t < Function.leftLim (sideV (path v) s) t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ (n : ℕ) (e : _) (i : ℕ), (callerTrace (p.finite j ω).2.1 d)[n]? = some e →
      e.step = .bridge s i → (detachedCaller (p.finite j ω).2.1 d e).fresh = true → NearStep (p.finite j ω).2.1 (p.scale j) d (path v) t s δ n e →
        Slack (δ * p.scale j) d.eligible e s := by
  obtain ⟨δ0, hδ0, hheld⟩ := H.up A v hv t hl
  have hX : 0 < sideV (path v) s t := by
    refine hδ0.trans_le ?_
    cases s
    · exact hheld t le_rfl 0
    · exact hheld t le_rfl 1
  obtain ⟨hne, hedge⟩ := hcl.at_ s t ht hl hJ
  set X := sideV (path v) s t with hXd
  set V := valley (path v) s t with hVd
  -- the target of the caller
  have tar : ∀ {j : ℕ} {d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {n : ℕ} {e}, (callerTrace (p.finite j ω).2.1 d)[n]? = some e →
      ∃ g, d.target (p.finite j ω).2.1 = some g := fun {j d} {n : ℕ} {e} he => by
    cases h : d.target (p.finite j ω).2.1 with
    | none => simp [callerTrace, h] at he
    | some g => exact ⟨g, rfl⟩
  have len : ∀ {j : ℕ} {e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)}, ((e.after.frame.lengths.get s : ℕ) : ℝ) = (e.after.frame.sideList s).length :=
    fun {j e} => by rw [P1230.lengths_get]
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · -- the landing is below the low
    have big : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 2 < ε * p.scale j := fun ε hε =>
      (H.good.scale.const_mul_atTop hε).eventually_gt_atTop 2
    by_cases h0 : v.2.2.2.1 = 0
    swap
    · -- a fresh caller: every slot is old
      have hδ : 0 < (V - X) / 4 := by linarith
      obtain ⟨q, a, rfl⟩ := exists_side A
      have hG : ¬ Goes (lim p ω q) a := fun h => h0 (by
        have h1 : (P1691.slim ((p.limit ω).tree (sideAddress q a))).2.1 = 0 := h.2
        unfold P1691.slim at h1; rw [hv] at h1; exact h1)
      refine ⟨(V - X) / 4, hδ, ?_⟩
      filter_upwards [big _ hδ, fresh_ev H.typ q a, clear_ev H.typ (sideAddress q a), H.good.scale.eventually_gt_atTop 0]
        with j h1 h2 ⟨c, c1, _, c3⟩ hP d hd n e i he hs hf ⟨N1, N2, _⟩
      obtain rfl := Option.some.inj (c1.symm.trans hd)
      exfalso
      obtain ⟨g, hg⟩ := tar he
      obtain ⟨K, k1, ⟨m, m1, m2⟩, -, k4⟩ := stay (P964.finite_valid hd) hg c3 he hs
      have hKr := N2 m m1
      rw [← m2, le_div_iff₀ hP] at hKr
      rw [len] at N1
      have hL := (abs_le.1 N1).2
      have hL : ((e.after.frame.sideList s).length : ℝ) ≤ (X + (V - X) / 4) * p.scale j := by rw [← div_le_iff₀ hP]; linarith
      have hlt : (e.after.frame.sideList s).length + 2 < K := by
        have : ((e.after.frame.sideList s).length : ℝ) + 2 < K := by nlinarith
        exact_mod_cast this
      have h5 := k1 0 (Nat.zero_le _)
      have h6 : (P661.callerSides (p.finite j ω).2.1 c 0).get s = ((P872.start (p.finite j ω).2.1 c).frame.sideList s).length := by
        rw [← P1230.lengths_get, sides_zero]; simp [callerSplit, hg, P872.start]
      have h7 := List.getElem?_eq_getElem (l := (P872.start (p.finite j ω).2.1 c).frame.sideList s) (i := (e.after.frame.sideList s).length + 2) (by omega)
      have hfr : c.fresh = true := by
        by_contra hn; exact hG ((h2 c hd).1 (by simpa using hn))
      have hold : ((P872.start (p.finite j ω).2.1 c).frame.sideList s)[(e.after.frame.sideList s).length + 2]'(by omega) ∈ c.eligible := by
        have hzv := start_valid (P964.finite_valid hd) hg
        obtain ⟨i', hi'⟩ := valid_frameRim hzv
        have h8 : ((P872.start (p.finite j ω).2.1 c).frame.sideList s)[(e.after.frame.sideList s).length + 2]'(by omega) ∈ c.disk.boundary := by
          have h9 : ∀ u, u ∈ frameRim (P872.start (p.finite j ω).2.1 c).frame → u ∈ c.disk.boundary := fun u hu => by
            rw [← hi', List.mem_rotate] at hu; exact hu
          refine h9 _ ?_
          cases s with
          | left => exact List.mem_of_getElem? (P1232.rim_left _ h7)
          | right => exact List.mem_of_getElem? (P1232.rim_right _ h7)
        refine (c3.el _).2 ⟨?_, h8⟩
        rcases c3.shape with ⟨-, D, b', rfl⟩ | ⟨h, -⟩
        · exact List.mem_rotate.2 h8
        · rw [hfr] at h; cases h
      have := k4 hf _ _ h7 hold le_rfl
      omega
    rcases hedge h0 hlt with ⟨k, k1, k2, k3⟩ | ⟨N, hN⟩
    · -- a label between them
      obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ hgt v s k - X ∧ 4 * δ ≤ V - hgt v s k :=
        ⟨min (hgt v s k - X) (V - hgt v s k) / 4, by have := lt_min (sub_pos.2 k2) (sub_pos.2 k3); positivity,
          by linarith [min_le_left (hgt v s k - X) (V - hgt v s k)], by linarith [min_le_right (hgt v s k - X) (V - hgt v s k)]⟩
      obtain ⟨_, _, hold⟩ := dense_labels H hv h0 one_pos
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [big _ hδ, label_here H hv k1, label_height H hv s k hδ, hold, clear_ev H.typ A, H.good.scale.eventually_gt_atTop 0]
        with j h1 h2 h3 h4 ⟨c, c1, _, c3⟩ hP d hd n e i he hs hf ⟨N1, N2, _⟩
      obtain rfl := Option.some.inj (c1.symm.trans hd)
      exfalso
      obtain ⟨g, hg⟩ := tar he
      obtain ⟨K, -, ⟨m, m1, m2⟩, -, q4⟩ := stay (P964.finite_valid hd) hg c3 he hs
      have hs0 : c.sourceIndex = 0 := by
        rcases c3.shape with ⟨h, -⟩ | ⟨-, h⟩
        · rw [(h4 c hd).1] at h; cases h
        · exact h
      obtain ⟨a, S⟩ := spots (P964.finite_valid hd) hg hs0
      obtain ⟨u, u1, u2, u3, u4⟩ := h2 c hd
      have h5 := abs_le.1 (h3 c hd g a S u u1)
      have h6 : 0 ≤ ord a (c.disk.boundary.idxOf u) s := by
        have : 0 < ord a (c.disk.boundary.idxOf u) s / p.scale j := by linarith
        exact ((div_pos_iff_of_pos_right hP).1 this).le
      obtain ⟨m', hm'⟩ := S.find u3 u4 h6
      have h7 := S.num hm'
      rw [← h7] at h5
      have hKr := N2 m m1
      rw [← m2, le_div_iff₀ hP] at hKr
      rw [len] at N1
      have hL : ((e.after.frame.sideList s).length : ℝ) ≤ (X + δ) * p.scale j := by rw [← div_le_iff₀ hP]; linarith [(abs_le.1 N1).2]
      have g1 : (hgt v s k - δ) * p.scale j ≤ m' := by rw [← le_div_iff₀ hP]; linarith
      have g2 : (m' : ℝ) ≤ (hgt v s k + δ) * p.scale j := by rw [← div_le_iff₀ hP]; linarith
      have g3 : (e.after.frame.sideList s).length + 2 ≤ m' := by
        have : ((e.after.frame.sideList s).length : ℝ) + 2 ≤ m' := by nlinarith
        exact_mod_cast this
      have g4 := q4 hf m' u hm' ((c3.el u).2 ⟨u2, u3⟩) g3
      have g5 : (K : ℝ) ≤ m' := by exact_mod_cast g4
      nlinarith
    · -- all labels below the landing
      set ε : ℝ := min (1 / ((N : ℝ) + 1)) X / 8 with hε
      have hε0 : 0 < ε := by have := lt_min (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity) hX; positivity
      have e1 : 8 * ε ≤ 1 / ((N : ℝ) + 1) := by rw [hε]; linarith [min_le_left (1 / ((N : ℝ) + 1)) X]
      have e2 : 8 * ε ≤ X := by rw [hε]; linarith [min_le_right (1 / ((N : ℝ) + 1)) X]
      obtain ⟨M, M1, M2⟩ := dense_labels H hv h0 hε0
      refine ⟨ε, hε0, ?_⟩
      filter_upwards [M2, (Finset.eventually_all M).2 fun k _ => label_height H hv s k hε0, clear_ev H.typ A, H.good.scale.eventually_gt_atTop 0]
        with j h2 h3 ⟨c, c1, _, c3⟩ hP d hd n e i he hs hf ⟨N1, _, _⟩
      obtain rfl := Option.some.inj (c1.symm.trans hd)
      obtain ⟨g, hg⟩ := tar he
      obtain ⟨K, -, -, q3, -⟩ := stay (P964.finite_valid hd) hg c3 he hs
      have hs0 : c.sourceIndex = 0 := by
        rcases c3.shape with ⟨h, -⟩ | ⟨-, h⟩
        · rw [(h2 c hd).1] at h; cases h
        · exact h
      obtain ⟨a, S⟩ := spots (P964.finite_valid hd) hg hs0
      rw [len] at N1
      have hL : (X - ε) * p.scale j ≤ (e.after.frame.sideList s).length := by rw [← le_div_iff₀ hP]; linarith [(abs_le.1 N1).1]
      refine ⟨by nlinarith, fun m u hm hu => ?_⟩
      obtain ⟨-, hm0⟩ := q3 m u hm hu
      rcases (h2 c hd).2 g hg s m u hm0 hu with h5 | ⟨k, k1, u', i', k2, k3, k4, k5, k6⟩
      · nlinarith
      · have h6 := (abs_le.1 (h3 k k1 c hd g a S u' k2)).2
        rw [← S.num k4] at h6
        have h7 := hN k (M1 k k1)
        have h8 : (i' : ℝ) ≤ (X - 7 * ε) * p.scale j := by rw [← div_le_iff₀ hP]; linarith
        nlinarith
  · -- the landing is above the low
    set δ : ℝ := min (X - V) X / 4 with hδ
    have hδ1 : 0 < δ := by have := lt_min (sub_pos.2 hgt') hX; positivity
    have e1 : 4 * δ ≤ X - V := by rw [hδ]; linarith [min_le_left (X - V) X]
    have e2 : 4 * δ ≤ X := by rw [hδ]; linarith [min_le_right (X - V) X]
    refine ⟨δ, hδ1, ?_⟩
    filter_upwards [clear_ev H.typ A, H.good.scale.eventually_gt_atTop 0] with j ⟨c, c1, _, c3⟩ hP d hd n e i he hs hf ⟨N1, _, m, m1, m2⟩
    obtain rfl := Option.some.inj (c1.symm.trans hd)
    obtain ⟨g, hg⟩ := tar he
    obtain ⟨K, q1, -, q3, -⟩ := stay (P964.finite_valid hd) hg c3 he hs
    rw [len] at N1
    have hL : (X - δ) * p.scale j ≤ (e.after.frame.sideList s).length := by rw [← le_div_iff₀ hP]; linarith [(abs_le.1 N1).1]
    refine ⟨by nlinarith, fun m' u hm hu => ?_⟩
    have h5 : (m' : ℝ) ≤ (P661.callerSides (p.finite j ω).2.1 c m).get s := by
      exact_mod_cast (q3 m' u hm hu).1.le.trans (q1 m m1)
    rw [div_le_iff₀ hP] at m2
    nlinarith

/-- **Fresh disks of one primary caller.** -/
theorem node_slack (H : Calm p ω) {A : S12.Address} (hcl : ∀ v, (p.limit ω).tree A = .inr v → Clean v) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℕ, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ (n : ℕ) (e : _), (callerTrace (p.finite j ω).2.1 d)[n]? = some e →
      ∀ (s : F14.Side) (i : ℕ), e.step = .bridge s i → η * p.scale j ≤ i → (detachedCaller (p.finite j ω).2.1 d e).fresh = true →
        Slack (p.scale j / ((r : ℝ) + 1)) d.eligible e s := by
  obtain ⟨v, hv, -⟩ := P964.present H.typ.conv.good A
  obtain ⟨T, hT, hall⟩ := steps_near H hv hη
  have one : ∀ q : ℝ≥0 × F14.Side, ∃ δ : ℝ, 0 < δ ∧ (q.1 ∈ T → sideV (path v) q.2 q.1 < Function.leftLim (sideV (path v) q.2) q.1 → ∀ᶠ j in atTop,
      ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ (n : ℕ) (e : _) (i : ℕ), (callerTrace (p.finite j ω).2.1 d)[n]? = some e →
      e.step = .bridge q.2 i → (detachedCaller (p.finite j ω).2.1 d e).fresh = true → NearStep (p.finite j ω).2.1 (p.scale j) d (path v) q.1 q.2 δ n e →
        Slack (δ * p.scale j) d.eligible e q.2) := fun q => by
    by_cases h : q.1 ∈ T ∧ sideV (path v) q.2 q.1 < Function.leftLim (sideV (path v) q.2) q.1
    · obtain ⟨δ, h1, h2⟩ := time_slack H hv (hcl v hv) (hT _ h.1).1 (hT _ h.1).2 h.2
      exact ⟨δ, h1, fun _ _ => h2⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose δ hδ hev using one
  obtain ⟨κ, hκ, hκ'⟩ := P1159.finset_gap (T ×ˢ {F14.Side.left, F14.Side.right}) δ
  have hκ1 : ∀ t ∈ T, ∀ s, κ ≤ δ (t, s) := fun t ht s => by
    have := hκ' (t, s) (Finset.mem_product.2 ⟨ht, by cases s <;> simp⟩) (hδ _).ne'
    rwa [abs_of_pos (hδ _)] at this
  obtain ⟨r, hr⟩ := inv_small hκ
  have h1 : ∀ᶠ j in atTop, ∀ t ∈ T, ∀ s, sideV (path v) s t < Function.leftLim (sideV (path v) s) t → ∀ d, finiteCaller (p.finite j ω) A = some d →
      ∀ (n : ℕ) (e : _) (i : ℕ), (callerTrace (p.finite j ω).2.1 d)[n]? = some e → e.step = .bridge s i → (detachedCaller (p.finite j ω).2.1 d e).fresh = true →
        NearStep (p.finite j ω).2.1 (p.scale j) d (path v) t s (δ (t, s)) n e → Slack (δ (t, s) * p.scale j) d.eligible e s := by
    refine (Finset.eventually_all T).2 fun t ht => ?_
    have side : ∀ s, ∀ᶠ j in atTop, sideV (path v) s t < Function.leftLim (sideV (path v) s) t → ∀ d, finiteCaller (p.finite j ω) A = some d →
      ∀ (n : ℕ) (e : _) (i : ℕ), (callerTrace (p.finite j ω).2.1 d)[n]? = some e → e.step = .bridge s i → (detachedCaller (p.finite j ω).2.1 d e).fresh = true →
        NearStep (p.finite j ω).2.1 (p.scale j) d (path v) t s (δ (t, s)) n e → Slack (δ (t, s) * p.scale j) d.eligible e s := fun s => by
      by_cases h : sideV (path v) s t < Function.leftLim (sideV (path v) s) t
      · exact (hev (t, s) ht h).mono fun j hj _ => hj
      · exact .of_forall fun j h' => absurd h' h
    filter_upwards [side .left, side .right] with j j1 j2 s
    cases s
    · exact j1
    · exact j2
  refine ⟨r, ?_⟩
  filter_upwards [h1, hall κ hκ, H.good.scale.eventually_gt_atTop 0] with j h1 h2 hP d hd n e he s i hs hi hf
  obtain ⟨t, t1, t2, t3, t4, m, t5, t6⟩ := h2 d hd n e he s i hs hi
  have hk := hκ1 t t1 s
  refine (h1 t t1 s t2 d hd n e i he hs hf ⟨t3.trans hk, fun m hm => le_trans (by linarith) (t4 m hm), m, t5, t6.trans (by linarith)⟩).mono ?_
  exact (hr _ hP.le).trans (mul_le_mul_of_nonneg_right hk hP.le)

end CriticalFK.P2124
