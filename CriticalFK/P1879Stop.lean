import CriticalFK.P1879Fam
import CriticalFK.P1879Near

/-! P1879: a primary caller stopped at a step which stays before the end of the route. These callers are a family (`Fam`): a label on the
stopped disk is the target, and then the slots near it are still there; or it lies on a disk which is cut off later, and then this
disk brings its two neighbours. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48 P1160 P1691 P560 P1697
open P1825 (Arc core)
open P1291 (stopped)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {s : Bool} {a b : List ℕ}

/-- The first label which is present is the target. -/
theorem target_ev (T : Typ p ω) {i : ℕ} (hi : Here (lim p ω s) a i) (hf : ∀ j < i, ¬ Here (lim p ω s) a j) : ∀ᶠ j in atTop, ∀ c,
    finiteCaller (p.finite j ω) (sideAddress s a) = some c → c.target (p.finite j ω).2.1 = c.targetAt (p.finite j ω).2.1 i := by
  obtain ⟨B, hB⟩ := rooted T (sideAddress s a)
  have h1 : (P964.limT (p.limit ω) (sideAddress s a)).2.2.1 i ≠ .inr 1 := by
    rw [(keyed_label T _ i).1, lab_eq]
    intro h
    exact (ne_of_lt hi) (Sum.inr.inj h)
  have h2 : ∀ᶠ j in atTop, ∀ n ∈ Finset.range i, ∀ c, finiteCaller (p.finite j ω) (sideAddress s a) = some c →
      ∃ u, c.targetAt (p.finite j ω).2.1 n = some u ∧ u ∈ c.originalRim ∧ (u ∈ c.disk.boundary ↔ Here (lim p ω s) a n) :=
    (Finset.eventually_all _).2 fun n _ => here_ev T s a n
  filter_upwards [P964.pick_stable T.base.scale T.conv T.keyed hB i, h2, clear_ev T (sideAddress s a)] with j h3 h4 ⟨c', h5, _, h6⟩ c hc
  have hcc := Option.some.inj (hc.symm.trans h5); subst hcc
  have hp : P964.Pick (p.finite j ω).2.1 c i := (h3 c hc).2 h1
  have hx : ∃ i, ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨i, hp⟩
  have hn : Nat.find hx = i := (Nat.find_eq_iff hx).2 ⟨hp, fun n hni ⟨t, t1, t2, _⟩ => by
    obtain ⟨u, u1, -, u2⟩ := h4 n (Finset.mem_range.2 hni) c hc
    cases u1.symm.trans t1
    exact hf n hni (u2.1 ((h6.el t).1 t2).2)⟩
  unfold FanCaller.target
  rw [dite_eq_left hx, hn]

/-- The stopped callers. -/
def Stops (p : PrimaryData Ω) (ω : Ω) (A : S12.Address) (S : ℕ → ℕ) (j : ℕ) (d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)) : Prop :=
  ∃ c z, finiteCaller (p.finite j ω) A = some c ∧
    P872.before (P872.start (p.finite j ω).2.1 c) (callerTrace (p.finite j ω).2.1 c) (S j) = some z ∧ d = stopped c z

/-- Both sides stay long up to the stop. -/
def Long (p : PrimaryData Ω) (ω : Ω) (A : S12.Address) (S : ℕ → ℕ) : Prop := ∃ δ > 0, ∀ᶠ j in atTop, ∀ c,
  finiteCaller (p.finite j ω) A = some c → ∀ n ≤ S j, ∀ q, δ * p.scale j ≤ (P661.callerSides (p.finite j ω).2.1 c n).get q

theorem per_high (T : Typ p ω) (A : S12.Address) : ∃ C > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
    (c.disk.filling.1 : ℝ) ≤ C * p.scale j := by
  obtain ⟨v, hv, -⟩ := P964.present T.conv.good A
  have h1 := P874.length_limit T.base.scale hv (T.base.node A)
    (F := fun j => (((finiteCaller (p.finite j ω) A).map fun c => (c.disk.filling.1 : ℝ)).getD 0) / p.scale j)
    (.of_forall fun j c hc => by simp [hc])
  refine ⟨|(p.limit ω).perimeter A| + 1, by positivity, ?_⟩
  filter_upwards [h1.eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)), T.base.scale.eventually_gt_atTop 0] with j h2 h3 c hc
  rw [hc] at h2
  exact ((div_lt_iff₀ h3).1 h2).le

/-- Labels at close places are close on the birth rim. -/
theorem near_ev (T : Typ p ω) (hb : ¬ Goes (lim p ω s) b) {i m : ℕ} (hi : 0 < ent (lim p ω s) b i) (hm : 0 < ent (lim p ω s) b m) {η : ℝ}
    (hη : |ent (lim p ω s) b i - ent (lim p ω s) b m| < η) {C : ℝ}
    (hC : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s b) = some c → (c.disk.filling.1 : ℝ) ≤ C * p.scale j) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s b) = some c → ∀ g t, c.targetAt (p.finite j ω).2.1 i = some g →
      c.targetAt (p.finite j ω).2.1 m = some t → |(c.originalRim.idxOf g : ℝ) - c.originalRim.idxOf t| ≤ η * (C * p.scale j) := by
  set ζ := (η - |ent (lim p ω s) b i - ent (lim p ω s) b m|) / 2 with hζ
  have hζ0 : 0 < ζ := by rw [hζ]; linarith
  filter_upwards [hC, place_lim T hb hi hζ0, place_lim T hb hm hζ0, clear_ev T (sideAddress s b)] with j h1 h2 h3 ⟨c', h4, h5, _⟩ c hc g t hg ht
  have hcc := Option.some.inj (hc.symm.trans h4); subst hcc
  have hL : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h5
  have h2 := h2 c hc g hg
  have h3 := h3 c hc t ht
  have h6 : |(c.originalRim.idxOf g : ℝ) / c.disk.filling.1 - (c.originalRim.idxOf t : ℝ) / c.disk.filling.1| ≤ η := by
    have e1 := abs_sub_abs_le_abs_sub (0 : ℝ) 0
    rw [abs_lt] at h2 h3
    have h7 := abs_le.1 (le_refl |ent (lim p ω s) b i - ent (lim p ω s) b m|)
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h7.1, h7.2]
  rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL] at h6
  exact h6.trans (mul_le_mul_of_nonneg_left (h1 c hc) ((abs_nonneg _).trans hη.le))

theorem born_child (H : Born (lim p ω s) b a) {k : ℕ} (hk : Goes (lim p ω s) (a ++ [k])) : Born (lim p ω s) b (a ++ [k]) := by
  refine ⟨H.pre.trans ⟨[k], rfl⟩, H.root, fun b' h1 h2 h3 => ?_⟩
  rcases List.prefix_concat_iff.1 h2 with h | h
  · rw [h]; exact hk
  · exact H.goes b' h1 h h3

/-- Near the target. -/
theorem stop_target (T : Typ p ω) (hN : Neat (lim p ω s)) (H : Born (lim p ω s) b a) {S : ℕ → ℕ} (hS : Long p ω (sideAddress s a) S) {m : ℕ}
    (hm : Here (lim p ω s) a m) (hf : ∀ j < m, ¬ Here (lim p ω s) a j) :
    ∃ i i', 0 < ent (lim p ω s) b i ∧ ent (lim p ω s) b i < ent (lim p ω s) b m ∧ ent (lim p ω s) b m < ent (lim p ω s) b i' ∧
      ∀ᶠ j in atTop, ∀ d, Stops p ω (sideAddress s a) S j d → Both' (p.finite j ω).2.1 d i i' := by
  obtain ⟨i₁, i₂, h0, h1, h2, h3⟩ := hN.sharp a b H m
  have h3 : Here (lim p ω s) a i₁ ∧ Here (lim p ω s) a i₂ := by
    rcases h3 with ⟨k1, -, k2⟩ | ⟨-, k, -⟩
    exacts [⟨k1, k2⟩, absurd hm k]
  obtain ⟨δ, hδ, hL⟩ := hS
  obtain ⟨C, hC, hP⟩ := per_high T (sideAddress s b)
  have hη : 0 < δ / C := by positivity
  have hm0 := h0.trans h1
  obtain ⟨i, i3, i4⟩ := (thick_many hN.thick H.root (u := max (ent (lim p ω s) b i₁) (ent (lim p ω s) b m - δ / C)) (v := ent (lim p ω s) b m)
    (h0.le.trans (le_max_left _ _)) (max_lt h1 (by linarith)) (Int.fract_lt_one _).le).nonempty
  obtain ⟨i', i5, i6⟩ := (thick_many hN.thick H.root (u := ent (lim p ω s) b m) (v := min (ent (lim p ω s) b i₂) (ent (lim p ω s) b m + δ / C))
    hm0.le (lt_min h2 (by linarith)) ((min_le_left _ _).trans (Int.fract_lt_one _).le)).nonempty
  have hi0 : 0 < ent (lim p ω s) b i := h0.trans ((le_max_left _ _).trans_lt i3)
  -- one neighbour
  have one : ∀ l, ent (lim p ω s) b i₁ < ent (lim p ω s) b l → ent (lim p ω s) b l < ent (lim p ω s) b i₂ →
      |ent (lim p ω s) b l - ent (lim p ω s) b m| < δ / C → ∀ᶠ j in atTop, ∀ c z g, finiteCaller (p.finite j ω) (sideAddress s a) = some c →
        P872.before (P872.start (p.finite j ω).2.1 c) (callerTrace (p.finite j ω).2.1 c) (S j) = some z →
        c.targetAt (p.finite j ω).2.1 l = some g → g ∈ core z.frame := by
    intro l l1 l2 l3
    obtain ⟨n₁, g1⟩ := gap_ev T H.root h0 l1
    obtain ⟨n₂, g2⟩ := gap_ev T H.root (h0.trans l1) l2
    filter_upwards [hL, near_ev T H.root (h0.trans l1) hm0 l3 hP, g1, g2, kin_ev T H, target_ev T hm hf, here_ev T s a i₁, here_ev T s a i₂,
      here_ev T s a l, here_ev T s a m, T.base.scale.eventually_gt_atTop 0]
      with j q1 q2 q3 q4 ⟨c', c₀, q5, q6, q7⟩ q8 e1 e2 e3 e4 hP c z g hc hz hg
    have hcc := Option.some.inj (hc.symm.trans q5); subst hcc
    have st := same_target (x := (p.finite j ω).2.1) q7.key q7.rim
    obtain ⟨u, u1, u2, u3⟩ := e1 c hc
    obtain ⟨u', u4, u5, u6⟩ := e2 c hc
    obtain ⟨g', g5, g6, -⟩ := e3 c hc
    cases g5.symm.trans hg
    obtain ⟨t, t1, t2, t3⟩ := e4 c hc
    have ht : c.target (p.finite j ω).2.1 = some t := (q8 c hc).trans t1
    have hcv := P964.finite_valid hc
    have d1 := q3 c₀ q6 u g (by rw [← st]; exact u1) (by rw [← st]; exact hg)
    have d2 := q4 c₀ q6 g u' (by rw [← st]; exact hg) (by rw [← st]; exact u4)
    have d3 := q2 c₀ q6 g t (by rw [← st]; exact hg) (by rw [← st]; exact t1)
    rw [← q7.rim] at d1 d2 d3
    have p1 : 0 < p.scale j / ((n₁ : ℝ) + 1) := by positivity
    have p2 : 0 < p.scale j / ((n₂ : ℝ) + 1) := by positivity
    set L := c.disk.boundary.rotate c.sourceIndex with hLd
    have hLn : L.Nodup := List.nodup_rotate.2 (P656.boundary_nodup _ q7.clear.inj)
    obtain ⟨W, gL⟩ := wide_of (r := 0) q7.clear.nodup hLn q7.lined (.inl rfl) u2 u5 g6 (List.mem_rotate.2 (u3.2 h3.1)) (List.mem_rotate.2 (u6.2 h3.2)) le_rfl
      (by linarith) (by linarith)
    have hpos := (W.keep g g6 (by simp)).2
    have hw := start_whole hcv ht q7.clear q7.lined
    have hcore : core (P872.start (p.finite j ω).2.1 c).frame = L.drop 1 := by rw [P1825.core_eq, start_rim hcv ht]
    have gC : g ∈ core (P872.start (p.finite j ω).2.1 c).frame := by
      rw [hcore]
      have h7 := List.getElem?_idxOf gL
      exact List.mem_of_getElem? (i := L.idxOf g - 1) (by rw [List.getElem?_drop, Nat.add_sub_cancel' hpos]; exact h7)
    have tC : t ∈ core (P872.start (p.finite j ω).2.1 c).frame := by
      have h7 := start_target_frame hcv ht
      unfold core
      rw [h7]; simp
    have hd := P1825.arc_dist hw.2 q7.clear.nodup g6 t2 gC tC
    have hδP : δ / C * (C * p.scale j) = δ * p.scale j := by field_simp
    rw [← hd, hδP, abs_le] at d3
    have hfl : ∀ n ≤ S j, ∀ q, ⌊δ * p.scale j⌋₊ ≤ (P661.callerSides (p.finite j ω).2.1 c n).get q := fun n hn q =>
      Nat.floor_le_of_le (q1 c hc n hn q)
    refine stop_near hcv ht hz hfl gC ?_ ?_
    · have h8 : (((core (P872.start (p.finite j ω).2.1 c).frame).idxOf t - (core (P872.start (p.finite j ω).2.1 c).frame).idxOf g : ℕ) : ℝ) ≤ δ * p.scale j := by
        rcases le_total ((core (P872.start (p.finite j ω).2.1 c).frame).idxOf t) ((core (P872.start (p.finite j ω).2.1 c).frame).idxOf g) with h | h
        · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero]; positivity
        · rw [Nat.cast_sub h]; linarith [d3.1]
      have := Nat.le_floor h8
      omega
    · have h8 : (((core (P872.start (p.finite j ω).2.1 c).frame).idxOf g - (core (P872.start (p.finite j ω).2.1 c).frame).idxOf t : ℕ) : ℝ) ≤ δ * p.scale j := by
        rcases le_total ((core (P872.start (p.finite j ω).2.1 c).frame).idxOf g) ((core (P872.start (p.finite j ω).2.1 c).frame).idxOf t) with h | h
        · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero]; positivity
        · rw [Nat.cast_sub h]; linarith [d3.2]
      have := Nat.le_floor h8
      omega
  refine ⟨i, i', hi0, i4, i5, ?_⟩
  have k1 := le_max_left (ent (lim p ω s) b i₁) (ent (lim p ω s) b m - δ / C)
  have k2 := le_max_right (ent (lim p ω s) b i₁) (ent (lim p ω s) b m - δ / C)
  have k3 := min_le_left (ent (lim p ω s) b i₂) (ent (lim p ω s) b m + δ / C)
  have k4 := min_le_right (ent (lim p ω s) b i₂) (ent (lim p ω s) b m + δ / C)
  filter_upwards [one i (by linarith) (by linarith) (by rw [abs_lt]; constructor <;> linarith),
    one i' (by linarith) (by linarith) (by rw [abs_lt]; constructor <;> linarith), kin_ev T H, target_ev T hm hf, here_ev T s a m]
    with j o1 o2 ⟨c', c₀, q5, q6, q7⟩ q8 e4 d ⟨c, z, hc, hz, hd⟩ g g' hg hg'
  subst hd
  have hcc := Option.some.inj (hc.symm.trans q5); subst hcc
  obtain ⟨t, t1, -, -⟩ := e4 c hc
  have ht : c.target (p.finite j ω).2.1 = some t := (q8 c hc).trans t1
  have hcv := P964.finite_valid hc
  refine ⟨core z.frame, ⟨(state_whole hcv ht q7.clear q7.lined hz).2, .inr ⟨z.frame.active, ?_⟩⟩, o1 c z g hc hz hg, o2 c z g' hc hz hg'⟩
  exact (pointed_rim (state_valid hcv ht q7.clear q7.lined hz)).1

/-- **The stopped callers are a family.** -/
theorem fam_stop (T : Typ p ω) (hN : Neat (lim p ω s)) (H : Born (lim p ω s) b a) {S : ℕ → ℕ} (hS : Long p ω (sideAddress s a) S) :
    Fam p ω s b (Stops p ω (sideAddress s a) S) := by
  obtain ⟨m₀, hm, hf, -, hkid⟩ := hN.labels.target a
  -- the caller has a target
  have base : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s a) = some c →
      ∃ t c₀, c.target (p.finite j ω).2.1 = some t ∧ finiteCaller (p.finite j ω) (sideAddress s b) = some c₀ ∧ Kin (p.finite j ω).2.1 c c₀ := by
    filter_upwards [kin_ev T H, target_ev T hm hf, here_ev T s a m₀] with j ⟨c', c₀, q5, q6, q7⟩ q8 e4 c hc
    have hcc := Option.some.inj (hc.symm.trans q5); subst hcc
    obtain ⟨t, t1, -, -⟩ := e4 c hc
    exact ⟨t, c₀, (q8 c hc).trans t1, q6, q7⟩
  refine ⟨H.root, ?_, fun m => ?_, ?_⟩
  · filter_upwards [base] with j hj d ⟨c, z, hc, hz, hd⟩
    subst hd
    obtain ⟨t, c₀, ht, q6, q7⟩ := hj c hc
    exact ⟨(pointed_rim (state_valid (P964.finite_valid hc) ht q7.clear q7.lined hz)).2.2, c₀, q6, q7.key, q7.rim⟩
  · by_cases hmh : Here (lim p ω s) a m
    · by_cases hm0 : m = m₀
      · subst hm0
        obtain ⟨i, i', h1, h2, h3, h4⟩ := stop_target T hN H hS hm hf
        exact ⟨i, i', h1, h2, h3, h4.mono fun j hj d hd _ _ _ => hj d hd⟩
      · obtain ⟨k, ⟨k1, k2⟩, -⟩ := hkid m hm0 hmh
        have H' := born_child H k1
        obtain ⟨i, i', h0, h1, h2, h3⟩ := hN.sharp _ b H' m
        have h3 : Here (lim p ω s) (a ++ [k]) i ∧ Here (lim p ω s) (a ++ [k]) i' := by
          rcases h3 with ⟨k1, -, k2⟩ | ⟨-, k, -⟩
          exacts [⟨k1, k2⟩, absurd k2 k]
        refine ⟨i, i', h0, h1, h2, ?_⟩
        obtain ⟨v, hv, -⟩ := P964.present T.conv.good (sideAddress s a)
        obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step T.base (full_of T) hv k
        rw [show P873.child (sideAddress s a) k = sideAddress s (a ++ [k]) from childAddress_side s _ k] at hk
        filter_upwards [base, hk, fresh_ev T s (a ++ [k]), here_ev T s (a ++ [k]) m, here_ev T s (a ++ [k]) i, here_ev T s (a ++ [k]) i']
          with j hj ⟨e, c', q4, q5, q6⟩ hf e1 e2 e3 d ⟨c, z, hc, hz, hd⟩ t ht hb g g' hg hg'
        subst hd
        have hcc := Option.some.inj (hc.symm.trans q5); subst hcc
        obtain ⟨t₀, c₀, ht0, -, q7⟩ := hj c hc
        have hcv := P964.finite_valid hc
        have hfr := (hf _ q6).2 k1
        have he : (callerTrace (p.finite j ω).2.1 c)[I j]? = some e := by simpa [requestTrace, hc] using q4
        obtain ⟨-, -, w1, w2⟩ := child_lined hcv ht0 q7.clear q7.lined (List.mem_of_getElem? he) hfr
        have st := same_target (x := (p.finite j ω).2.1) w1 w2
        obtain ⟨u, u1, u2, u3⟩ := e1 _ q6
        obtain ⟨u', u4, u5, u6⟩ := e2 _ q6
        obtain ⟨u'', u7, u8, u9⟩ := e3 _ q6
        rw [st] at u1 u4 u7
        rw [w2] at u5 u8
        rw [P505.detachedCaller_disk] at u3 u6 u9
        cases u1.symm.trans (show c.targetAt (p.finite j ω).2.1 m = some t from ht)
        cases u4.symm.trans (show c.targetAt (p.finite j ω).2.1 i = some g from hg)
        cases u7.symm.trans (show c.targetAt (p.finite j ω).2.1 i' = some g' from hg')
        have hle : S j ≤ I j := by
          by_contra hn
          exact stop_before hcv ht0 q7.clear q7.lined hz he (not_le.1 hn) (u3.2 k2) hb
        refine ⟨core z.frame, ⟨(state_whole hcv ht0 q7.clear q7.lined hz).2, .inr ⟨z.frame.active, ?_⟩⟩,
          stop_after hcv ht0 q7.clear q7.lined hz he hle hfr u5 (u6.2 h3.1), stop_after hcv ht0 q7.clear q7.lined hz he hle hfr u8 (u9.2 h3.2)⟩
        exact (pointed_rim (state_valid hcv ht0 q7.clear q7.lined hz)).1
    · obtain ⟨i, i', h0, h1, h2, -⟩ := hN.sharp a b H m
      refine ⟨i, i', h0, h1, h2, ?_⟩
      filter_upwards [base, here_ev T s a m] with j hj e1 d ⟨c, z, hc, hz, hd⟩ t ht hb
      subst hd
      obtain ⟨t₀, c₀, ht0, -, q7⟩ := hj c hc
      obtain ⟨u, u1, u2, u3⟩ := e1 c hc
      cases u1.symm.trans (show c.targetAt (p.finite j ω).2.1 m = some t from ht)
      exact absurd (u3.1 (stop_up (P964.finite_valid hc) ht0 q7.clear q7.lined hz u2 hb)) hmh
  · obtain ⟨i, i', h1, h2, h3, h4⟩ := stop_target T hN H hS hm hf
    exact ⟨i, i', h1, h2.trans h3, h4⟩

end CriticalFK.P1879
