import CriticalFK.P1938Base
import CriticalFK.P1938Seq
import CriticalFK.P1884Birth

/-! P1938: **`P1885.Gap7`**. An end of a consumer of a caller below a child has a place on the rim of this child which is seen from above; so it is the first or last slot of the rim
(only for the slot below the new active slot), or far from both (`below`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1938
open I01 S08 P965 P1645 P1647 P1338
open P1649 (On IsA IsT Bd Rim)
open P1884 (Smp Op)
open P1885 (Site Falls CEnd SEnd Ty Plc Suc Nxt Pair)
open P1801 (IsEnd Work)
open P866 (rim)
open P873 (child)
open P865 (Under Occurs)
open P1793 (sd)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i k : ℕ} {r : MosaicRequest}

/-- **An end of a consumer of the same caller** which is new on the side `k` is not the slot below the active slot; above the last label it is a paired slot. -/
theorem same (Z : Site p ω m c) (h : Op c n i r) (hk : k = 0 ∨ k = 1) : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → ∀ g e,
    On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → ¬ Bd (p.finite j ω) n (TT p ω m c i j) e → CEnd c (p.finite j ω) (p.scale j) m n e →
      g + 1 ≠ sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) ∧
      (g = low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) (sd k) + 1 → Ty c (p.finite j ω) (p.scale j) m e (decide (k = 0))) := by
  have hn := here_of Z h
  have a1 := rd_last Z h (sd k)
  have a2 := rd_low Z h (sd k)
  have H1 : ∀ᶠ j in atTop, ∀ i' r', (P865.reqs c)[i']? = some r' → r'.address = n → P866.moves r' = true →
      (sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) : ℤ) ≠ sideLen (p.finite j ω) n (TT p ω m c i' j) (sd k) + 1 ∧
      (low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) (sd k) : ℤ) ≠ sideLen (p.finite j ω) n (TT p ω m c i' j) (sd k) + (-1) := by
    refine P1885.all_reqs fun i' r' hi' => ?_
    by_cases ha : r'.address = n
    swap
    · exact .of_forall fun j h => (ha h).elim
    by_cases hm : P866.moves r' = true
    swap
    · exact .of_forall fun j _ h => (hm h).elim
    have b1 := rd_first Z hi' ha hm (sd k)
    filter_upwards [sp_ne (rd_sp Z hn a1 b1) (C := 1) (by omega), sp_ne (rd_sp Z hn a2 b1) (C := -1) (by omega)] with j h1 h2 _ _
    exact ⟨h1, h2⟩
  have H2 : ∀ᶠ j in atTop, ∀ i' r', (P865.reqs c)[i']? = some r' → Op c n i' r' →
      (sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) : ℤ) ≠ low (p.finite j ω) n (TT p ω m c i' j) (UU p ω m c i' j) (sd k) + 1 ∧
      (low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) (sd k) : ℤ) ≠ low (p.finite j ω) n (TT p ω m c i' j) (UU p ω m c i' j) (sd k) + (-1) ∧
      (sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) : ℤ) ≠ sideLen (p.finite j ω) n (UU p ω m c i' j) (sd k) + 2 := by
    refine P1885.all_reqs fun i' r' hi' => ?_
    by_cases ho : Op c n i' r'
    swap
    · exact .of_forall fun j h => (ho h).elim
    have b1 := rd_low Z ho (sd k)
    have b2 := rd_last Z ho (sd k)
    filter_upwards [sp_ne (rd_sp Z hn a1 b1) (C := 1) (by omega), sp_ne (rd_sp Z hn a2 b1) (C := -1) (by omega), sp_ne (rd_sp Z hn a1 b2) (C := 2) (by omega)] with j h1 h2 h3 _
    exact ⟨h1, h2, h3⟩
  filter_upwards [H1, H2, sp_ne (rd_zero Z hn a1) (C := 1) (by omega), P1885.place_ev Z] with j h1 h2 h3 h4 hj g e ho hT he
  rcases own_place (A := Z.smp hj) h hk ho hT (h4 hj n e he) with ⟨i', r', w, q⟩ | ⟨i', r', w, q⟩ | ⟨i', r', w, q, t⟩ | q
  · have := h1 i' r' w.1 w.2.1 w.2.2.1
    have q : g = sideLen (p.finite j ω) n (TT p ω m c i' j) (sd k) := q
    exact ⟨fun h => by omega, fun h => by omega⟩
  · have := h2 i' r' w.1 w
    have q : g = low (p.finite j ω) n (TT p ω m c i' j) (UU p ω m c i' j) (sd k) := q
    exact ⟨fun h => by omega, fun h => by omega⟩
  · have := h2 i' r' w.1 w
    have q : g = sideLen (p.finite j ω) n (UU p ω m c i' j) (sd k) + 1 := q
    exact ⟨fun h => by omega, fun _ => t⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

/-- **An end of a consumer below a child** has a height which is no reading plus 1, and if it is a reading minus 1, it is the first (left) or last (right) slot of the rim. -/
theorem below (Z : Site p ω m c) (F : Falls p ω m c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) {u : ℕ} (hub : Under (child n u) b) (hob : Occurs (P865.reqs c) b)
    {G : ℕ → ℤ} (hG : Rd p ω m c n (sd k) G) {C : ℤ} (hC : C = 1 ∨ C = -1) {Q : ℕ → Prop} {e : ℕ → ℕ} (hQ : ∃ᶠ j in atTop, Q j)
    (H : ∀ j, Q j → c.Realized (p.finite j ω) (p.scale j) m ∧ ∃ g, On (p.finite j ω) n (UU p ω m c i j) (sd k) g (e j) ∧ (g : ℤ) = G j + C ∧
      CEnd c (p.finite j ω) (p.scale j) m b (e j) ∧ e j ∈ rim (p.finite j ω) (child n u)) :
    C = -1 ∧ ∃ᶠ j in atTop, Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) (decide (k = 1)) := by
  have hn := here_of Z h
  have hS := Z.steady
  have hK := hob.up hub
  obtain ⟨j0, q0⟩ := hQ.exists
  obtain ⟨hj0, g0, o0, -, -, v0⟩ := H j0 q0
  obtain ⟨i1, r1, h1, hr1, hB⟩ := P1884.born_op hS Z.normal.chains hK h.occ (Z.smp hj0)
  obtain ⟨ev0, -, κ0, t1, t2, -⟩ := kid_spot (A := Z.smp hj0) h hr o0 h1 hr1 (hB _).2 v0
  have data := fun j (hj : c.Realized (p.finite j ω) (p.scale j) m) => kid_data (A := Z.smp hj0) hS h1 hr1 (Z.smp hj) (hB _) t1 t2
  -- the lengths of the side before and after the bridge
  set L : ℕ → ℤ := fun j => (sideLen (p.finite j ω) n (TT p ω m c i1 j) (sd k) : ℤ) with hL
  set K : ℕ → ℤ := fun j => (sideLen (p.finite j ω) n (UU p ω m c i1 j) (sd k) : ℤ) with hK'
  have rL : Rd p ω m c n (sd k) L := rd_first Z h1.1 h1.2.1 h1.moves _
  have rK : Rd p ω m c n (sd k) K := rd_last Z h1 _
  have len : ∀ᶠ j in atTop, rimLen (p.finite j ω) (child n u) = L j - K j - 2 := Z.real.mono fun j hj => by
    obtain ⟨-, -, κ, -, -, -, -, -, -, k1, k2⟩ := data j hj
    have k1 : rimLen (p.finite j ω) (child n u) = κ := k1
    have k2 : κ + 2 + sideLen (p.finite j ω) n (UU p ω m c i1 j) (sd k) = sideLen (p.finite j ω) n (TT p ω m c i1 j) (sd k) := k2
    simp only [hL, hK']; omega
  have P : P1680.Parent p ω c.key.requests m n (child n u) := by
    obtain ⟨t, -, ht⟩ := first_cut Z h1.1 h1.2.1 h1.moves
    refine ⟨i1, r1, h1.1, h1.2.1, hr1, Z.real.mono fun j hj => ?_⟩
    obtain ⟨z, ev, κ, d, k1, k2, k3, k4, k5, -⟩ := data j hj
    have a1 := (P865.jump_step h1.1 hr1 ((Z.smp hj).valid h1.1)).1
    rw [h1.2.1] at a1
    have a2 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n (.beforeJump i1) = (Z.smp hj).T i1 := by
      have a1 : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n i1 = some ((Z.smp hj).T i1) := a1
      simp only [requestStep, a1, Option.getD_some]
    exact ⟨z, ev, _, κ, ⟨⟨by rw [a2]; exact k1, by rw [a2]; exact k2⟩, d, k4, k5⟩, k3⟩
  have spot : ∀ j, Q j → ∃ q, Rim (p.finite j ω) (child n u) q (e j) ∧ (q : ℤ) < rimLen (p.finite j ω) (child n u) ∧ (sd k = .left → (q : ℤ) = L j - 1 - (G j + C)) ∧
      (sd k = .right → (q : ℤ) = G j + C - K j - 2) ∧ G j + C + 1 ≤ L j ∧ K j + 2 ≤ G j + C := fun j hq => by
    obtain ⟨hj, g, o, hg, -, v⟩ := H j hq
    obtain ⟨-, q, κ, -, -, k1, k2, k3, k4, k5, k6⟩ := kid_spot (A := Z.smp hj) h hr o h1 hr1 (hB _).2 v
    have k2 : rimLen (p.finite j ω) (child n u) = κ := k2
    have k4 : κ + 2 + sideLen (p.finite j ω) n (UU p ω m c i1 j) (sd k) = sideLen (p.finite j ω) n (TT p ω m c i1 j) (sd k) := k4
    have k5 : sd k = .left → q + g + 1 = sideLen (p.finite j ω) n (TT p ω m c i1 j) (sd k) := k5
    have k6 : sd k = .right → q + sideLen (p.finite j ω) n (UU p ω m c i1 j) (sd k) + 2 = g := k6
    have e1 : L j = (sideLen (p.finite j ω) n (TT p ω m c i1 j) (sd k) : ℤ) := rfl
    have e2 : K j = (sideLen (p.finite j ω) n (UU p ω m c i1 j) (sd k) : ℤ) := rfl
    refine ⟨q, k1, by omega, fun hs => ?_, fun hs => ?_, ?_⟩
    · have := k5 hs; omega
    · have := k6 hs; omega
    · cases hs : sd k with
      | left => have := k5 hs; omega
      | right => have := k6 hs; omega
  have cend : ∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j) := .of_forall fun j hq => by
    obtain ⟨-, _, -, -, h, -⟩ := H j hq; exact h
  have up : ∀ y, KK p ω c.key.requests m n y → KK p ω c.key.requests m (child n u) y := fun y hy => by
    obtain ⟨i, r, hr, ha, hj, hb⟩ := P
    exact .up hr ha hj hy hb
  have farK := far (rd_sp Z hn hG rK) (D := 2 - C) (by omega) (hQ.mono fun j hq => by obtain ⟨-, -, -, -, -, -, h⟩ := spot j hq; omega)
  -- far from both ends is impossible
  have no : ¬ ∀ N, ∀ᶠ j in atTop, G j + N ≤ L j := fun farL => by
    cases hs : sd k with
    | left =>
      have ky : KK p ω c.key.requests m n fun j => L j - 1 - (G j + C) := (rL.kk.subc 1).sub (hG.kk.addc C)
      refine F.deep (child n u) b Q e hub hQ cend _ (up _ ky) (.up Z.good.line.ready P ky) (.of_forall fun j hq => ?_) ?_ ?_
      · obtain ⟨q, k1, -, k2, -⟩ := spot j hq; exact ⟨q, k1, k2 hs⟩
      · exact tendsto_atTop.2 fun N => (farL (N + 1 + C)).mono fun j hj => by omega
      · refine tendsto_atTop.2 fun N => ?_
        filter_upwards [len, farK (N + 1 - C)] with j a1 a2; omega
    | right =>
      have ky : KK p ω c.key.requests m n fun j => G j + C - K j - 2 := ((hG.kk.addc C).sub rK.kk).subc 2
      refine F.deep (child n u) b Q e hub hQ cend _ (up _ ky) (.up Z.good.line.ready P ky) (.of_forall fun j hq => ?_) ?_ ?_
      · obtain ⟨q, k1, -, -, k2, -⟩ := spot j hq; exact ⟨q, k1, k2 hs⟩
      · exact tendsto_atTop.2 fun N => (farK (N + 2 - C)).mono fun j hj => by omega
      · refine tendsto_atTop.2 fun N => ?_
        filter_upwards [len, farL (N + C)] with j a1 a2; omega
  have eqL : ∀ᶠ j in atTop, L j = G j := by
    rcases (rd_sp Z hn rL hG).cases with h2 | h2 | h2
    · exact h2
    · exact (no h2).elim
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually (h2 1)).exists
      obtain ⟨-, -, -, -, -, a2, -⟩ := spot j hq; omega
  have hC' : C = -1 := by
    refine hC.resolve_left fun h0 => ?_
    obtain ⟨j, hq, a1⟩ := (hQ.and_eventually eqL).exists
    obtain ⟨-, -, -, -, -, a2, -⟩ := spot j hq; omega
  refine ⟨hC', ?_⟩
  rcases hk with rfl | rfl
  · refine F.low (child n u) b Q e hub hQ cend 0 (eqL.mono fun j hj hq => ?_)
    obtain ⟨q, k1, -, k2, -⟩ := spot j hq
    have := k2 rfl
    obtain rfl : q = 0 := by omega
    exact k1
  · refine F.high (child n u) b Q e hub hQ cend 0 ?_
    filter_upwards [eqL, len] with j hj hl hq
    obtain ⟨q, k1, -, -, k2, -⟩ := spot j hq
    have := k2 rfl
    exact ⟨q, k1, by push_cast; omega⟩

/-- `below` at all samples from some size on, for all callers. -/
theorem below_ev (Z : Site p ω m c) (F : Falls p ω m c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) {G : ℕ → ℤ} (hG : Rd p ω m c n (sd k) G) {C : ℤ} (hC : C = 1 ∨ C = -1) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → ∀ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' → ∀ u, Under (child n u) r'.address → Occurs (P865.reqs c) r'.address →
      ∀ g e, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → (g : ℤ) = G j + C → CEnd c (p.finite j ω) (p.scale j) m r'.address e → e ∈ rim (p.finite j ω) (child n u) →
        C = -1 ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1)) := by
  have key : ∀ᶠ j in atTop, ∀ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' → c.Realized (p.finite j ω) (p.scale j) m → ∀ u, Under (child n u) r'.address → Occurs (P865.reqs c) r'.address →
      ∀ g e, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → (g : ℤ) = G j + C → CEnd c (p.finite j ω) (p.scale j) m r'.address e → e ∈ rim (p.finite j ω) (child n u) →
        C = -1 ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1)) := by
    refine P1885.all_reqs fun i' r' _ => ?_
    by_cases hu : ∃ u, Under (child n u) r'.address
    swap
    · exact .of_forall fun j _ u hu' => (hu ⟨u, hu'⟩).elim
    obtain ⟨u, hu⟩ := hu
    by_contra hne
    let R : ℕ → ℕ → Prop := fun j e => c.Realized (p.finite j ω) (p.scale j) m ∧ ∃ g, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e ∧ (g : ℤ) = G j + C ∧
      CEnd c (p.finite j ω) (p.scale j) m r'.address e ∧ e ∈ rim (p.finite j ω) (child n u) ∧ Occurs (P865.reqs c) r'.address ∧
        ¬ (C = -1 ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1)))
    have hQ : ∃ᶠ j in atTop, ∃ e, R j e := (not_eventually.1 hne).mono fun j hj => by
      push Not at hj
      obtain ⟨h1, u', h2, h3, g, e, h4, h5, h6, h7, h8⟩ := hj
      obtain rfl : u = u' := P865.child_inj (by
        have a1 := hu.length.2; have a2 := h2.length.2
        rw [P873.child_length] at a1 a2
        rw [← a1, ← a2])
      exact ⟨e, h1, g, h4, h5, h6, h7, h3, fun h => h8 h.1 h.2⟩
    let e : ℕ → ℕ := fun j => if h : ∃ e, R j e then h.choose else 0
    have he : ∀ j, (∃ e, R j e) → R j (e j) := fun j h => by simp only [e, dite_eq_left h]; exact h.choose_spec
    obtain ⟨j1, hj1⟩ := hQ.exists
    obtain ⟨-, _, -, -, -, -, hob, -⟩ := he j1 hj1
    obtain ⟨h1, h2⟩ := below Z F h hr hk hu hob hG hC (e := e) hQ fun j hj => by
      obtain ⟨a1, g, a2, a3, a4, a5, -⟩ := he j hj
      exact ⟨a1, g, a2, a3, a4, a5⟩
    obtain ⟨j, hj, h3⟩ := h2.exists
    obtain ⟨-, g, -, -, -, -, -, a⟩ := he j hj
    exact a ⟨h1, h3⟩
  exact key.mono fun j hj h1 i' r' hi' => hj i' r' hi' h1

/-- **The seventh piece.** -/
theorem Gap7_of : CriticalFK.P1885.Gap7 := by
  intro Ω _ p ω m c Z F s hs ho hsw
  obtain ⟨i, o, k⟩ := s
  obtain rfl : o = true := ho
  obtain ⟨n, t, u, hi⟩ := hsw
  have hk : k = 0 ∨ k = 1 := (P1801.port_shape hs).2
  have h : Op c n i (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have hn := here_of Z h
  have a1 := rd_last Z h (sd k)
  have a2 := rd_low Z h (sd k)
  filter_upwards [Z.real, P1885.place_ev Z, P1885.no_old Z hi, sp_ne (rd_sp Z hn a1 a2) (C := 1) (by omega), same Z h hk, below_ev Z F h rfl hk a1 (.inr rfl),
    below_ev Z F h rfl hk a2 (.inl rfl)] with j hj h1 h2 h3 h4 h5 h6
  -- the two neighbours in the order of their positions
  have key : ∀ x y, Nxt c (p.finite j ω) (p.scale j) m (i, true, k) x y → IsEnd c (p.finite j ω) (p.scale j) m x → IsEnd c (p.finite j ω) (p.scale j) m y →
      (SEnd c (p.finite j ω) (p.scale j) m x ∨ SEnd c (p.finite j ω) (p.scale j) m y) →
        Ty c (p.finite j ω) (p.scale j) m y (decide (k = 1)) ∨ Ty c (p.finite j ω) (p.scale j) m x (decide (k = 0)) := by
    intro x y hN hx hy hE
    have mem : x ∈ (Z.smp hj).L (i, true, k) ∧ y ∈ (Z.smp hj).L (i, true, k) := by
      obtain ⟨a, b, q1, q2, -⟩ := hN; exact ⟨P1884.lab (A := Z.smp hj) q1, P1884.lab (A := Z.smp hj) q2⟩
    have fall : ∀ {b e}, CEnd c (p.finite j ω) (p.scale j) m b e → e ∈ (Z.smp hj).L (i, true, k) → ¬ Bd (p.finite j ω) n (TT p ω m c i j) e → Bd (p.finite j ω) n (UU p ω m c i j) e →
        b = n ∨ ∃ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' ∧ r'.address = b ∧ Occurs (P865.reqs c) b ∧ ∃ u, Under (child n u) b ∧ e ∈ rim (p.finite j ω) (child n u) := by
      intro b e he hm hT hU
      have hp := h1 hj b e he
      refine (split (A := Z.smp hj) Z.steady Z.normal.chains Z.joint h rfl hs hm hT hU hp).imp id fun hu => ?_
      obtain ⟨i', r', -, -, q1, q2, -⟩ := id he
      exact ⟨i', r', q1, q2, (liv_of Z.steady Z.normal.chains hp).2, hu⟩
    have HA := (h.states (Z.smp hj)).1
    rcases pair_cases (Z.smp hj) Z.joint h rfl hk hs h2 (fun q => h3 (by
        have q : low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) (sd k) + 1 = sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) := q
        omega)) hN hx hy hE with ⟨g, q1, q2, q3, b, q4⟩ | ⟨g, q1, q2, q3, b, q4⟩
    · left
      have q2 : g + 1 = sideLen (p.finite j ω) n (UU p ω m c i j) (sd k) := q2
      rcases fall q4 mem.2 q3 (q1.bd HA) with rfl | ⟨i', r', w1, rfl, w2, u, w3, w4⟩
      · exact ((h4 hj g y q1 q3 q4).1 q2).elim
      · exact (h5 hj i' r' w1 u w3 w2 g y q1 (by omega) q4 w4).2
    · right
      have q2 : g = low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) (sd k) + 1 := q2
      rcases fall q4 mem.1 q3 (q1.bd HA) with rfl | ⟨i', r', w1, rfl, w2, u, w3, w4⟩
      · exact (h4 hj g x q1 q3 q4).2 q2
      · exact absurd (h6 hj i' r' w1 u w3 w2 g x q1 (by omega) q4 w4).1 (by omega)
  have fin : ∀ v w, Suc c (p.finite j ω) (p.scale j) m (i, true, k) v w → IsEnd c (p.finite j ω) (p.scale j) m v → IsEnd c (p.finite j ω) (p.scale j) m w →
      (SEnd c (p.finite j ω) (p.scale j) m v ∨ SEnd c (p.finite j ω) (p.scale j) m w) → Ty c (p.finite j ω) (p.scale j) m v true ∨ Ty c (p.finite j ω) (p.scale j) m w false := by
    intro v w hvw hv hw hE
    rcases hk with rfl | rfl
    · exact (key v w hvw hv hw hE).symm
    · exact key w v hvw hw hv hE.symm
  have se : ∀ {e}, SEnd c (p.finite j ω) (p.scale j) m e → IsEnd c (p.finite j ω) (p.scale j) m e := fun ⟨q, q1, _, q2⟩ => ⟨q, q1, q2⟩
  exact ⟨fun v w hvw hv hw => fin v w hvw (se hv) hw (.inl hv), fun v w hvw hv hw => fin v w hvw hv (se hw) (.inr hw)⟩

end CriticalFK.P1938
#print axioms CriticalFK.P1938.Gap7_of
