import CriticalFK.P1938
import CriticalFK.P1933Line

/-! P1939 (`P1885.Gap8`), **ends which stand on a side after an operation**, for any operation (a sweep or a designated jump). The height `y` is a reading minus 1 (`some true`), a reading
plus 1 (`some false`), or far from all readings (`Near`). An end of the same caller is then a paired slot (`own8`); an end below a child is the first or last slot of the rim (`kid8`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P965 P1645 P1647 P1338 P1938
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op off_new op_apart op_lt jump_U)
open P1885 (Site Falls CEnd SEnd Ty Plc Liv)
open P1801 (IsEnd Work prts)
open P866 (rim Steady)
open P873 (child)
open P865 (Under Occurs)
open P1514 (birthStep)
open P1793 (sd)

section one
variable {c : FiniteChartCode} {A : Smp c} {e g : ℕ} {n b : S12.Address} {i j : ℕ} {r r' : MosaicRequest}

/-- The caller of the consumer: the same one, or one below a child to which the slot goes. -/
theorem split8 (hS : Steady c) (hN : P865.Chains c) (h : Op c n i r) (hT : ¬ Bd A.x n (A.T i) e) (hU : Bd A.x n (A.U i) e) (he : Plc A b e) :
    b = n ∨ ∃ u, Under (child n u) b ∧ e ∈ rim A.x (child n u) := by
  obtain ⟨l, o⟩ := liv_of hS hN he
  rcases P1514.under_strict (P1933.under_op hS A h hT hU o l) with h1 | ⟨u, h1⟩
  · exact .inl h1.symm
  · obtain ⟨⟨d, hd⟩, hl⟩ := P1933.liv_lies hS A l
    exact .inr ⟨u, h1, P1933.pass_child h1 hd hl ⟨_, hU⟩⟩

/-- `P1938.kid_spot` for any operation. -/
theorem kid_spot8 (h : Op c n i r) {σ : F14.Side} (ho : On A.x n (A.U i) σ g e) {u : ℕ} (hj : Op c n j r') (hr' : r'.isJump = true)
    (hB : A.T j = birthStep A.x n u) (hv : e ∈ rim A.x (child n u)) :
    ∃ ev p κ, (mosaicTrace A.x n)[A.T j]? = some ev ∧ ev.step = .bridge σ κ ∧ Rim A.x (child n u) p e ∧ P965.rimLen A.x (child n u) = κ ∧ p < κ ∧
      κ + 2 + P965.sideLen A.x n (A.U j) σ = P965.sideLen A.x n (A.T j) σ ∧ (σ = .left → p + g + 1 = P965.sideLen A.x n (A.T j) σ) ∧ (σ = .right → p + P965.sideLen A.x n (A.U j) σ + 2 = g) := by
  obtain ⟨H, hlt, sT, sU⟩ := h.states A
  have hU := ho.bd H
  obtain ⟨d, hd, -⟩ := P1804.caller_of_rim hv
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  obtain ⟨ev, h1, h2, h3, h4⟩ := P1649.child_rel H ⟨d, hd⟩
  rw [← hB] at h1 h2 h4
  have hUj := jump_U A hj hr'
  have hle : A.U i ≤ A.T j := by
    by_contra hne
    exact (h2 e hp.lies).2 (A.U i) (by omega) hU
  cases hs : ev.step with
  | face τ runs => exact (h3 τ runs hs _ _ hp.lies hU).elim
  | bridge τ κ =>
    obtain ⟨k1, k2, k3, k4⟩ := h4 τ κ hs
    obtain ⟨k5, k6⟩ := (k4 p e).1 hp
    obtain ⟨k7, k8⟩ := k6.old H hle sU
    obtain ⟨rfl, k9⟩ := ho.uniq H (k8 (k7.1 hU))
    rw [← hUj] at k2
    refine ⟨ev, p, κ, h1, hs, hp, ?_, k5, by omega, fun hσ => ?_, fun hσ => ?_⟩
    · rw [P965.rimLen, hd]; simp [k3 d hd]
    · rw [ite_eq_left hσ] at k9; omega
    · rw [ite_eq_right (by rw [hσ]; simp)] at k9; omega
end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i k : ℕ} {r : MosaicRequest} {σ : F14.Side}

/-- A least length, or 0. -/
def Rd0 (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (σ : F14.Side) (R : ℕ → ℤ) : Prop := Rd p ω m c n σ R ∨ R = fun _ => 0

/-- **How a height stands to the readings of its side.** -/
def Near (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (σ : F14.Side) (o : Option Bool) (y : ℕ → ℤ) : Prop :=
  ∀ R, Rd0 p ω m c n σ R → (o = some true ∧ ∀ᶠ j in atTop, y j = R j - 1) ∨ (o = some false ∧ ∀ᶠ j in atTop, y j = R j + 1) ∨ (∀ N : ℤ, ∀ᶠ j in atTop, y j + N ≤ R j) ∨
    ∀ N : ℤ, ∀ᶠ j in atTop, R j + N ≤ y j

theorem near_rd (Z : Site p ω m c) (hn : Here p ω n) {G : ℕ → ℤ} (hG : Rd p ω m c n σ G) (δ : Bool) : Near p ω m c n σ (some δ) fun j => G j + if δ then -1 else 1 := by
  intro R hR
  have H : Sp G R := by
    rcases hR with hR | rfl
    · exact rd_sp Z hn hG hR
    · exact rd_zero Z hn hG
  rcases H.cases with h | h | h
  · cases δ
    · exact .inr (.inl ⟨rfl, h.mono fun j hj => by dsimp only; rw [hj]; rfl⟩)
    · exact .inl ⟨rfl, h.mono fun j hj => by dsimp only; rw [hj]; rfl⟩
  · exact .inr (.inr (.inr fun N => (h (N + 1)).mono fun j hj => by dsimp only; split_ifs <;> omega))
  · exact .inr (.inr (.inl fun N => (h (N + 1)).mono fun j hj => by dsimp only; split_ifs <;> omega))

theorem Near.ne {o : Option Bool} {y R : ℕ → ℤ} (H : Near p ω m c n σ o y) (hR : Rd0 p ω m c n σ R) : ∀ᶠ j in atTop, y j ≠ R j ∧ (y j = R j + 1 → o = some false) := by
  rcases H R hR with ⟨-, h⟩ | ⟨rfl, h⟩ | h | h
  · exact h.mono fun j hj => ⟨by omega, fun h => by omega⟩
  · exact h.mono fun j hj => ⟨by omega, fun _ => rfl⟩
  · exact (h 1).mono fun j hj => ⟨by omega, fun h => by omega⟩
  · exact (h 2).mono fun j hj => ⟨by omega, fun h => by omega⟩

/-- **An end of the same caller** is a paired slot. -/
theorem own8 (Z : Site p ω m c) (h : Op c n i r) (hk : k = 0 ∨ k = 1) {o : Option Bool} {y : ℕ → ℤ} (hy : Near p ω m c n (sd k) o y) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → ∀ g e, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → (g : ℤ) = y j → ¬ Bd (p.finite j ω) n (TT p ω m c i j) e →
      CEnd c (p.finite j ω) (p.scale j) m n e → o = some false ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 0)) := by
  have H1 : ∀ᶠ j in atTop, ∀ i' r', (P865.reqs c)[i']? = some r' → r'.address = n → P866.moves r' = true → y j ≠ sideLen (p.finite j ω) n (TT p ω m c i' j) (sd k) := by
    refine P1885.all_reqs fun i' r' hi' => ?_
    by_cases ha : r'.address = n
    swap
    · exact .of_forall fun j h => (ha h).elim
    by_cases hm : P866.moves r' = true
    swap
    · exact .of_forall fun j _ h => (hm h).elim
    exact (hy.ne (.inl (rd_first Z hi' ha hm (sd k)))).mono fun j hj _ _ => hj.1
  have H2 : ∀ᶠ j in atTop, ∀ i' r', (P865.reqs c)[i']? = some r' → Op c n i' r' →
      y j ≠ low (p.finite j ω) n (TT p ω m c i' j) (UU p ω m c i' j) (sd k) ∧ (y j = sideLen (p.finite j ω) n (UU p ω m c i' j) (sd k) + 1 → o = some false) := by
    refine P1885.all_reqs fun i' r' hi' => ?_
    by_cases ho : Op c n i' r'
    swap
    · exact .of_forall fun j h => (ho h).elim
    filter_upwards [hy.ne (.inl (rd_low Z ho (sd k))), hy.ne (.inl (rd_last Z ho (sd k)))] with j h1 h2 _
    exact ⟨h1.1, h2.2⟩
  filter_upwards [H1, H2, hy.ne (.inr rfl), P1885.place_ev Z] with j h1 h2 h3 h4 hj g e ho hg hT he
  rcases own_place (A := Z.smp hj) h hk ho hT (h4 hj n e he) with ⟨i', r', w, q⟩ | ⟨i', r', w, q⟩ | ⟨i', r', w, q, t⟩ | q
  · have q : g = sideLen (p.finite j ω) n (TT p ω m c i' j) (sd k) := q
    exact (h1 i' r' w.1 w.2.1 w.2.2.1 (by rw [← hg, q])).elim
  · have q : g = low (p.finite j ω) n (TT p ω m c i' j) (UU p ω m c i' j) (sd k) := q
    exact ((h2 i' r' w.1 w).1 (by rw [← hg, q])).elim
  · have q : g = sideLen (p.finite j ω) n (UU p ω m c i' j) (sd k) + 1 := q
    exact ⟨(h2 i' r' w.1 w).2 (by rw [← hg, q]; push_cast; rfl), t⟩
  · exact (h3.1 (by rw [← hg, q]; rfl)).elim

/-- **An end below a child** is the first (left) or last (right) slot of the rim. -/
theorem kid8 (Z : Site p ω m c) (F : Falls p ω m c) (h : Op c n i r) (hk : k = 0 ∨ k = 1) {u : ℕ} (hub : Under (child n u) b) (hob : Occurs (P865.reqs c) b)
    {y : ℕ → ℤ} {o : Option Bool} (hy : Near p ω m c n (sd k) o y) (ky : KK p ω c.key.requests m n y) {Q : ℕ → Prop} {e : ℕ → ℕ} (hQ : ∃ᶠ j in atTop, Q j)
    (H : ∀ j, Q j → c.Realized (p.finite j ω) (p.scale j) m ∧ ∃ g, On (p.finite j ω) n (UU p ω m c i j) (sd k) g (e j) ∧ (g : ℤ) = y j ∧
      CEnd c (p.finite j ω) (p.scale j) m b (e j) ∧ e j ∈ rim (p.finite j ω) (child n u)) :
    o = some true ∧ ∃ᶠ j in atTop, Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) (decide (k = 1)) := by
  have hn := here_of Z h
  have hS := Z.steady
  have hK := hob.up hub
  obtain ⟨j0, q0⟩ := hQ.exists
  obtain ⟨hj0, g0, o0, -, -, v0⟩ := H j0 q0
  obtain ⟨i1, r1, h1, hr1, hB⟩ := P1884.born_op hS Z.normal.chains hK h.occ (Z.smp hj0)
  obtain ⟨ev0, -, κ0, t1, t2, -⟩ := kid_spot8 (A := Z.smp hj0) h o0 h1 hr1 (hB _).2 v0
  have data := fun j (hj : c.Realized (p.finite j ω) (p.scale j) m) => kid_data (A := Z.smp hj0) hS h1 hr1 (Z.smp hj) (hB _) t1 t2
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
    refine ⟨i1, r1, h1.1, h1.2.1, hr1, Z.real.mono fun j hj => ?_⟩
    obtain ⟨z, ev, κ, d, k1, k2, k3, k4, k5, -⟩ := data j hj
    have a1 := (P865.jump_step h1.1 hr1 ((Z.smp hj).valid h1.1)).1
    rw [h1.2.1] at a1
    have a2 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n (.beforeJump i1) = (Z.smp hj).T i1 := by
      have a1 : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n i1 = some ((Z.smp hj).T i1) := a1
      simp only [requestStep, a1, Option.getD_some]
    exact ⟨z, ev, _, κ, ⟨⟨by rw [a2]; exact k1, by rw [a2]; exact k2⟩, d, k4, k5⟩, k3⟩
  have spot : ∀ j, Q j → ∃ q, Rim (p.finite j ω) (child n u) q (e j) ∧ (q : ℤ) < rimLen (p.finite j ω) (child n u) ∧ (sd k = .left → (q : ℤ) = L j - 1 - y j) ∧
      (sd k = .right → (q : ℤ) = y j - K j - 2) ∧ y j + 1 ≤ L j ∧ K j + 2 ≤ y j := fun j hq => by
    obtain ⟨hj, g, o, hg, -, v⟩ := H j hq
    obtain ⟨-, q, κ, -, -, k1, k2, k3, k4, k5, k6⟩ := kid_spot8 (A := Z.smp hj) h o h1 hr1 (hB _).2 v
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
  have farK : ∀ N : ℤ, ∀ᶠ j in atTop, K j + N ≤ y j := by
    rcases hy K (.inl rK) with ⟨-, h2⟩ | ⟨-, h2⟩ | h2 | h2
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually h2).exists
      obtain ⟨-, -, -, -, -, -, a2⟩ := spot j hq; omega
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually h2).exists
      obtain ⟨-, -, -, -, -, -, a2⟩ := spot j hq; omega
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually (h2 0)).exists
      obtain ⟨-, -, -, -, -, -, a2⟩ := spot j hq; omega
    · exact h2
  have no : ¬ ∀ N : ℤ, ∀ᶠ j in atTop, y j + N ≤ L j := fun farL => by
    cases hs : sd k with
    | left =>
      have ky : KK p ω c.key.requests m n fun j => L j - 1 - y j := (rL.kk.subc 1).sub ky
      refine F.deep (child n u) b Q e hub hQ cend _ (up _ ky) (.up Z.good.line.ready P ky) (.of_forall fun j hq => ?_) ?_ ?_
      · obtain ⟨q, k1, -, k2, -⟩ := spot j hq; exact ⟨q, k1, k2 hs⟩
      · exact tendsto_atTop.2 fun N => (farL (N + 1)).mono fun j hj => by omega
      · refine tendsto_atTop.2 fun N => ?_
        filter_upwards [len, farK (N + 1)] with j a1 a2; omega
    | right =>
      have ky : KK p ω c.key.requests m n fun j => y j - K j - 2 := (ky.sub rK.kk).subc 2
      refine F.deep (child n u) b Q e hub hQ cend _ (up _ ky) (.up Z.good.line.ready P ky) (.of_forall fun j hq => ?_) ?_ ?_
      · obtain ⟨q, k1, -, -, k2, -⟩ := spot j hq; exact ⟨q, k1, k2 hs⟩
      · exact tendsto_atTop.2 fun N => (farK (N + 2)).mono fun j hj => by omega
      · refine tendsto_atTop.2 fun N => ?_
        filter_upwards [len, farL N] with j a1 a2; omega
  obtain ⟨ho, eqL⟩ : o = some true ∧ ∀ᶠ j in atTop, y j = L j - 1 := by
    rcases hy L (.inl rL) with h2 | ⟨-, h2⟩ | h2 | h2
    · exact h2
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually h2).exists
      obtain ⟨-, -, -, -, -, a2, -⟩ := spot j hq; omega
    · exact (no h2).elim
    · obtain ⟨j, hq, a1⟩ := (hQ.and_eventually (h2 0)).exists
      obtain ⟨-, -, -, -, -, a2, -⟩ := spot j hq; omega
  refine ⟨ho, ?_⟩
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

/-- **All ends** at the height `y`, from some size on. -/
theorem ends8 (Z : Site p ω m c) (F : Falls p ω m c) (h : Op c n i r) (hk : k = 0 ∨ k = 1) {o : Option Bool} {y : ℕ → ℤ} (hy : Near p ω m c n (sd k) o y) (ky : KK p ω c.key.requests m n y) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → ∀ b g e, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → (g : ℤ) = y j → ¬ Bd (p.finite j ω) n (TT p ω m c i j) e →
      CEnd c (p.finite j ω) (p.scale j) m b e → (o = some false ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 0))) ∨ (o = some true ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1))) := by
  have key : ∀ᶠ j in atTop, ∀ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' → c.Realized (p.finite j ω) (p.scale j) m → ∀ u, Under (child n u) r'.address → Occurs (P865.reqs c) r'.address →
      ∀ g e, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e → (g : ℤ) = y j → CEnd c (p.finite j ω) (p.scale j) m r'.address e → e ∈ rim (p.finite j ω) (child n u) →
        o = some true ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1)) := by
    refine P1885.all_reqs fun i' r' _ => ?_
    by_cases hu : ∃ u, Under (child n u) r'.address
    swap
    · exact .of_forall fun j _ u hu' => (hu ⟨u, hu'⟩).elim
    obtain ⟨u, hu⟩ := hu
    by_contra hne
    let R : ℕ → ℕ → Prop := fun j e => c.Realized (p.finite j ω) (p.scale j) m ∧ ∃ g, On (p.finite j ω) n (UU p ω m c i j) (sd k) g e ∧ (g : ℤ) = y j ∧
      CEnd c (p.finite j ω) (p.scale j) m r'.address e ∧ e ∈ rim (p.finite j ω) (child n u) ∧ Occurs (P865.reqs c) r'.address ∧
        ¬ (o = some true ∧ Ty c (p.finite j ω) (p.scale j) m e (decide (k = 1)))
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
    obtain ⟨h1, h2⟩ := kid8 Z F h hk hu hob hy ky (e := e) hQ fun j hj => by
      obtain ⟨a1, g, a2, a3, a4, a5, -⟩ := he j hj
      exact ⟨a1, g, a2, a3, a4, a5⟩
    obtain ⟨j, hj, h3⟩ := h2.exists
    obtain ⟨-, g, -, -, -, -, -, a⟩ := he j hj
    exact a ⟨h1, h3⟩
  filter_upwards [key, own8 Z h hk hy, P1885.place_ev Z] with j h1 h2 h3 hj b g e ho hg hT he
  have hp := h3 hj b e he
  have hU := ho.bd (h.states (Z.smp hj)).1
  rcases split8 (A := Z.smp hj) Z.steady Z.normal.chains h hT hU hp with rfl | ⟨u, w1, w2⟩
  · exact .inl (h2 hj g e ho hg hT he)
  · obtain ⟨i', r', -, -, q1, rfl, -⟩ := id he
    exact .inr (h1 i' r' q1 hj u w1 (liv_of Z.steady Z.normal.chains hp).2 g e ho hg he w2)

end CriticalFK.P1939
#print axioms CriticalFK.P1939.ends8
