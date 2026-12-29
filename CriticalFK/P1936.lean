import CriticalFK.P1936Lev

/-! P1936: `P1885.Gap5`, two ends of one caller which follow each other in a source are a forced pair, at one good sample.
Coordinates `Cd`: target 0, left height g at -(g+1), right height g at g+1, active slot at both ends. An end stands at one of the places of `Fact`; two of these places next to each other are a forced pair (`pair_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1936
open I01 S08 P799 P965 P1645 P1647 P872 P1338
open P1649 (On IsA IsT Bd Rim Alive Start isT_iff bd_iff)
open P1884 (Smp Op)
open P1801 (OnceAll Work)
open P866 (Steady moves)
open P865 (firstAt firstAt_eq request_eq isRing)
open P1793 (sd)
open P1885

variable {c : FiniteChartCode} {n : S12.Address} {i i' : ℕ} {r r' : MosaicRequest} {A : Smp c} {e v w : ℕ} {y y' : ℤ}

/-- One of the two coordinates of the active slot. -/
def Tip (A : Smp c) (n : S12.Address) (T : ℕ) (y : ℤ) : Prop := y = -((sideLen A.x n T .left : ℤ) + 1) ∨ y = (sideLen A.x n T .right : ℤ) + 1

/-- At the step 0 the coordinates are places on the rim, read around. -/
theorem cd_rim {x : PalmSample} {R T S : ℕ} (F : Start x n R T S) (h : Cd x n 0 y v) :
    (-((sideLen x n 0 .left : ℤ) + 1) ≤ y ∧ y ≤ (sideLen x n 0 .right : ℤ) + 1) ∧ ∃ q : ℕ, Rim x n q v ∧ ((q : ℤ) = T + y ∨ (q : ℤ) = T + y + R ∨ (q : ℤ) = T + y - R) := by
  have hl := F.len
  have hc := F.cyc
  rcases h with ⟨rfl, h⟩ | ⟨g, h, rfl⟩ | ⟨g, h, rfl⟩ | ⟨h, h'⟩
  · exact ⟨by omega, T, (F.tgt v).1 h, by omega⟩
  · obtain ⟨q, h1, h2, h3⟩ := P1884.left_pos F h
    exact ⟨by omega, q, h1, by omega⟩
  · obtain ⟨q, h1, h2, h3⟩ := P1884.right_pos F h
    exact ⟨by omega, q, h1, by omega⟩
  · exact ⟨by omega, S, (F.act v).1 h, by omega⟩

/-- **A slot has one coordinate**, only the active slot has two. -/
theorem cd_uniq (hS : Steady c) (hN : P865.Chains c) (h : Work c A.x i r n) (h1 : Cd A.x n (A.T i) y v) (h2 : Cd A.x n (A.T i) y' v) :
    y = y' ∨ Tip A n (A.T i) y ∧ Tip A n (A.T i) y' := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [h0] at h1 h2 ⊢
    obtain ⟨R, T, S, F⟩ := P1884.start_ex hS hN h
    obtain ⟨a1, q, a2, a3⟩ := cd_rim F h1
    obtain ⟨b1, q', b2, b3⟩ := cd_rim F h2
    obtain rfl := F.inj a2 b2
    have := F.len
    unfold Tip; omega
  · have H := P1884.alive_pos hS h h0
    rcases h1 with ⟨rfl, h1⟩ | ⟨g, h1, rfl⟩ | ⟨g, h1, rfl⟩ | ⟨h1, t1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨g', h2, rfl⟩ | ⟨g', h2, rfl⟩ | ⟨h2, t2⟩
    · exact .inl rfl
    · exact (h2.not_t H h1).elim
    · exact (h2.not_t H h1).elim
    · exact (h2.not_t H h1).elim
    · exact (h1.not_t H h2).elim
    · obtain ⟨-, rfl⟩ := h1.uniq H h2; exact .inl rfl
    · cases (h1.uniq H h2).1
    · exact (h1.not_a H h2).elim
    · exact (h1.not_t H h2).elim
    · cases (h1.uniq H h2).1
    · obtain ⟨-, rfl⟩ := h1.uniq H h2; exact .inl rfl
    · exact (h1.not_a H h2).elim
    · exact (h1.not_t H h2).elim
    · exact (h2.not_a H h1).elim
    · exact (h2.not_a H h1).elim
    · exact .inr ⟨t1, t2⟩

/-- A slot with a coordinate is on the boundary. -/
theorem cd_bd (hS : Steady c) (hN : P865.Chains c) (h : Work c A.x i r n) (h1 : Cd A.x n (A.T i) y v) : Bd A.x n (A.T i) v := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [h0] at h1 ⊢
    obtain ⟨R, T, S, F⟩ := P1884.start_ex hS hN h
    obtain ⟨-, q, ⟨d, hd, a2⟩, -⟩ := cd_rim F h1
    exact ⟨_, P874.requestState_zero hd, List.mem_of_getElem? a2⟩
  · have H := P1884.alive_pos hS h h0
    rcases h1 with ⟨-, h1⟩ | ⟨g, h1, -⟩ | ⟨g, h1, -⟩ | ⟨h1, -⟩
    exacts [h1.bd H, h1.bd H, h1.bd H, h1.bd H]

/-- What is known of the coordinate `y` of an end `e` at the step `T`. -/
def Fact (A : Smp c) (n : S12.Address) (T e : ℕ) (y : ℤ) : Prop :=
  (y = 0 ∧ Ty c A.x A.P A.m e true) ∨ y = 1 ∨ Tip A n T y ∨
  (∃ g, Lev A n .left g ∧ (y = -(g + 1) ∨ y = -(g + 2) ∧ Ty c A.x A.P A.m e true)) ∨
  ∃ g, Lev A n .right g ∧ (y = g + 1 ∨ y = g + 2 ∧ Ty c A.x A.P A.m e false)

/-- **The places of the ends**, at an operation which is not later. -/
theorem fact_of (hS : Steady c) (hN : P865.Chains c) (h : Plc A n e) :
    (∃ i0 : ℕ, (P865.reqs c)[i0]? = some (MosaicRequest.terminal n .start) ∧ P866.freshAt A.x n = some true) ∨
    ∃ i' r', Work c A.x i' r' n ∧ Bd A.x n (A.T i') e ∧ ∀ i r, Work c A.x i r n → A.T i ≤ A.T i' → Bd A.x n (A.T i) e → ∀ y, Cd A.x n (A.T i) y e → Fact A n (A.T i) e y := by
  -- an old slot keeps its side and its height
  have back : ∀ {i r i' r' σ g}, Work c A.x i r n → Work c A.x i' r' n → A.T i ≤ A.T i' → Bd A.x n (A.T i) e → On A.x n (A.T i') σ g e → On A.x n (A.T i) σ g e := by
    intro i r i' r' σ g h h' hle hb ho
    rcases hle.eq_or_lt with e1 | hlt
    · rw [e1]; exact ho
    · have H := P1884.alive_pos hS h' (by omega)
      obtain ⟨a1, a2⟩ := ho.old H hle (hb.imp fun _ h => h.1)
      exact a2 (a1.1 hb)
  -- one coordinate is enough
  have pass : ∀ {i r y0}, Work c A.x i r n → Cd A.x n (A.T i) y0 e → Fact A n (A.T i) e y0 → ∀ y, Cd A.x n (A.T i) y e → Fact A n (A.T i) e y := by
    intro i r y0 h h1 h2 y h3
    rcases cd_uniq hS hN h h1 h3 with rfl | ⟨-, h4⟩
    · exact h2
    · exact .inr (.inr (.inl h4))
  have side : ∀ {T : ℕ} {σ g}, On A.x n T σ g e → ∃ y, Cd A.x n T y e ∧ (σ = .left ∧ y = -((g : ℤ) + 1) ∨ σ = .right ∧ y = (g : ℤ) + 1) := by
    intro T σ g h
    cases σ
    · exact ⟨_, .inr (.inl ⟨g, h, rfl⟩), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, .inr (.inr (.inl ⟨g, h, rfl⟩)), .inr ⟨rfl, rfl⟩⟩
  have plain : ∀ {i r i' r' σ} {g : ℕ}, Work c A.x i r n → Work c A.x i' r' n → A.T i ≤ A.T i' → Bd A.x n (A.T i) e → On A.x n (A.T i') σ g e → Lev A n σ g →
      ∀ y, Cd A.x n (A.T i) y e → Fact A n (A.T i) e y := by
    intro i r i' r' σ g h h' hle hb ho hg
    obtain ⟨y0, a1, a2⟩ := side (back h h' hle hb ho)
    refine pass h a1 ?_
    rcases a2 with ⟨rfl, a2⟩ | ⟨rfl, a2⟩
    · exact .inr (.inr (.inr (.inl ⟨g, hg, .inl a2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨g, hg, .inl a2⟩)))
  cases h with
  | @act i' r' h' hA =>
    refine .inr ⟨i', r', h', P1884.act_bd A h' hA, fun i r h hle hb => ?_⟩
    rcases hle.eq_or_lt with e1 | hlt
    · rw [e1]
      rw [← e1] at hA ⊢
      exact pass h (.inr (.inr (.inr ⟨hA, .inr rfl⟩))) (.inr (.inr (.inl (.inr rfl))))
    · have H := P1884.alive_pos hS h' (by omega)
      obtain ⟨σ, ho⟩ := hA.old H hlt hb
      exact plain h h le_rfl hb ho ⟨i', r', h'.1, h'.2.1, h'.2.2.1, .inl rfl⟩
  | @low i' r' k h' hr hk h1 h2 =>
    exact .inr ⟨i', r', h'.work, h1.bd (h'.states A).1, fun i r h hle hb => plain h h'.work hle hb h1 ⟨i', r', h'.1, h'.2.1, h'.moves, .inr (.inl rfl)⟩⟩
  | @paired i' ε k h' hk h1 h2 h3 =>
    refine .inr ⟨i', _, h'.work, h1.bd (h'.states A).1, fun i r h hle hb => ?_⟩
    obtain ⟨y0, a1, a2⟩ := side (back h h'.work hle hb h1)
    refine pass h a1 ?_
    have hty := Ty.paired (x := A.x) (P := A.P) (m := A.m) h'.1 hk h2 h3
    have hL : Lev A n (sd k) (sideLen A.x n (A.U i') (sd k)) := ⟨i', _, h'.1, h'.2.1, h'.moves, .inr (.inr rfl)⟩
    rcases hk with rfl | rfl
    · rcases a2 with ⟨-, a2⟩ | ⟨a2, -⟩
      · exact .inr (.inr (.inr (.inl ⟨_, hL, .inr ⟨by rw [a2]; push_cast; ring, hty⟩⟩)))
      · cases a2
    · rcases a2 with ⟨a2, -⟩ | ⟨-, a2⟩
      · cases a2
      · exact .inr (.inr (.inr (.inr ⟨_, hL, .inr ⟨by rw [a2]; push_cast; ring, hty⟩⟩)))
  | @target i' t h' h1 h2 =>
    refine .inr ⟨i', _, h', cd_bd hS hN h' (.inl ⟨rfl, h1⟩), fun i r h hle hb => ?_⟩
    have h3 : IsT A.x n (A.T i) e := by
      rcases hle.eq_or_lt with e1 | hlt
      · rw [e1]; exact h1
      · exact (isT_iff (P1884.alive_pos hS h' (by omega)) (hb.imp fun _ h => h.1) (h1.imp fun _ h => h.1)).2 h1
    exact pass h (.inl ⟨rfl, h3⟩) (.inl ⟨rfl, .target h'.1 (fun h => h'.2.2.2 ⟨by rw [h.1], h.2⟩) h2⟩)
  | @bottom i' t h' h1 =>
    refine .inr ⟨i', _, h', cd_bd hS hN h' (.inr (.inr (.inl ⟨0, h1, rfl⟩))), fun i r h hle hb => ?_⟩
    exact pass h (.inr (.inr (.inl ⟨0, back h h' hle hb h1, rfl⟩))) (.inr (.inl (by norm_num)))
  | first hi hf => exact .inl ⟨_, hi, hf⟩
  | last hi hf => exact .inl ⟨_, hi, hf⟩

/-- **Two such places next to each other.** -/
theorem pair_of (Q : Sep A n) (h : Work c A.x i r n) (h1 : Fact A n (A.T i) v y) (h2 : Fact A n (A.T i) w (y + 1)) :
    Ty c A.x A.P A.m v true ∨ Ty c A.x A.P A.m w false := by
  have hL : ∀ σ, Lev A n σ (sideLen A.x n (A.T i) σ) := fun σ => ⟨i, r, h.1, h.2.1, h.2.2.1, .inl rfl⟩
  have bL := (Q _ _ _ (hL .left) (hL .left)).1
  have bR := (Q _ _ _ (hL .right) (hL .right)).1
  rcases h1 with ⟨a, t⟩ | a | a | ⟨g, G, a | ⟨a, t⟩⟩ | ⟨g, G, a | ⟨a, -⟩⟩
  · exact .inl t
  all_goals first | exact .inl t | skip
  all_goals rcases h2 with ⟨b, -⟩ | b | b | ⟨g', G', b | ⟨b, -⟩⟩ | ⟨g', G', b | ⟨b, t'⟩⟩
  all_goals first | exact .inr t' | exfalso
  all_goals try have q1 := (Q _ _ _ G G).1
  all_goals try have q2 := (Q _ _ _ G' G').1
  all_goals try have q3 := (Q _ _ _ G G').2
  all_goals try have q4 := (Q _ _ _ G (hL _)).2
  all_goals try have q5 := (Q _ _ _ G' (hL _)).2
  all_goals unfold Tip at *
  all_goals omega

/-- `P1885.Gap5`. -/
theorem Gap5_of : CriticalFK.P1885.Gap5 := by
  intro Ω _ p ω m c Z s hs ho n
  have hN := P1629.Normal.chains Z.normal
  have hrim : ∀ᶠ j in atTop, ∀ i0 : ℕ, (P865.reqs c)[i0]? = some (MosaicRequest.terminal n .start) → 3 ≤ rimLen (p.finite j ω) n := by
    by_cases h : ∃ i0 : ℕ, (P865.reqs c)[i0]? = some (MosaicRequest.terminal n .start)
    · obtain ⟨i0, h⟩ := h
      exact (Z.good.rim_top (here_of Z h rfl rfl) 3).mono fun j hj _ _ => hj
    · exact .of_forall fun j i0 h0 => (h ⟨i0, h0⟩).elim
  filter_upwards [Z.real, place_ev Z, sep_ev Z n, hrim] with j hj hP hQ hR v w hvw hv hw
  have hQ := hQ hj
  have pv := hP hj n v hv
  have pw := hP hj n w hw
  set A : Smp c := Z.smp hj with hA
  have hx : c.Realized A.x A.P A.m := A.hx
  have hvw : Suc c A.x A.P A.m s v w := hvw
  change Ty c A.x A.P A.m v true ∨ Ty c A.x A.P A.m w false
  have lab : v ∈ P1800.labels A.x A.P c.key.requests A.m s ∧ w ∈ P1800.labels A.x A.P c.key.requests A.m s := by
    unfold Suc at hvw
    split_ifs at hvw
    · obtain ⟨a, b, h1, h2, -⟩ := hvw; exact ⟨P1884.lab (A := A) h1, P1884.lab (A := A) h2⟩
    · obtain ⟨a, b, h1, h2, -⟩ := hvw; exact ⟨P1884.lab (A := A) h2, P1884.lab (A := A) h1⟩
  by_cases hf : ∃ i0 : ℕ, (P865.reqs c)[i0]? = some (MosaicRequest.terminal n .start) ∧ P866.freshAt A.x n = some true
  · -- a fresh disk retained at its birth
    obtain ⟨i0, h0, hfr⟩ := hf
    have no : ∀ {i r}, ¬ Work c A.x i r n := alone A h0 hfr
    have ends : ∀ {e}, Plc A n e → (Ty c A.x A.P A.m e false ∧ Rim A.x n 0 e) ∨ (Ty c A.x A.P A.m e true ∧ ∃ q, Rim A.x n q e ∧ q + 1 = (P866.rim A.x n).length) := by
      intro e h
      cases h with
      | act h => exact (no h).elim
      | low h => exact (no h.work).elim
      | paired h => exact (no h.work).elim
      | target h => exact (no h).elim
      | bottom h => exact (no h).elim
      | first hi hf h1 h2 => exact .inl ⟨.first hi hf h1, h2⟩
      | last hi hf h1 h2 h3 => exact .inr ⟨.last hi hf h1, _, h2, h3⟩
    rcases ends pv with ⟨-, h1⟩ | ⟨h1, -⟩
    swap
    · exact .inl h1
    rcases ends pw with ⟨h2, -⟩ | ⟨-, q, h2, h3⟩
    · exact .inr h2
    exfalso
    have h4 := (Z.keep.rims _ _ _ hx s hs ho v w hvw n ⟨_, List.mem_of_getElem? h0, List.prefix_rfl⟩).2.2 0 q h1 h2
    have h5 := hR i0 h0
    have h6 : rimLen A.x n = (P866.rim A.x n).length := by
      unfold rimLen P866.rim
      cases mosaicCaller A.x n <;> simp
    have h5 : 3 ≤ rimLen A.x n := h5
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    omega
  obtain ⟨i, r, h1, b1, k1⟩ := (fact_of Z.steady hN pv).resolve_left hf
  obtain ⟨i', r', h2, b2, k2⟩ := (fact_of Z.steady hN pw).resolve_left hf
  have fin : ∀ {i r}, Work c A.x i r n → A.T i ≤ A.T i → Bd A.x n (A.T i) v → Bd A.x n (A.T i) w → (∀ y, Cd A.x n (A.T i) y v → Fact A n (A.T i) v y) →
      (∀ y, Cd A.x n (A.T i) y w → Fact A n (A.T i) w y) → Ty c A.x A.P A.m v true ∨ Ty c A.x A.P A.m w false := by
    intro i r h _ bv bw kv kw
    obtain ⟨y, hy, hy'⟩ := (Z.keep.ops _ _ _ hx s hs ho v w hvw i r n h).2.2 bv bw
    exact pair_of hQ h (kv y hy) (kw _ hy')
  rcases le_total (A.T i) (A.T i') with hle | hle
  · have b3 := Z.joint.same _ _ _ hx s hs ho v lab.1 w lab.2 i r i' r' n h1 h2 hle b1 b2
    exact fin h1 le_rfl b1 b3 (k1 i r h1 le_rfl b1) (k2 i r h1 hle b3)
  · have b3 := Z.joint.same _ _ _ hx s hs ho w lab.2 v lab.1 i' r' i r n h2 h1 hle b2 b1
    exact fin h2 le_rfl b3 b2 (k1 i' r' h2 hle b3) (k2 i' r' h2 le_rfl b2)

end CriticalFK.P1936
#print axioms CriticalFK.P1936.Gap5_of
