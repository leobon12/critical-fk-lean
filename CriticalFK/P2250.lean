import CriticalFK.P2250Birth
import CriticalFK.P2179Plan

/-! P2250: **`P2179.Gap3`**, where the consumed slots come from. Induction on the address of the caller (`rim_lands`, `side_lands`): a slot on a side is new since the last passage below its height, then it lies on the ring of a positive child, or it was there at time 0, then it is a slot of the whole rim;
the rim of a root or of a positive child is a side of a ring, the rim of a negative child is a segment of a side of its mother just before the birth. The birth and the choice of a level which is no value of the side come from `P2219.Ready`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2250
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt Shown Sweeps Lasts)
open P1823 (Stop)
open P2036 (nd)
open P2219 (Ready)
open P143 (leftLim_zero)

theorem roof_self {v : SurfaceInput} {c : S12.Address} (h : c = [] ∨ P2176.Mark v c) : roof v c = c := by
  rcases h with rfl | h
  · exact List.prefix_nil.1 P2176.roof_prefix
  · exact P2176.roof_prefix.eq_of_length (le_antisymm P2176.roof_prefix.length_le (P2176.roof_max h List.prefix_rfl).length_le)

theorem roof_kid {v : SurfaceInput} {a : S12.Address} {i : ℕ} (h : ¬ P1823.SignAt v.1 (kid a i)) : roof v (kid a i) = roof v a := by
  refine P2176.roof_iff.2 fun g h0 hm => ⟨fun k => ?_, fun k => ?_⟩
  · rw [P2066.kid_child] at k h
    have hne : g ≠ P873.child a i := by
      rintro rfl
      rcases hm with e | e
      · exact (kid_ne a i).2.1 (by rw [P2066.kid_child]; exact e)
      · exact h e
    unfold P873.child at k hne
    split_ifs at k hne with ha
    · rcases List.prefix_cons_iff.1 k with e | ⟨t, rfl, ht⟩
      · exact absurd e h0
      · exact absurd (by rw [List.prefix_nil.1 ht]) hne
    · exact (List.prefix_concat_iff.1 k).resolve_left hne
  · rw [P2066.kid_child]; unfold P873.child
    split_ifs with ha
    · rw [ha] at k; exact absurd (List.prefix_nil.1 k) h0
    · exact k.trans (List.prefix_append _ _)

theorem address_cases (c : S12.Address) : c = [] ∨ c = [0] ∨ ∃ a i, c = kid a i := by
  rcases List.eq_nil_or_concat c with h | ⟨a, r, rfl⟩
  · exact .inl h
  · by_cases ha : a = []
    · subst ha
      cases r with
      | zero => exact .inr (.inl rfl)
      | succ r => exact .inr (.inr ⟨[], r, by rw [P2066.kid_child]; simp [P873.child]⟩)
    · exact .inr (.inr ⟨a, r, by rw [P2066.kid_child]; simp [P873.child, ha]⟩)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- What is used of a sample. -/
structure Calm (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  fit : P1860.Fit y ω
  fine : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a))
  ready : Ready (surfaceInput y ω)

/-- The whole rim is a side of a ring, if c is a root or a positive child. -/
theorem rim_ring {c : S12.Address} (h : c = [] ∨ P2176.Mark (surfaceInput y ω) c) :
    Lands y ω (fun j => RimAt y ω j c) c (perimOf (nd (surfaceInput y ω) c)) := by
  intro u w h0 h1 h2
  obtain ⟨g, hs, hz, hR⟩ : ∃ g, Sides (surfaceInput y ω) g c ∧ size (surfaceInput y ω) g c = perimOf (nd (surfaceInput y ω) c) ∧ ∀ j x ℓ, RimAt y ω j c x ℓ → P2179.Ring y ω j g c x ℓ := by
    by_cases hc : c = [] ∨ c = [0]
    · exact ⟨[], .inl ⟨rfl, hc⟩, by simp [size], fun j x ℓ h => by unfold P2179.Ring; rw [ite_eq_left (.inl rfl)]; exact h⟩
    · push Not at hc
      have hm := (h.resolve_left hc.1).resolve_left hc.2
      exact ⟨c, .inr ⟨hc.1, hc.2, hm, .inl rfl⟩, by unfold size; rw [ite_eq_right hc.1], fun j x ℓ h => by unfold P2179.Ring; rw [ite_eq_left (.inr rfl)]; exact h⟩
  refine ⟨(2 * u + w) / 3, (u + 2 * w) / 3, g, false, 0, fun _ => 0, by linarith, by linarith, by linarith, hs, ?_, ?_, by simp [Tends], .of_forall fun j n x ℓ _ _ m3 hS => hR j x ℓ ?_⟩
  · simp only [low, Bool.false_eq_true, ite_false]; linarith
  · rw [hz]; simp only [high, Bool.false_eq_true, ite_false]; linarith
  · simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_inj] at m3
    rw [m3]; exact hS

/-- **One caller**: if the whole rim runs along rings, so do the sides at every time. -/
theorem side_lands (S : Calm y ω) {c d : S12.Address} (hd : d = roof (surfaceInput y ω) c) (H : Lands y ω (fun j => RimAt y ω j c) d (perimOf (nd (surfaceInput y ω) c))) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) c)) {F : ℕ → ℕ} (hF : Stop y.primary ω c (nd (surfaceInput y ω) c) 1 F s) (k : Fin 2) :
    Lands y ω (fun j => SlotAt y ω j c (F j) k) d (sideOf (nd (surfaceInput y ω) c) k s) := by
  have R := S.ready
  have F' := R.facts
  have g := S.fit.sam.fine.base
  have hP := g.scale
  have hv := F'.tree.node c
  set p := nd (surfaceInput y ω) c with hp
  have pos : ∀ r ≤ s, 0 < sideOf p k r := fun r hr => R.pos c k r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
  -- time 0
  have H0 : Lands y ω (fun j => SlotAt y ω j c 0 k) d (sideOf p k 0) := by
    intro u w h0 h1 h2
    obtain ⟨u', w', τ, κ, v, a1, a2, a3, a4, a5, a6, a7⟩ := into_rim S.fit hv (S.fine c) k h0 h1 h2
    obtain ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, b1, b2, b3, b⟩ := lands_into hP H a7 a4 a2 a5 a6
    exact ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, a1.trans b1, b2, b3.trans a3, b⟩
  -- from an earlier time to s
  have back : ∀ {σ : ℝ≥0} {f : ℕ → ℕ} {L m γ δ u w : ℝ}, σ ≤ s → Stop y.primary ω c p 1 f σ → (∀ᶠ j in atTop, f j ≤ F j) → Lands y ω (fun j => SlotAt y ω j c (f j) k) d L → (∀ r, σ ≤ r → r ≤ s → m ≤ sideOf p k r) →
      0 < δ → 0 < γ - δ → γ + δ < m → 0 ≤ sideOf p k σ - (γ + δ) → sideOf p k σ - (γ - δ) ≤ L → u ≤ sideOf p k s - (γ + δ) → sideOf p k s - (γ - δ) ≤ w →
      ∃ u' w' g τ κ v, u < u' ∧ u' < w' ∧ w' < w ∧ Sides (surfaceInput y ω) g d ∧ 0 < low τ κ u' w' ∧ high τ κ u' w' < size (surfaceInput y ω) g d ∧ Tends y v κ ∧ Into y (fun j => SlotAt y ω j c (F j) k) (fun j => P2179.Ring y ω j g d) τ v u' w' := by
    intro σ f L m γ δ u w hσ hf hle hL hm d0 e1 e2 e3 e4 e5 e6
    obtain ⟨v, v1, v2⟩ := into_keep S.fit hv (S.fine c) hσ hs hf hF hle (k := k) (u := sideOf p k s - (γ + δ)) (w := sideOf p k s - (γ - δ)) (D := m) (by linarith) (by linarith) (by linarith) hm
    obtain ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, b1, b2, b3, b⟩ := lands_into hP hL v2 v1 (by linarith) (by simp only [low, Bool.false_eq_true, ite_false]; linarith) (by simp only [high, Bool.false_eq_true, ite_false]; linarith)
    exact ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, by linarith, b2, by linarith, b⟩
  intro u w h0 h1 h2
  have ne : ∀ᵐ x : ℝ, sideOf p k 0 ≠ x := by simp [ae_iff]
  obtain ⟨x, x1, x2, x3, x4⟩ := P2219.ae_pick ((P2219.ae_sub (R.miss c) (sideOf p k s)).and (P2219.ae_sub ne (sideOf p k s))) h1
  set γ := sideOf p k s - x with hγ
  have γ0 : 0 < γ := by linarith
  have miss : ∀ r ≤ s, ¬ P143.Val (sideOf p k) r γ := fun r hr => by
    rcases eq_or_lt_of_le (zero_le (a := r)) with e | e
    · rw [← e]; rintro (h | h)
      · exact x4 h
      · rw [leftLim_zero] at h; exact x4 h
    · exact x3 k r (lt_of_le_of_lt (by exact_mod_cast hr) hs) e
  have low' : ∀ σ : ℝ≥0, ∀ r, σ ≤ r → r ≤ s → sInf (P1676.lset (sideOf p k) (σ, true) (s, true)) ≤ sideOf p k r := fun σ r r1 r2 => by
    refine csInf_le ⟨0, ?_⟩ (.inl ⟨r, r1, r2, fun _ => rfl, rfl⟩)
    rintro x (⟨q, -, q2, -, rfl⟩ | ⟨q1, -⟩)
    · exact (pos q q2).le
    · cases q1
  -- a small window
  have small : ∀ {m l : ℝ}, γ < m → l < γ → ∃ δ, 0 < δ ∧ 0 < γ - δ ∧ γ + δ < m ∧ l ≤ γ - δ ∧ u ≤ sideOf p k s - (γ + δ) ∧ sideOf p k s - (γ - δ) ≤ w := fun {m l} hm hl => by
    obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (min γ (m - γ)) (min (γ - l) (min (x - u) (w - x))) from
      lt_min (lt_min γ0 (by linarith)) (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
    simp only [lt_min_iff] at d1
    exact ⟨δ, d0, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases P2186.last_below (P2219.cad (surfaceInput y ω) c k) (t := (s, true)) (g := γ) (fun h => by cases h) (by simp only [ite_true]; linarith) miss with h | ⟨σ, -, h4, -, h6, h7, h8⟩
  · -- the slots were there at time 0
    obtain ⟨δ, d0, d1, d2, -, d4, d5⟩ := small h γ0
    have := low' 0 0 le_rfl zero_le
    exact back zero_le (P2178.stop_zero S.fit c p) (.of_forall fun _ => Nat.zero_le _) H0 (low' 0) d0 d1 d2 (by linarith) (by linarith) d4 d5
  · -- they were created by a birth at σ
    have hσ : (σ : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast h4) hs
    have hj : 0 < sideOf p k σ - Function.leftLim (sideOf p k) σ := by linarith
    obtain ⟨i, b1, b2, b3⟩ := P2219.birth R hσ hj.ne'
    rw [decide_eq_true hj] at b2
    rw [abs_of_pos hj] at b3
    obtain ⟨I, hI⟩ := P2078.kid_of S.fit b1
    have hG := (F'.jump_of b1).1
    obtain ⟨δ, d0, d1, d2, d3, d4, d5⟩ := small h8 h6
    have := low' σ σ le_rfl h4
    exact back h4 ⟨(at_next hG hI.1).tendsto g hv, fun _ => ⟨I, hI.1, .of_forall fun _ => rfl⟩⟩ (after_le g hv h4 hs hG hI.1 hF (k := k) (h6.trans h7).ne) (into_ring S.fit b1 b2 hI hd) (low' σ) d0 d1 d2
      (by linarith) (by rw [b3]; linarith) d4 d5

/-- Every child is born. -/
theorem born_ex (S : Calm y ω) (a : S12.Address) (i : ℕ) : ∃ k τ, BornAt (surfaceInput y ω) a i k τ := by
  have F := S.ready.facts
  have H := S.fit.sam.fine
  obtain ⟨I, τ, h1, hI, hk⟩ := P1483.kid_step H.base H.full (F.tree.node a) i
  obtain ⟨k, hb⟩ := F.born_of h1 (P1848.kid_perim H (F.tree.node a) hI hk).symm
  exact ⟨k, τ, hb⟩

/-- **The whole rim of every caller runs along rings** which are open to its roof. -/
theorem rim_lands (S : Calm y ω) : ∀ (n : ℕ) (c : S12.Address), c.length = n → Lands y ω (fun j => RimAt y ω j c) (roof (surfaceInput y ω) c) (perimOf (nd (surfaceInput y ω) c)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn
    by_cases hc : c = [] ∨ P2176.Mark (surfaceInput y ω) c
    · rw [roof_self hc]; exact rim_ring hc
    obtain ⟨a, i, rfl⟩ : ∃ a i, c = kid a i := by
      rcases address_cases c with h | h | h
      · exact absurd (.inl h) hc
      · exact absurd (.inr (.inl h)) hc
      · exact h
    have hs : ¬ P1823.SignAt (surfaceInput y ω).1 (kid a i) := fun h => hc (.inr (.inr h))
    have hs' : (nd (surfaceInput y ω) (kid a i)).2.1 = false := by
      unfold P1823.SignAt at hs; rw [S.ready.facts.tree.node (kid a i)] at hs
      exact Bool.not_eq_true _ ▸ hs
    rw [roof_kid hs]
    intro u w h0 h1 h2
    obtain ⟨k, τ, hb⟩ := born_ex S a i
    obtain ⟨s, f, u', w', t, κ, v, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := into_mother S.fit S.fine hb hs' h0 h1 h2
    have H := side_lands S rfl (ih _ (hn ▸ (kid_ne a i).2.2) a rfl) a1 a2 k
    obtain ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, b1, b2, b3, b⟩ := lands_into S.fit.sam.fine.base.scale H a9 a6 a4 a7 a8
    exact ⟨u₁, w₁, g₁, τ₁, κ₁, v₁, a3.trans b1, b2, b3.trans a5, b⟩

/-- The sides at every time. -/
theorem all_sides (S : Calm y ω) (c : S12.Address) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) c)) {F : ℕ → ℕ} (hF : Stop y.primary ω c (nd (surfaceInput y ω) c) 1 F s) (k : Fin 2) :
    Lands y ω (fun j => SlotAt y ω j c (F j) k) (roof (surfaceInput y ω) c) (sideOf (nd (surfaceInput y ω) c) k s) := side_lands S rfl (rim_lands S _ c rfl) hs hF k

/-- A side has no gaps. -/
theorem side_full (S : Calm y ω) {c : S12.Address} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) c)) {F : ℕ → ℕ} (hF : Stop y.primary ω c (nd (surfaceInput y ω) c) 1 F s) (k : Fin 2) {ψ : ℝ}
    (hψ : ψ < sideOf (nd (surfaceInput y ω) c) k s) : ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * y.primary.scale j → ∃ ℓ, SlotAt y ω j c (F j) k n ℓ := by
  have g := S.fit.sam.fine.base
  have hP := g.scale
  have hv := S.ready.facts.tree.node c
  have lF : Tendsto (fun j => (len y.primary ω c j (F j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf (nd (surfaceInput y ω) c) k s)) := P2217.stop_lim g hv (S.fine c) hs hF le_rfl hF.1 (.of_forall fun _ => le_rfl) k
  filter_upwards [P2220.state_ev g hv hs hF.1, P1798.ev_lt hP (P1798.self_lim hP ψ) lF hψ] with j ⟨z, _, hz, _⟩ k1 n n0 hn
  have k2 : n < len y.primary ω c j (F j) k := by exact_mod_cast hn.trans_lt k1
  have e1 := P2220.side_len (i := k) hz
  change _ = len y.primary ω c j (F j) k at e1
  exact ⟨_, z, hz, P2217.label_at z.frame k n0 (by omega) (List.getElem?_eq_getElem (by omega))⟩

/-- A rim has no gaps. -/
theorem rim_full (S : Calm y ω) {c : S12.Address} {ψ : ℝ} (hψ : ψ < perimOf (nd (surfaceInput y ω) c)) :
    ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * y.primary.scale j → ∃ ℓ, RimAt y ω j c n ℓ := by
  have hP := S.fit.sam.fine.base.scale
  have hv := S.ready.facts.tree.node c
  obtain ⟨-, pl, -, -⟩ := src_lim S.fit hv (S.fine c)
  filter_upwards [P1798.first_ev S.fit.sam.typ hv, P1798.ev_lt hP (P1798.self_lim hP ψ) pl hψ] with j ⟨d, _, c1, _, c3, _⟩ k1 n _ hn
  have k2 : n < d.disk.boundary.length := by rw [c3]; exact_mod_cast hn.trans_lt k1
  exact ⟨_, d, c1, List.getElem?_eq_getElem k2⟩

theorem Lands.mono {S : ℕ → ℕ → ℕ → Prop} {d : S12.Address} {L L' : ℝ} (h : Lands y ω S d L) (hL : L' ≤ L) : Lands y ω S d L' := fun u w h0 h1 h2 => h u w h0 h1 (h2.trans hL)

/-- **One block.** -/
theorem runs_block {b : Block Ω} (S : Calm y b.ω) (e : surfaceInput y b.ω = b.r.1.1) (hS : Sweeps y b) (hT : Lasts y b) {p i l : ℕ} {Q : P1548.Part} (hp : b.Spot p i Q) (hQ : Proper b.r.1.1 Q) {c : S12.Address} (hc : Q.home = some c)
    (hl : l < 2) : Runs y b (i,false,l) (roof b.r.1.1 c) := by
  have hP := S.fit.sam.fine.base.scale
  have node : ∀ {a p}, nodeAt b.r.1.1 a = some p → p = nd (surfaceInput y b.ω) a := fun {a p} h => (Option.some.inj ((S.ready.facts.node_at a).symm.trans (e ▸ h))).symm
  cases Q with
  | sweep a c₁ c₂ =>
    obtain rfl : a = c := Option.some.inj hc
    obtain ⟨s, t, p₁, h1, h2, h3, h4, h5⟩ := hQ
    obtain ⟨F, H, f1, -, f3⟩ := hS p i a c₁ c₂ hp s t p₁ h2 h3 h1 h4 h5
    obtain ⟨E, L, L', -, g1, g2, -⟩ := f3 ⟨l, hl⟩
    cases node h1
    have hs := (ENNReal.coe_lt_coe.2 h4).trans h5
    exact runs_of hP g2 (e ▸ (all_sides S a hs f1 ⟨l, hl⟩).mono g1) fun ψ hψ => side_full S hs f1 ⟨l, hl⟩ (hψ.trans_le g1)
  | rest a c₁ =>
    obtain rfl : a = c := Option.some.inj hc
    obtain ⟨s, p₁, h1, h2, h3, h4⟩ := hQ
    obtain ⟨g1, g2⟩ := (hT p i _ hp).2 s p₁ h2 h1 h3 h4
    cases node h1
    by_cases h : s = 0 ∧ sourceOf (nd (surfaceInput y b.ω) a) ≠ 0
    · obtain ⟨g3, g4⟩ := g1 h.1 h.2
      interval_cases l
      · exact runs_of hP g3 (e ▸ rim_lands S _ a rfl) fun ψ hψ => rim_full S hψ
      · exact runs_quiet g4
    · obtain ⟨F, f1, f2⟩ := g2 h
      exact runs_of hP (f2 ⟨l, hl⟩) (e ▸ all_sides S a h3 f1 ⟨l, hl⟩) fun ψ hψ => side_full S h3 f1 ⟨l, hl⟩ hψ
  | bridge a n => exact runs_quiet ((hT p i _ hp).1 l hl)
  | slice a n c₁ c₂ => exact runs_quiet (hT p i _ hp l hl)
  | central c₁ c₂ => cases hc

/-- **`P2179.Gap3`**, from the two named steps about the tree. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2179.Gap3 := by
  intro Ω _ _ y hy q hq K W hK hKW
  have hC : ∀ᵐ ω ∂y.primary.law, Calm y ω := by
    filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy, P2219.ready_ae h1 h3 hy] with ω a1 a2 a3
    refine ⟨a1, fun a => ?_, a3⟩
    have h := (a2 a).1
    have hv : (y.primary.limit ω).tree a = _ := a3.facts.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  obtain ⟨A₁, B₁, x1, y1, z1⟩ := P2221.Gap5_of h1 h3 Ω y hy q hq K W hK hKW
  obtain ⟨A₂, B₂, x2, y2, z2⟩ := P2222.Gap6_of h1 h3 Ω y hy q hq K W hK hKW
  refine ⟨(A₁ ∩ A₂) ∩ {ω | Calm y ω}, B₁ ∩ B₂, (x1.and x2).and hC, y1.and y2, fun ω hω r hr e => ?_⟩
  filter_upwards [z1 ω hω.1.1 r hr.1 e, z2 ω hω.1.2 r hr.2 e] with u s t c J π ok p i Q a sp ha l hl
  exact runs_block (b := ⟨ω,r,u,c,J,π⟩) hω.2 e (s c J π ok) (t c J π ok) sp (ok.2.2.2.1.proper Q (List.mem_of_getElem? sp.2)) ha hl

end CriticalFK.P2250
#check (CriticalFK.P2250.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2179.Gap3)
#print axioms CriticalFK.P2250.Gap3_of
