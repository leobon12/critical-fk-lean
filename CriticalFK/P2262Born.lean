import CriticalFK.P2262Near

/-! P2262, part 8: the rim of a negative child near one place is seen on a side of its mother shortly before the birth (`near_mother`); a side at a time s near one height (`near_side`). As `P2250.into_mother`, `P2250.side_lands`, but for a given place. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250
open P1798 (sg src first_ev start_lim ev_lt state_ex state_next state_len bridge_of child_place)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt)
open P1823 (Stop)
open P2036 (nd)
open P2219 (Ready)
open P2220 (side_len stay)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- **The rim of a negative child near the place x**; l is the height of this place in the side of the mother. -/
theorem near_mother (S : Calm y ω) {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k τ)
    (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = false) {x l : ℝ} (h0 : 0 < x) (h2 : x < perimOf (nd (surfaceInput y ω) (kid a i)))
    (hl : l = if k = 0 then sideOf (nd (surfaceInput y ω) a) k τ + perimOf (nd (surfaceInput y ω) (kid a i)) - x else sideOf (nd (surfaceInput y ω) a) k τ + x) {d : S12.Address}
    (H : ∀ (s : ℝ≥0) (f : ℕ → ℕ), s < τ → Stop y.primary ω a (nd (surfaceInput y ω) a) 1 f s → l < sideOf (nd (surfaceInput y ω) a) k s → Near y ω (fun j => SlotAt y ω j a (f j) k) d (sideOf (nd (surfaceInput y ω) a) k s - l)) :
    Near y ω (fun j => RimAt y ω j (kid a i)) d x := by
  have F := S.ready.facts
  have hF := S.fine
  have g := S.fit.sam.fine.base
  have hP := g.scale
  have hv := F.tree.node a
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨I, hI, hkid⟩ := P2078.kid_of S.fit hb
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  rw [hs] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  set p := nd (surfaceInput y ω) a with hp
  set q := nd (surfaceInput y ω) (kid a i) with hq
  have nb := P143.leftNeBot b4
  have hL : Function.leftLim (sw p k) τ = sideOf p k τ + perimOf q := leftLim_eq_of_tendsto b6
  have pos : 0 < sideOf p k τ := S.ready.pos a k τ b5
  set P₀ := perimOf q with hP₀
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (x / 3) ((P₀ - x) / 3) from lt_min (by linarith) (by linarith))
  simp only [lt_min_iff] at d1
  set u' := x - δ with hu'
  set w' := x + δ with hw'
  -- a time shortly before the birth
  obtain ⟨m, hm, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' b4).1 (b6.eventually_const_lt (show sideOf p k τ + P₀ - δ < sideOf p k τ + P₀ by linarith))
  obtain ⟨s, s1, s2⟩ := exists_between (show m < τ from hm)
  have hsl : (s : ℝ≥0∞) < life p := lt_trans (ENNReal.coe_lt_coe.2 s2) b5
  have high' : ∀ r, s ≤ r → r < τ → sideOf p k τ + P₀ - δ < sideOf p k r := fun r r1 r2 => hsub ⟨s1.trans_le r1, r2⟩
  have hs' := high' s le_rfl s2
  obtain ⟨f, hf⟩ := stop_ex g hv hsl
  have hE := floor_lim hP (show 0 ≤ sideOf p k τ + P₀ - 2 * δ by linarith)
  have low' := P2217.stays g hv (hF a) s2 b5 hf hG hI (k := k) (fun r r1 r2 => (show sideOf p k τ + P₀ - 2 * δ < sideOf p k τ + P₀ - δ by linarith).trans (high' r r1 r2)) (by rw [hL]; linarith) hE
  have lf : Tendsto (fun j => (len y.primary ω a j (f j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k s)) := P2217.stop_lim g hv (hF a) hsl hf le_rfl hf.1 (.of_forall fun _ => le_rfl) k
  have tI := at_tendsto g hv hI
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ + P₀)) :=
    hL ▸ lim_before g hv b5 hG hI le_rfl tI (.of_forall fun _ => le_rfl) k
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ)) :=
    lim_after g hv b5 hG hI le_rfl ((at_next hG hI).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) k
  have t1 : Tendsto (fun j => ((len y.primary ω a j (I j) k : ℝ) - u' * y.primary.scale j) / y.primary.scale j) atTop (𝓝 (sideOf p k τ + P₀ - u')) :=
    (lB.sub (P1798.self_lim hP _)).congr fun j => by rw [sub_div]
  have t2 : Tendsto (fun j => (((len y.primary ω a j (I j + 1) k + 2 : ℕ) : ℝ) + w' * y.primary.scale j) / y.primary.scale j) atTop (𝓝 (sideOf p k τ + w')) :=
    ((P2217.add_lim hP 2 lA).add (P1798.self_lim hP _)).congr fun j => by rw [add_div]
  -- one size
  have core : ∀ᶠ j in atTop, ∀ n x ℓ : ℕ, u' * y.primary.scale j ≤ n → (n : ℝ) ≤ w' * y.primary.scale j →
      (if k = 0 then x + len y.primary ω a j (I j) k = len y.primary ω a j (f j) k + n + 1 else x + (len y.primary ω a j (I j + 1) k + 2 + n) = len y.primary ω a j (f j) k) →
      RimAt y ω j (kid a i) n ℓ → SlotAt y ω j a (f j) k x ℓ := by
    filter_upwards [hkid, low', ev_lt hP t1 hE (by linarith), ev_lt hP t2 hE (by linarith), ev_lt hP t2 lB (by linarith), lt_ev g tendsto_id hf.1 tI (NNReal.coe_lt_coe.2 s2)]
      with j ⟨e, c, q1, q2, q3⟩ k1 k2 k3 k4 k5 n x ℓ m1 m2 m3 ⟨d, d1, d2⟩
    have k5 : f j ≤ I j := le_of_lt k5
    obtain ⟨z, hz⟩ := state_ex q1
    obtain ⟨z0, hz0⟩ := P2078.state_earlier k5 hz
    have hpe := (request_fair hz q1).1
    have hst := hpe.2.2.2.1
    rw [state_len hz, state_len (state_next q1)] at hst
    have k4 : len y.primary ω a j (I j + 1) k + 2 + n < len y.primary ω a j (I j) k := by
      exact_mod_cast (show ((len y.primary ω a j (I j + 1) k + 2 : ℕ) : ℝ) + n < len y.primary ω a j (I j) k by linarith)
    obtain ⟨r1, r2⟩ := bridge_of (i := k) hst (by change len y.primary ω a j (I j + 1) k + 1 < len y.primary ω a j (I j) k; omega)
    have r3 := P799.bridgeBoundaries_of _ _ z e hpe _ _ r1
    have e1 := side_len (i := k) hz
    have e2 := side_len (i := k) hz0
    change _ = len y.primary ω a j (I j) k at e1
    change _ = len y.primary ω a j (f j) k at e2
    rw [P2066.kid_child] at d1
    cases q3.symm.trans d1
    rw [P505.detachedCaller_disk, r3] at d2
    change (P799.bridgeList z.frame (sg k) (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2))[n]? = some ℓ at d2
    rw [child_place _ _ (by omega) (by omega), e1] at d2
    set H := if k = 0 then len y.primary ω a j (I j) k - 1 - n else len y.primary ω a j (I j) k - (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2) + n with hH
    have h4 : H < ⌊(sideOf p k τ + P₀ - 2 * δ) * y.primary.scale j⌋₊ := by
      by_cases hk : k = 0
      · rw [hH, ite_eq_left hk]
        have : ((len y.primary ω a j (I j) k - 1 - n : ℕ) : ℝ) < ⌊(sideOf p k τ + P₀ - 2 * δ) * y.primary.scale j⌋₊ := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; linarith
        exact_mod_cast this
      · rw [hH, ite_eq_right hk, show len y.primary ω a j (I j) k - (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2) + n = len y.primary ω a j (I j + 1) k + 2 + n by omega]
        exact_mod_cast (show ((len y.primary ω a j (I j + 1) k + 2 : ℕ) : ℝ) + n < ⌊(sideOf p k τ + P₀ - 2 * δ) * y.primary.scale j⌋₊ by linarith)
    rw [stay hz0 k5 hz fun r a1 a2 => h4.trans (k1 r a1 a2)] at d2
    have h5 := h4.trans (k1 (f j) le_rfl k5)
    have h6 : x + H = len y.primary ω a j (f j) k := by
      rw [hH]
      by_cases hk : k = 0
      · rw [ite_eq_left hk] at m3 ⊢; omega
      · rw [ite_eq_right hk] at m3 ⊢; omega
    refine ⟨z0, hz0, P2217.label_at _ _ (by omega) (by omega) ?_⟩
    rw [e2, show len y.primary ω a j (f j) k - x = H by omega]
    exact d2
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at hl
    have hls : l < sideOf p k s := by linarith
    refine near_into hP (H s f s2 hf hls) (a := u') (b := w') (τ := false) (κ := sideOf p k s - (sideOf p k τ + P₀)) (v := _) ?_ (tends_sub (P2217.add_lim hP 1 lf) lB) (by linarith) (by linarith) ?_ (by linarith)
    · filter_upwards [core] with j h n x ℓ m1 m2 m3
      refine h n x ℓ m1 m2 ?_
      rw [ite_eq_left hk]
      simp only [Bool.false_eq_true, ite_false] at m3
      omega
    · simp only [spot, Bool.false_eq_true, ite_false]; linarith
  · rw [ite_eq_right hk] at hl
    have hls : l < sideOf p k s := by linarith
    refine near_into hP (H s f s2 hf hls) (a := u') (b := w') (τ := true) (κ := sideOf p k s - sideOf p k τ) (v := _) ?_ (tends_sub lf (P2217.add_lim hP 2 lA)) (by linarith) (by linarith) ?_ (by linarith)
    · filter_upwards [core] with j h n x ℓ m1 m2 m3
      refine h n x ℓ m1 m2 ?_
      rw [ite_eq_right hk]
      simp only [ite_true] at m3
      omega
    · simp only [spot, ite_true]; linarith

/-- **A side at the time s near the height l**, which is no value of the side up to s. -/
theorem near_side (S : Calm y ω) {c : S12.Address} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) c)) {F : ℕ → ℕ} (hF : Stop y.primary ω c (nd (surfaceInput y ω) c) 1 F s) (k : Fin 2) {l : ℝ} (h0 : 0 < l)
    (h1 : l < sideOf (nd (surfaceInput y ω) c) k s) (miss : ∀ r ≤ s, ¬ P143.Val (sideOf (nd (surfaceInput y ω) c) k) r l)
    (H0 : l < sideOf (nd (surfaceInput y ω) c) k 0 → Near y ω (fun j => SlotAt y ω j c 0 k) (roof (surfaceInput y ω) c) (sideOf (nd (surfaceInput y ω) c) k 0 - l)) :
    Near y ω (fun j => SlotAt y ω j c (F j) k) (roof (surfaceInput y ω) c) (sideOf (nd (surfaceInput y ω) c) k s - l) := by
  have R := S.ready
  have F' := R.facts
  have g := S.fit.sam.fine.base
  have hv := F'.tree.node c
  set p := nd (surfaceInput y ω) c with hp
  have pos : ∀ r ≤ s, 0 < sideOf p k r := fun r hr => R.pos c k r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
  have low' : ∀ σ : ℝ≥0, ∀ r, σ ≤ r → r ≤ s → sInf (P1676.lset (sideOf p k) (σ, true) (s, true)) ≤ sideOf p k r := fun σ r r1 r2 => by
    refine csInf_le ⟨0, ?_⟩ (.inl ⟨r, r1, r2, fun _ => rfl, rfl⟩)
    rintro x (⟨q, -, q2, -, rfl⟩ | ⟨q1, -⟩)
    · exact (pos q q2).le
    · cases q1
  rcases P2186.last_below (P2219.cad (surfaceInput y ω) c k) (t := (s, true)) (g := l) (fun h => by cases h) (by simp only [ite_true]; exact h1) miss with h | ⟨σ, -, h4, -, h6, h7, h8⟩
  · exact near_keep S.fit hv (S.fine c) zero_le hs (P2178.stop_zero S.fit c p) hF (.of_forall fun _ => Nat.zero_le _) h0 h (low' 0) (H0 (h.trans_le (low' 0 0 le_rfl zero_le)))
  · have hσ : (σ : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast h4) hs
    have hj : 0 < sideOf p k σ - Function.leftLim (sideOf p k) σ := by linarith
    obtain ⟨i, b1, b2, b3⟩ := P2219.birth R hσ hj.ne'
    rw [decide_eq_true hj] at b2
    rw [abs_of_pos hj] at b3
    obtain ⟨I, hI⟩ := P2078.kid_of S.fit b1
    have hG := (F'.jump_of b1).1
    exact near_keep S.fit hv (S.fine c) h4 hs ⟨(at_next hG hI.1).tendsto g hv, fun _ => ⟨I, hI.1, .of_forall fun _ => rfl⟩⟩ hF (after_le g hv h4 hs hG hI.1 hF (k := k) (h6.trans h7).ne) h0 h8 (low' σ)
      (near_ring S.fit b1 b2 hI (by linarith) (by rw [b3]; linarith))

end CriticalFK.P2262
