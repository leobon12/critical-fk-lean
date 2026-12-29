import CriticalFK.P2250Keep
import CriticalFK.P2219
import CriticalFK.P2176Tree

/-! P2250, part 3: the two births. New slots after the birth of a positive child are slots of the outer side of its ring (`into_ring`); the rim of a negative child is a segment of one side of the mother shortly before the birth (`into_mother`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2250
open I01 S08 P1153 P1374 P1644 P2179
open P1798 (sg state_ex state_next state_len ev_lt bridge_of child_place)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt sideName)
open P1823 (Stop)
open P2220 (side_len stay)
open P2036 (nd)
open P2153 (roof)

theorem sg_name (k : Fin 2) : sideName k = sg k := by fin_cases k <;> rfl

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] ∧ kid a i ≠ [0] ∧ a.length < (kid a i).length := by
  rw [P2066.kid_child]; unfold P873.child
  split_ifs with h
  · subst h; simp
  · refine ⟨by simp, fun e => h ?_, by simp⟩
    have := congrArg List.length e
    simp at this; exact this

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address}

/-- **New slots lie on the ring.** -/
theorem into_ring (S : P1860.Fit y ω) {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ)
    (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = true) {I : ℕ → ℕ} (hI : P1847.Kid y.primary ω a (nd (surfaceInput y ω) a) σ I i) {d : S12.Address} (hd : d = roof (surfaceInput y ω) a) :
    Lands y ω (fun j => SlotAt y ω j a (I j + 1) k) d (perimOf (nd (surfaceInput y ω) (kid a i))) := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  have hv := F.tree.node a
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨hI, hkid⟩ := hI
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  rw [ite_eq_left hs] at b6
  set p := nd (surfaceInput y ω) a with hp
  set q := nd (surfaceInput y ω) (kid a i) with hq
  have hL : Function.leftLim (sw p k) σ = sideOf p k σ - perimOf q := by
    have := P143.leftNeBot b4
    exact leftLim_eq_of_tendsto b6
  obtain ⟨n1, n2, n3⟩ := kid_ne a i
  have hdk : ¬ (kid a i = [] ∨ d = kid a i) := by
    rintro (h | h)
    · exact n1 h
    · have := (P2176.roof_prefix (v := surfaceInput y ω) (a := a)).length_le
      rw [← hd, h] at this; omega
  have hsz : size (surfaceInput y ω) (kid a i) d = perimOf q := by unfold size; rw [ite_eq_right n1]
  have hsign : P1823.SignAt (surfaceInput y ω).1 (kid a i) := by
    unfold P1823.SignAt; rw [F.tree.node (kid a i)]; exact hs
  intro u w h0 h1 h2
  refine ⟨(2 * u + w) / 3, (u + 2 * w) / 3, kid a i, false, 0, fun _ => 0, by linarith, by linarith, by linarith, .inr ⟨n1, n2, hsign, .inr ⟨a, i, rfl, hd⟩⟩, ?_, ?_, by simp [Tends], ?_⟩
  · simp only [low, Bool.false_eq_true, ite_false]; linarith
  · rw [hsz]; simp only [high, Bool.false_eq_true, ite_false]; linarith
  have tI := at_tendsto g hv hI
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k σ - perimOf q)) := by
    have := lim_before g hv b5 hG hI le_rfl tI (.of_forall fun _ => le_rfl) k
    rwa [hL] at this
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k σ)) :=
    lim_after g hv b5 hG hI le_rfl ((at_next hG hI).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) k
  have top : Tendsto (fun j => ((len y.primary ω a j (I j) k : ℝ) + (u + 2 * w) / 3 * y.primary.scale j) / y.primary.scale j) atTop (𝓝 (sideOf p k σ - perimOf q + (u + 2 * w) / 3)) :=
    (lB.add (P1798.self_lim hP _)).congr fun j => (add_div _ _ _).symm
  filter_upwards [hkid, ev_lt hP top lA (by linarith), hP.eventually_gt_atTop 0] with j ⟨e, c, q1, q2, q3⟩ k1 k2 n x ℓ m1 m2 m3 hS
  have n0 : 0 < n := by exact_mod_cast (mul_pos (show 0 < (2 * u + w) / 3 by linarith) k2).trans_le m1
  have hlt : len y.primary ω a j (I j) k + n < len y.primary ω a j (I j + 1) k := by exact_mod_cast (show (len y.primary ω a j (I j) k : ℝ) + n < len y.primary ω a j (I j + 1) k by linarith)
  simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_inj] at m3
  subst m3
  obtain ⟨z, hz⟩ := state_ex q1
  have hw := state_next q1
  obtain ⟨hpe, -, -⟩ := request_fair hz q1
  have hst := hpe.2.2.2.1
  rw [state_len hz, state_len hw] at hst
  obtain ⟨runs, hr⟩ := P2220.face_of (i := k) hst (show len y.primary ω a j (I j) k < len y.primary ω a j (I j + 1) k by omega)
  have hl := P2220.face_len hpe hr
  rw [side_len hw, side_len hz] at hl
  have hl : len y.primary ω a j (I j + 1) k + 2 = len y.primary ω a j (I j) k + runs.length := hl
  unfold P2179.Ring
  rw [ite_eq_right hdk]
  exact ⟨a, i, rfl, c, e, I j, k, runs, q2, q1, by rw [P2066.kid_child]; exact q3, by rw [sg_name]; exact hr, n0, by omega, hS⟩

/-- **The rim of a negative child is a segment of a side of the mother.** -/
theorem into_mother (S : P1860.Fit y ω) (hF : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a))) {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k τ)
    (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = false) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u < w) (h2 : w ≤ perimOf (nd (surfaceInput y ω) (kid a i))) :
    ∃ (s : ℝ≥0) (f : ℕ → ℕ) (u' w' : ℝ) (t : Bool) (κ : ℝ) (v : ℕ → ℤ), (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a) ∧ Stop y.primary ω a (nd (surfaceInput y ω) a) 1 f s ∧ u < u' ∧ u' < w' ∧ w' < w ∧ Tends y v κ ∧
      0 ≤ low t κ u' w' ∧ high t κ u' w' ≤ sideOf (nd (surfaceInput y ω) a) k s ∧ Into y (fun j => RimAt y ω j (kid a i)) (fun j => SlotAt y ω j a (f j) k) t v u' w' := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  have hv := F.tree.node a
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨I, hI, hkid⟩ := P2078.kid_of S hb
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  rw [hs] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  set p := nd (surfaceInput y ω) a with hp
  set q := nd (surfaceInput y ω) (kid a i) with hq
  have nb := P143.leftNeBot b4
  have hL : Function.leftLim (sw p k) τ = sideOf p k τ + perimOf q := leftLim_eq_of_tendsto b6
  have pos : 0 < sideOf p k τ := by
    obtain ⟨k₁, hne, -⟩ := other k
    exact not_le.1 fun h => hF a 0 τ 0 b5 ⟨k, k₁, hne, .inr (.inl (.inl h))⟩
  set u' := (2 * u + w) / 3 with hu'
  set w' := (u + 2 * w) / 3 with hw'
  set P₀ := perimOf q with hP₀
  -- a time shortly before the birth
  set δ := (w - u) / 12 with hδ
  have d0 : 0 < δ := by linarith
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' b4).1 (b6.eventually_const_lt (show sideOf p k τ + P₀ - δ < sideOf p k τ + P₀ by linarith))
  obtain ⟨s, s1, s2⟩ := exists_between (show l < τ from hl)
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
  · refine ⟨s, f, u', w', false, sideOf p k s - (sideOf p k τ + P₀), _, hsl, hf, by linarith, by linarith, by linarith, tends_sub (P2217.add_lim hP 1 lf) lB, ?_, ?_, ?_⟩
    · simp only [low, Bool.false_eq_true, ite_false]; linarith
    · simp only [high, Bool.false_eq_true, ite_false]; linarith
    · filter_upwards [core] with j h n x ℓ m1 m2 m3
      refine h n x ℓ m1 m2 ?_
      rw [ite_eq_left hk]
      simp only [Bool.false_eq_true, ite_false] at m3
      omega
  · refine ⟨s, f, u', w', true, sideOf p k s - sideOf p k τ, _, hsl, hf, by linarith, by linarith, by linarith, tends_sub lf (P2217.add_lim hP 2 lA), ?_, ?_, ?_⟩
    · simp only [low, ite_true]; linarith
    · simp only [high, ite_true]; linarith
    · filter_upwards [core] with j h n x ℓ m1 m2 m3
      refine h n x ℓ m1 m2 ?_
      rw [ite_eq_right hk]
      simp only [ite_true] at m3
      omega

end CriticalFK.P2250
#print axioms CriticalFK.P2250.into_ring
#print axioms CriticalFK.P2250.into_mother
