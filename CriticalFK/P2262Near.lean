import CriticalFK.P2250

/-! P2262, part 7: slots near one given depth (`Near`): shortly around the depth φ all slots of S lie on one side of one ring, away from its root. As `P2250.Lands`, but for a given depth. Composition (`near_into`), slots which stay (`near_keep`),
new slots (`near_ring`), the slots at time 0 on the rim (`near_start`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250
open P1798 (sg src first_ev start_lim ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt)
open P1823 (Stop)
open P2036 (nd)
open P2220 (side_len stay)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Around the depth φ the slots of S run along the side d of a ring. -/
def Near (y : RawSurfaceData Ω) (ω : Ω) (S : ℕ → ℕ → ℕ → Prop) (d : S12.Address) (φ : ℝ) : Prop :=
  ∃ u w g τ κ v, u < φ ∧ φ < w ∧ Sides (surfaceInput y ω) g d ∧ 0 < low τ κ u w ∧ high τ κ u w < size (surfaceInput y ω) g d ∧ Tends y v κ ∧ Into y S (fun j => P2179.Ring y ω j g d) τ v u w

variable {y : RawSurfaceData Ω} {ω : Ω}

/-- **Composition.** -/
theorem near_into {S S' : ℕ → ℕ → ℕ → Prop} {d : S12.Address} {φ φ' a b κ : ℝ} {τ : Bool} {v : ℕ → ℤ} (hP : Tendsto y.primary.scale atTop atTop) (H : Near y ω S' d φ') (h : Into y S S' τ v a b) (hv : Tends y v κ)
    (h1 : a < φ) (h2 : φ < b) (e : φ' = spot τ κ φ) (h0 : 0 < φ') : Near y ω S d φ := by
  obtain ⟨p, q, g, τ', κ', v', a1, a2, a3, a4, a5, a6, a7⟩ := H
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (min ((φ' - p) / 2) ((q - φ') / 2)) (min (min (φ - a) (b - φ)) (φ' / 2)) from
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by linarith)))
  simp only [lt_min_iff] at d1
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩, d5⟩ := d1
  refine ⟨φ - δ, φ + δ, g, xor τ τ', if τ' then κ' - κ else κ' + κ, fun j => if τ' then v' j - v j else v' j + v j, by linarith, by linarith, a3, ?_, ?_, ?_, ?_⟩
  · cases τ <;> cases τ' <;> simp only [low, spot, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at a4 e ⊢ <;> linarith
  · cases τ <;> cases τ' <;> simp only [high, spot, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at a5 e ⊢ <;> linarith
  · unfold Tends at hv a6 ⊢
    cases τ' <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (a6.add hv).congr fun j => by push_cast; ring
    · exact (a6.sub hv).congr fun j => by push_cast; ring
  · filter_upwards [h.mono hP (show a ≤ φ - δ by linarith) (show φ + δ ≤ b by linarith), a7, hv.near hP d0, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 n x ℓ m1 m2 m3 m4
    have k3' := abs_le.1 k3
    set P := y.primary.scale j
    have wide : (φ' - 2 * δ) * P ≤ ((if τ then v j - n else v j + n : ℤ) : ℝ) ∧ ((if τ then v j - n else v j + n : ℤ) : ℝ) ≤ (φ' + 2 * δ) * P := by
      rw [e]
      cases τ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at m1 m2 ⊢ <;> push_cast <;> constructor <;> linarith [k3'.1, k3'.2]
    have wp : (p : ℝ) * P ≤ (φ' - 2 * δ) * P := mul_le_mul_of_nonneg_right (by linarith) k4.le
    have wq : (φ' + 2 * δ) * P ≤ q * P := mul_le_mul_of_nonneg_right (by linarith) k4.le
    have w0 : 0 ≤ (φ' - 2 * δ) * P := mul_nonneg (by linarith) k4.le
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = if τ then v j - n else v j + n := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast w0.trans wide.1)⟩
    have hz' : (z : ℝ) = ((if τ then v j - n else v j + n : ℤ) : ℝ) := by rw [← hz]; rfl
    refine k2 z x ℓ (hz' ▸ wp.trans wide.1) (hz' ▸ wide.2.trans wq) ?_ (k1 n z ℓ m1 m2 hz m4)
    rw [m3, hz]
    cases τ <;> cases τ' <;> simp <;> ring

/-- The whole rim of a root or of a positive child, away from its root. -/
theorem near_rim {c : S12.Address} (h : c = [] ∨ P2176.Mark (surfaceInput y ω) c) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < perimOf (nd (surfaceInput y ω) c)) : Near y ω (fun j => RimAt y ω j c) c φ := by
  obtain ⟨g, hs, hz, hR⟩ : ∃ g, Sides (surfaceInput y ω) g c ∧ size (surfaceInput y ω) g c = perimOf (nd (surfaceInput y ω) c) ∧ ∀ j x ℓ, RimAt y ω j c x ℓ → P2179.Ring y ω j g c x ℓ := by
    by_cases hc : c = [] ∨ c = [0]
    · exact ⟨[], .inl ⟨rfl, hc⟩, by simp [size], fun j x ℓ h => by unfold P2179.Ring; rw [ite_eq_left (.inl rfl)]; exact h⟩
    · push Not at hc
      have hm := (h.resolve_left hc.1).resolve_left hc.2
      exact ⟨c, .inr ⟨hc.1, hc.2, hm, .inl rfl⟩, by unfold size; rw [ite_eq_right hc.1], fun j x ℓ h => by unfold P2179.Ring; rw [ite_eq_left (.inr rfl)]; exact h⟩
  refine ⟨φ / 2, (φ + perimOf (nd (surfaceInput y ω) c)) / 2, g, false, 0, fun _ => 0, by linarith, by linarith, hs, ?_, ?_, by simp [Tends], .of_forall fun j n x ℓ _ _ m3 hS => hR j x ℓ ?_⟩
  · simp only [low, Bool.false_eq_true, ite_false]; linarith
  · rw [hz]; simp only [high, Bool.false_eq_true, ite_false]; linarith
  · simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_inj] at m3
    rw [m3]; exact hS

/-- **New slots.** -/
theorem near_ring (S : P1860.Fit y ω) {a : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ)
    (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = true) {I : ℕ → ℕ} (hI : P1847.Kid y.primary ω a (nd (surfaceInput y ω) a) σ I i) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < perimOf (nd (surfaceInput y ω) (kid a i))) :
    Near y ω (fun j => SlotAt y ω j a (I j + 1) k) (roof (surfaceInput y ω) a) φ := by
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
  have hdk : ¬ (kid a i = [] ∨ roof (surfaceInput y ω) a = kid a i) := by
    rintro (h | h)
    · exact n1 h
    · have := (P2176.roof_prefix (v := surfaceInput y ω) (a := a)).length_le
      rw [h] at this; omega
  have hsz : size (surfaceInput y ω) (kid a i) (roof (surfaceInput y ω) a) = perimOf q := by unfold size; rw [ite_eq_right n1]
  have hsign : P1823.SignAt (surfaceInput y ω).1 (kid a i) := by
    unfold P1823.SignAt; rw [F.tree.node (kid a i)]; exact hs
  refine ⟨φ / 2, (φ + perimOf q) / 2, kid a i, false, 0, fun _ => 0, by linarith, by linarith, .inr ⟨n1, n2, hsign, .inr ⟨a, i, rfl, rfl⟩⟩, ?_, ?_, by simp [Tends], ?_⟩
  · simp only [low, Bool.false_eq_true, ite_false]; linarith
  · rw [hsz]; simp only [high, Bool.false_eq_true, ite_false]; linarith
  have tI := at_tendsto g hv hI
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k σ - perimOf q)) := by
    have := lim_before g hv b5 hG hI le_rfl tI (.of_forall fun _ => le_rfl) k
    rwa [hL] at this
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k σ)) :=
    lim_after g hv b5 hG hI le_rfl ((at_next hG hI).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) k
  have top : Tendsto (fun j => ((len y.primary ω a j (I j) k : ℝ) + (φ + perimOf q) / 2 * y.primary.scale j) / y.primary.scale j) atTop (𝓝 (sideOf p k σ - perimOf q + (φ + perimOf q) / 2)) :=
    (lB.add (P1798.self_lim hP _)).congr fun j => (add_div _ _ _).symm
  filter_upwards [hkid, ev_lt hP top lA (by linarith), hP.eventually_gt_atTop 0] with j ⟨e, c, q1, q2, q3⟩ k1 k2 n x ℓ m1 m2 m3 hS
  have n0 : 0 < n := by exact_mod_cast (mul_pos (show 0 < φ / 2 by linarith) k2).trans_le m1
  have hlt : len y.primary ω a j (I j) k + n < len y.primary ω a j (I j + 1) k := by exact_mod_cast (show (len y.primary ω a j (I j) k : ℝ) + n < len y.primary ω a j (I j + 1) k by linarith)
  simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_inj] at m3
  subst m3
  obtain ⟨z, hz⟩ := P1798.state_ex q1
  have hw := P1798.state_next q1
  obtain ⟨hpe, -, -⟩ := request_fair hz q1
  have hst := hpe.2.2.2.1
  rw [P1798.state_len hz, P1798.state_len hw] at hst
  obtain ⟨runs, hr⟩ := P2220.face_of (i := k) hst (show len y.primary ω a j (I j) k < len y.primary ω a j (I j + 1) k by omega)
  have hl := P2220.face_len hpe hr
  rw [side_len hw, side_len hz] at hl
  have hl : len y.primary ω a j (I j + 1) k + 2 = len y.primary ω a j (I j) k + runs.length := hl
  unfold P2179.Ring
  rw [ite_eq_right hdk]
  exact ⟨a, i, rfl, c, e, I j, k, runs, q2, q1, by rw [P2066.kid_child]; exact q3, by rw [sg_name]; exact hr, n0, by omega, hS⟩

/-- **Slots which stay.** -/
theorem near_keep {a : S12.Address} {p : S12.PrimaryNode} (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < life p) {f h : ℕ → ℕ}
    (hf : Stop y.primary ω a p 1 f s) (hh : Stop y.primary ω a p 1 h t) (hle : ∀ᶠ j in atTop, f j ≤ h j) {k : Fin 2} {l D : ℝ} (h0 : 0 < l) (h1 : l < D) (hup : ∀ r, s ≤ r → r ≤ t → D ≤ sideOf p k r) {d : S12.Address}
    (H : Near y ω (fun j => SlotAt y ω j a (f j) k) d (sideOf p k s - l)) : Near y ω (fun j => SlotAt y ω j a (h j) k) d (sideOf p k t - l) := by
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min l (D - l) from lt_min h0 (by linarith))
  simp only [lt_min_iff] at d1
  obtain ⟨v, v1, v2⟩ := into_keep S hv hF hst ht hf hh hle (k := k) (u := sideOf p k t - l - δ) (w := sideOf p k t - l + δ) (D := D) (by linarith) (by linarith) (by linarith) hup
  refine near_into S.sam.fine.base.scale H v2 v1 (by linarith) (by linarith) ?_ (by linarith [hup s le_rfl hst])
  simp only [spot, Bool.false_eq_true, ite_false]; ring

/-- **Slots at time 0** are slots of the whole rim; x is the place on the rim. -/
theorem near_start {a : S12.Address} {p : S12.PrimaryNode} (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) (k : Fin 2) {φ x : ℝ} (h0 : 0 < φ) (h1 : φ < sideOf p k 0) (m : ℤ)
    (hx : x = (if k = 0 then sourceOf p * perimOf p + φ else sourceOf p * perimOf p - φ) + m * perimOf p) (x0 : 0 < x) (x1 : x < perimOf p) {d : S12.Address} (H : Near y ω (fun j => RimAt y ω j a) d x) :
    Near y ω (fun j => SlotAt y ω j a 0 k) d φ := by
  have g := S.sam.fine.base
  have hP := g.scale
  obtain ⟨l0, pl, sl, sle⟩ := src_lim S hv hF
  have mk : Tendsto (fun j => (len y.primary ω a j 0 k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k 0)) := start_lim g hv hF l0 k
  have fe := first_ev S.sam.typ hv
  set per : ℕ → ℕ := fun j => len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 with hper
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (min φ (sideOf p k 0 - φ)) (perimOf p - x) from lt_min (lt_min h0 (by linarith)) (by linarith))
  simp only [lt_min_iff] at d1
  obtain ⟨⟨d1, d2⟩, d3⟩ := d1
  set τ : Bool := !decide (k = 0) with hτ
  set v : ℕ → ℤ := fun j => (src y.primary ω a j : ℤ) + m * per j with hvd
  have hvT : Tends y v (sourceOf p * perimOf p + m * perimOf p) := (sl.add (pl.const_mul (m : ℝ))).congr fun j => by simp only [hvd, hper]; push_cast; ring
  have hsp : x = spot τ (sourceOf p * perimOf p + m * perimOf p) φ := by
    rw [hx, hτ]
    by_cases hk : k = 0 <;> simp [spot, hk] <;> ring
  refine near_into hP H (a := φ - δ) (b := φ + δ) (τ := τ) (v := v) ?_ hvT (by linarith) (by linarith) hsp x0
  obtain ⟨η, e0, e1⟩ := exists_between (show 0 < (perimOf p - x - δ) / 1 by linarith)
  filter_upwards [fe, ev_lt hP (P1798.self_lim hP (φ + δ)) mk (by linarith), hP.eventually_gt_atTop 0, hvT.near hP (show 0 < η / 2 by linarith), ev_lt hP (P1798.self_lim hP (x + δ + η / 2)) pl (by linarith)]
    with j ⟨d, z0, c1, c2, c3, _, c4, c5⟩ q1 q2 q5 q6 n X ℓ r1 r2 r3 ⟨z, hz, hl⟩
  obtain rfl : z = z0 := Option.some.inj (hz.symm.trans c2)
  have n0 : 0 < n := by exact_mod_cast (mul_pos (show 0 < φ - δ by linarith) q2).trans_le r1
  have n1 : n < len y.primary ω a j 0 k := by exact_mod_cast r2.trans_lt q1
  have hpj : per j = len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 := rfl
  have q6 : (x + δ + η / 2) * y.primary.scale j < per j := by exact_mod_cast q6
  have hX : X < per j := by
    have q5 := abs_le.1 q5
    have : (X : ℝ) = ((if τ then v j - n else v j + n : ℤ) : ℝ) := by rw [← r3]; rfl
    have h : (X : ℝ) < per j := by
      rw [this]
      refine lt_of_le_of_lt ?_ q6
      rw [hsp]
      cases τ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at r1 r2 q5 ⊢ <;> push_cast <;> linarith [q5.1, q5.2]
    exact_mod_cast h
  have q3 := side_len (i := k) hz
  change _ = len y.primary ω a j 0 k at q3
  have hb := P2217.label_back z.frame k n0 (by omega) hl
  rw [q3] at hb
  refine ⟨d, c1, ?_⟩
  have r4 : X = (if k = 0 then src y.primary ω a j + n else src y.primary ω a j + per j - n) % per j := by
    have r5 : (X : ℤ) = (X : ℤ) % per j := (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hX)).symm
    zify
    rw [r5, r3]
    by_cases hk : k = 0
    · simp only [hτ, hk, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hvd]
      rw [show (src y.primary ω a j : ℤ) + m * per j + n = src y.primary ω a j + n + m * per j by ring, Int.add_mul_emod_self_right]
    · have hn : n ≤ src y.primary ω a j + per j := by
        have : len y.primary ω a j 0 k < per j := by rw [hpj]; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
        omega
      simp only [hτ, hk, decide_false, Bool.not_false, ite_true, ite_false, hvd]
      rw [show (src y.primary ω a j : ℤ) + m * per j - n = src y.primary ω a j + per j - n + (m - 1) * per j by ring, Int.add_mul_emod_self_right, Nat.cast_sub hn]
      push_cast; rfl
  rw [r4]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ite_true] at hb n1 ⊢
    rw [← hb, c4 _ (by omega), c3, show src y.primary ω a j + len y.primary ω a j 0 0 - (len y.primary ω a j 0 0 - n) = src y.primary ω a j + n by omega]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false] at hb n1 ⊢
    rw [← hb, c5 _ (by omega), c3, show src y.primary ω a j + len y.primary ω a j 0 0 + 2 + (len y.primary ω a j 0 1 - n) = src y.primary ω a j + per j - n by omega]

end CriticalFK.P2262
