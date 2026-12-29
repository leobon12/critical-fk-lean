import CriticalFK.P2262Chain

/-! P2262, part 10: **the partner slot of a bridge lies on a side of a ring, away from its root** (`settled`), which is open to the roof of the caller of the bridge. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250
open P1798 (sg ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt)
open P1823 (Stop)
open P2036 (nd)
open P2220 (side_len stay)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- What is used of a sample. -/
structure Tidy (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  calm : Calm y ω
  sourced : Sourced y ω
  clean : Clean (y.primary.limit ω)

theorem tidy_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hy : IsSurface .free y) : ∀ᵐ ω ∂y.primary.law, Tidy y ω := by
  filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy, P2219.ready_ae h1 h3 hy, P1163.labels_of hy, clean_of h1 h3 hy] with ω a1 a2 a3 a4 a5
  refine ⟨⟨a1, fun a => ?_, a3⟩, fun a => (a4 a).1, a5⟩
  have h := (a2 a).1
  have hv : (y.primary.limit ω).tree a = _ := a3.facts.tree.node a
  unfold P1160.val at h; rw [hv] at h; exact h

/-- **The partner slot of a bridge.** Its number in the side of the caller, before the jump, is the length of the side after the jump, plus 1. -/
theorem settled (T : Tidy y ω) {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k τ) (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = false)
    {I : ℕ → ℕ} (hI : P1847.Kid y.primary ω a (nd (surfaceInput y ω) a) τ I i) :
    ∃ g r, Sides (surfaceInput y ω) g (roof (surfaceInput y ω) a) ∧ 0 < r ∧ r < size (surfaceInput y ω) g (roof (surfaceInput y ω) a) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ℓ, requestState (y.primary.finite j ω) a (I j) = some z →
      (z.frame.sideList (sg k))[len y.primary ω a j (I j + 1) k + 1]? = some ℓ → ∃ x : ℕ, P2179.Ring y ω j g (roof (surfaceInput y ω) a) x ℓ ∧ |(x : ℝ) - r * y.primary.scale j| ≤ ε * y.primary.scale j := by
  obtain ⟨S, hS, C⟩ := T
  have F := S.ready.facts
  have g := S.fit.sam.fine.base
  have hP := g.scale
  have hv := F.tree.node a
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  rw [hs] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  set p := nd (surfaceInput y ω) a with hp
  set P₀ := perimOf (nd (surfaceInput y ω) (kid a i)) with hP₀
  have nb := P143.leftNeBot b4
  have hL : Function.leftLim (sw p k) τ = sideOf p k τ + P₀ := leftLim_eq_of_tendsto b6
  have pos : 0 < sideOf p k τ := S.ready.pos a k τ b5
  have tot0 : 0 < tot (path p) τ := add_pos (S.ready.pos a 0 τ b5) (S.ready.pos a 1 τ b5)
  have hJ : J (side (path p) k).val τ := by
    unfold J
    rw [show Function.leftLim (side (path p) k).val τ = sideOf p k τ + P₀ from hL]
    change sideOf p k τ + P₀ ≠ sideOf p k τ; linarith
  -- the address, as in the law
  obtain ⟨σ, l, hl⟩ : ∃ σ l, S48.sideAddress σ l = a := ⟨_, _, P661.sideAddress_sideOf a⟩
  have hfall := C.fall σ l
  have hagain := C.again σ l
  have hnear := near_all S hS σ l
  rw [hl] at hfall hagain hnear
  -- a time shortly before the jump
  obtain ⟨m, hm, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' b4).1 (b6.eventually_const_lt (show sideOf p k τ + P₀ / 2 < sideOf p k τ + P₀ by linarith))
  obtain ⟨s, s1, s2⟩ := exists_between (show m < τ from hm)
  have hsl : (s : ℝ≥0∞) < life p := lt_trans (ENNReal.coe_lt_coe.2 s2) b5
  have high' : ∀ r, s ≤ r → r < τ → sideOf p k τ + P₀ / 2 < sideOf p k r := fun r r1 r2 => hsub ⟨s1.trans_le r1, r2⟩
  have hs' := high' s le_rfl s2
  obtain ⟨f, hf⟩ := stop_ex g hv hsl
  have N : Near y ω (fun j => SlotAt y ω j a (f j) k) (roof (surfaceInput y ω) a) (sideOf p k s - sideOf p k τ) :=
    near_level S hS hnear k pos (fun β m => ⟨fun h => hfall ⟨τ, (k, m, β), (fun _ => 0, fun _ => (0, 0, false)), tot0, hJ, .inl h⟩, fun t c h => hfall ⟨τ, (k, m, β), (t, c), tot0, hJ, .inr h⟩⟩) hsl hf (by linarith) fun r hr h =>
      hagain ⟨(r, τ), tot0, k, lt_of_le_of_lt hr s2, hJ, h⟩
  obtain ⟨u, w, g₀, t, κ, v, a1, a2, a3, a4, a5, a6, a7⟩ := N
  set φ := sideOf p k s - sideOf p k τ with hφ
  have r0 : low t κ u w < spot t κ φ ∧ spot t κ φ < high t κ u w := by
    cases t <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith
  refine ⟨g₀, spot t κ φ, a3, a4.trans r0.1, r0.2.trans a5, fun ε hε => ?_⟩
  have hE := floor_lim hP (show 0 ≤ sideOf p k τ + P₀ / 4 by linarith)
  have low' := P2217.stays g hv (S.fine a) s2 b5 hf hG hI.1 (k := k) (fun r r1 r2 => (show sideOf p k τ + P₀ / 4 < sideOf p k τ + P₀ / 2 by linarith).trans (high' r r1 r2)) (by rw [hL]; linarith) hE
  have lf : Tendsto (fun j => (len y.primary ω a j (f j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k s)) := P2217.stop_lim g hv (S.fine a) hsl hf le_rfl hf.1 (.of_forall fun _ => le_rfl) k
  have tI := at_tendsto g hv hI.1
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ)) :=
    lim_after g hv b5 hG hI.1 le_rfl ((at_next hG hI.1).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) k
  have lA1 := P2217.add_lim hP 1 lA
  have ln : Tends y (fun j => (len y.primary ω a j (f j) k : ℤ) - (len y.primary ω a j (I j + 1) k + 1 : ℕ)) φ := tends_sub lf lA1
  obtain ⟨η, e0, e1⟩ := exists_between (show 0 < min (min (φ - u) (w - φ)) (min (ε / 2) (low t κ u w)) from lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) a4))
  simp only [lt_min_iff] at e1
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e1
  filter_upwards [low', a7, ln.near hP e0, a6.near hP e0, ev_lt hP lA1 hE (by linarith), hP.eventually_gt_atTop 0, lt_ev g tendsto_id hf.1 tI (NNReal.coe_lt_coe.2 s2)] with j k1 k2 k3 k4 k5 k6 k7 z ℓ hz hℓ
  have k7 : f j ≤ I j := le_of_lt k7
  set H := len y.primary ω a j (I j + 1) k + 1 with hH
  have k5 : H < ⌊(sideOf p k τ + P₀ / 4) * y.primary.scale j⌋₊ := by exact_mod_cast k5
  obtain ⟨z0, hz0⟩ := P2078.state_earlier k7 hz
  rw [stay hz0 k7 hz fun r a1 a2 => k5.trans (k1 r a1 a2)] at hℓ
  have h5 := k5.trans (k1 (f j) le_rfl k7)
  have e2' := side_len (i := k) hz0
  change _ = len y.primary ω a j (f j) k at e2'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n + H = len y.primary ω a j (f j) k := ⟨_, Nat.sub_add_cancel h5.le⟩
  have hslot : SlotAt y ω j a (f j) k n ℓ := by
    refine ⟨z0, hz0, P2217.label_at _ _ (by omega) (by omega) ?_⟩
    rw [e2', show len y.primary ω a j (f j) k - n = H by omega]
    exact hℓ
  have hn' : (((len y.primary ω a j (f j) k : ℤ) - (H : ℕ) : ℤ) : ℝ) = n := by rw [← hn]; push_cast; ring
  rw [hn'] at k3
  have k3 := abs_le.1 k3
  have k4 := abs_le.1 k4
  set P := y.primary.scale j
  have m1 := mul_lt_mul_of_pos_right e1 k6
  have m2 := mul_lt_mul_of_pos_right e2 k6
  have m3 := mul_lt_mul_of_pos_right e3 k6
  have m4 := mul_lt_mul_of_pos_right e4 k6
  rw [sub_mul] at m1 m2
  have n1 : u * P ≤ n := by linarith
  have n2 : (n : ℝ) ≤ w * P := by linarith
  have wide : 0 ≤ ((if t then v j - n else v j + n : ℤ) : ℝ) := by
    cases t <;> simp only [low, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at m4 ⊢ <;> push_cast <;> linarith
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = if t then v j - n else v j + n := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast wide)⟩
  refine ⟨x, k2 n x ℓ n1 n2 hx hslot, ?_⟩
  have hx' : (x : ℝ) = ((if t then v j - n else v j + n : ℤ) : ℝ) := by rw [← hx]; rfl
  rw [hx']
  have m3 : 2 * (η * P) < ε * P := by linarith
  cases t <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

end CriticalFK.P2262
#print axioms CriticalFK.P2262.settled
