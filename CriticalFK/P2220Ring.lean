import CriticalFK.P2220Time
import CriticalFK.P1860

/-! P2220, part 3: the outer and the inner side of the ring of one birth stand opposite (`ring_close`): the slots of the caller near the height D just after the birth are near the slot of the child at the same fraction of the ring. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2220
open I01 S08 P1153 P1374 P1644 P2178
open P1798 (sg state_ex state_next ev_lt)
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid BornAt)

/-- The edge with the label ℓ. -/
def edg (x : PalmSample) (ℓ : ℕ) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ s : S03.TutteSide (ST1.representative x.2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s

theorem lies_edg {x : PalmSample} {A} {ℓ : ℕ} (h : P1312.Lies (ST1.representative x.2.1.1.1) A ℓ) : edg x ℓ ⊆ A := by
  intro p hp
  obtain ⟨b, hb, hp⟩ := mem_iUnion₂.1 hp
  exact h b hb hp

/-- The direction of the inner side: on the right it runs with the depth, on the left against it. -/
def dir : Rule := fun k _ => decide (k = 1)

theorem close_ev {P f : ℕ → ℝ} {x : ℝ} (hP : Tendsto P atTop atTop) (h : Tendsto (fun j => f j / P j) atTop (𝓝 x)) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, |f j - x * P j| ≤ η * P j := by
  filter_upwards [Metric.tendsto_nhds.1 h η hη, hP.eventually_gt_atTop 0] with j h1 h2
  rw [Real.dist_eq] at h1
  have e : f j - x * P j = (f j / P j - x) * P j := by field_simp
  rw [e, abs_mul, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_right h1.le h2.le

/-- The outer and the inner number, left: against each other. -/
theorem num_left {o o' H lA lB N ι d w r A : ℝ} (h1 : |H - d| ≤ A) (h2 : |lA - w| ≤ A) (h3 : |lB - (w - r)| ≤ A) (h4 : |ι - (r - (w - d))| ≤ A) (h5 : lA ≤ o + H) (h6 : o + H ≤ lA + 1)
    (h7 : lA + 2 = lB + N) (h8 : |o' - (N - ι)| ≤ 2 * A + 1) (h9 : 1 ≤ A) : |o - o'| + 1 ≤ 14 * A := by
  rw [abs_le] at h1 h2 h3 h4 h8
  obtain ⟨a1, b1⟩ := h1; obtain ⟨a2, b2⟩ := h2; obtain ⟨a3, b3⟩ := h3; obtain ⟨a4, b4⟩ := h4; obtain ⟨a8, b8⟩ := h8
  have : |o - o'| ≤ 13 * A := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The same, right: with each other. -/
theorem num_right {o o' H lA ι d w A : ℝ} (h1 : |H - d| ≤ A) (h2 : |lA - w| ≤ A) (h4 : |ι - (w - d)| ≤ A) (h5 : lA ≤ o + H) (h6 : o + H ≤ lA + 1)
    (h8 : |o' - ι| ≤ 2 * A + 1) (h9 : 1 ≤ A) : |o - o'| + 1 ≤ 14 * A := by
  rw [abs_le] at h1 h2 h4 h8
  obtain ⟨a1, b1⟩ := h1; obtain ⟨a2, b2⟩ := h2; obtain ⟨a4, b4⟩ := h4; obtain ⟨a8, b8⟩ := h8
  have : |o - o'| ≤ 13 * A := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {p q : S12.PrimaryNode}

theorem ring_close (S : P1860.Fit y ω) (S' : P1867.Seen y.primary ω) (hF : ∀ b v, (y.primary.limit ω).tree b = .inr v → Fine (side (path v), life v))
    (hp : nodeAt (surfaceInput y ω) a = some p) {i : ℕ} (hq : nodeAt (surfaceInput y ω) (kid a i) = some q) {k : Fin 2} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ) (hs : q.2.1 = true)
    {D : ℝ} (h1 : sideOf p k σ - perimOf q < D) (h2 : D < sideOf p k σ) {k' : Fin 2} {c' : ℝ} (hO : OnSide q (dir.at k q (sideOf p k σ - D)) k' c') :
    ∃ I n' : ℕ → ℕ, At y.primary ω a p I σ ∧ G (path p) σ ≠ 0 ∧ Goes y n' c' ∧ ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∃ ℓ', SlotAt y ω j (kid a i) 0 k' (n' j) ℓ' ∧
      ∃ w, requestState (y.primary.finite j ω) a (I j + 1) = some w ∧ len y.primary ω a j (I j) k ≤ D * y.primary.scale j ∧
        ∀ H v : ℕ, (w.frame.sideList (sg k))[H]? = some v → |(H : ℝ) - D * y.primary.scale j| ≤ s * y.primary.scale j →
          ∀ u ∈ edg (y.primary.finite j ω) v, ∀ u' ∈ edg (y.primary.finite j ω) ℓ', dist (y.primary.placement ω j u) (y.primary.placement ω j u') < ε := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  obtain ⟨I, hI, hk⟩ := P2078.kid_of S hb
  have hg := (F.jump_of hb).1
  obtain rfl : P2036.nd (surfaceInput y ω) a = p := Option.some.inj ((F.node_at a).symm.trans hp)
  set p := P2036.nd (surfaceInput y ω) a with hpd
  have hv : (y.primary.limit ω).tree a = .inr p := F.tree.node a
  have hqv : (y.primary.limit ω).tree (kid a i) = .inr q := P2036.nodeAt_inr hq
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := id hb
  cases Option.some.inj (hp.symm.trans b1)
  cases Option.some.inj (hq.symm.trans b2)
  rw [ite_eq_left hs] at b6
  have hσ : (σ : ℝ≥0∞) < life p := b5
  have hL : Function.leftLim (sw p k) σ = sideOf p k σ - perimOf q := by
    have := P143.leftNeBot b4
    exact leftLim_eq_of_tendsto b6
  set ρ := perimOf q with hρ
  set W := sideOf p k σ with hW
  have tI := at_tendsto g hv hI
  have tI' := (at_next hg hI).tendsto g hv
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (W - ρ)) := by
    have := lim_before g hv hσ hg hI le_rfl tI (.of_forall fun _ => le_rfl) k
    rwa [hL] at this
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 W) := lim_after g hv hσ hg hI le_rfl tI' (.of_forall fun _ => Nat.lt_succ_self _) k
  -- the slot of the child
  set x := dir.at k q (W - D) with hx
  have hx' : (k = 0 ∧ x = ρ - (W - D)) ∨ (k = 1 ∧ x = W - D) := by
    fin_cases k
    · exact .inl ⟨rfl, by simp [hx, Rule.at, dir, hρ]⟩
    · exact .inr ⟨rfl, by simp [hx, Rule.at, dir]⟩
  have x0 : 0 < x := by rcases hx' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> linarith
  have x1 : x < ρ := by rcases hx' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> linarith
  have hι := goes_floor hP x0.le
  set ι : ℕ → ℕ := fun j => ⌊x * y.primary.scale j⌋₊ with hιd
  obtain ⟨n', hn', hev⟩ := P2217.turn_of S hqv (hF _ _ hqv) x0 x1 hO hι
  refine ⟨I, n', hI, hg, hn', fun ε hε => ?_⟩
  obtain ⟨s₀, hs₀, hm⟩ := (S'.mesh ε hε).2 a
  have hgap : 0 < D - (W - ρ) := by linarith
  set η := min (s₀ / 32) ((D - (W - ρ)) / 4) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have η1 : η ≤ s₀ / 32 := min_le_left _ _
  have η2 : η ≤ (D - (W - ρ)) / 4 := min_le_right _ _
  refine ⟨η, η0, ?_⟩
  filter_upwards [hk, hev, hm, (S'.slice η η0).2 a, close_ev hP lB η0, close_ev hP lA η0, close_ev hP hι η0, ev_lt hP lB lA (by linarith), hP.eventually_gt_atTop (1 / η), hP.eventually_gt_atTop 0,
    hι.eventually_const_lt x0] with j ⟨e₀, c₀, q1, q2, q3⟩ ⟨ℓ', ⟨d, d1, d2⟩, d3⟩ m1 m2 m3 m4 m5 m6 m7 m8 m9
  set P := y.primary.scale j with hPd
  obtain ⟨z, hz⟩ := state_ex q1
  obtain ⟨hpe, hxz, -⟩ := request_fair hz q1
  have hw := state_next q1
  have m6 : len y.primary ω a j (I j) k < len y.primary ω a j (I j + 1) k := by exact_mod_cast m6
  have hst := hpe.2.2.2.1
  rw [P1798.state_len hz, P1798.state_len hw] at hst
  obtain ⟨runs, hr⟩ := face_of (i := k) hst m6
  have hl := face_len hpe hr
  rw [side_len hw, side_len hz] at hl
  have m7' : 1 ≤ η * P := by rw [div_lt_iff₀ η0] at m7; linarith
  have hηP : 4 * (η * P) ≤ (D - (W - ρ)) * P := by have := mul_le_mul_of_nonneg_right η2 m8.le; linarith
  have hsP : 32 * (η * P) ≤ s₀ * P := by have := mul_le_mul_of_nonneg_right η1 m8.le; linarith
  rw [sub_mul] at hηP
  have hlow := (abs_le.1 m3).2
  refine ⟨ℓ', d3, e₀.after, hw, by linarith, fun H v hH hHD u hu u' hu' => ?_⟩
  -- the outer slot
  obtain ⟨o, o1, o2, o3, o4⟩ := ring_slot hxz hpe hr (by
    rw [side_len hz]
    have : (len y.primary ω a j (I j) k : ℝ) ≤ H := by linarith [(abs_le.1 hHD).1]
    exact_mod_cast this) hH
  rw [side_len hw] at o2 o3
  -- the inner slot
  have hd : d.disk = e₀.child := by
    rw [P2066.kid_child] at d1
    cases d1.symm.trans q3
    exact P505.detachedCaller_disk _ _ _
  rw [hd] at d2
  have hι0 : 0 < ι j := by
    rw [lt_div_iff₀ m8, zero_mul] at m9; exact_mod_cast m9
  obtain ⟨o', r1, r2, r3⟩ := inner_slot hxz hpe hr (E := η * P) (fun lo hi k1 k2 => (m2 e₀ (List.mem_of_getElem? q1) _ runs hr lo hi k1 k2).le) hι0 d2
  -- both numbers are near (W - D) P
  have o2' : (len y.primary ω a j (I j + 1) k : ℝ) ≤ o + H := by exact_mod_cast o2
  have o3' : (o : ℝ) + H ≤ len y.primary ω a j (I j + 1) k + 1 := by exact_mod_cast o3
  have hl' : (len y.primary ω a j (I j + 1) k : ℝ) + 2 = len y.primary ω a j (I j) k + runs.length := by exact_mod_cast hl
  have k1 : |(o : ℝ) - o'| + 1 ≤ s₀ * P := by
    refine le_trans ?_ (show 14 * (η * P) ≤ s₀ * P by linarith)
    rcases hx' with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left (by rw [h]; rfl)] at r2
      rw [h', sub_mul, sub_mul] at m5
      rw [sub_mul] at m3
      exact num_left hHD m4 m3 m5 o2' o3' hl' r2 m7'
    · rw [ite_eq_right (by rw [h]; simp [sg])] at r2
      rw [h', sub_mul] at m5
      exact num_right hHD m4 m5 o2' o3' r2 m7'
  refine m1 (I j) z e₀ hz q1 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (P1480.slice_mono (min_le_left _ _) (by omega) (lies_edg o4 hu))) _
    (mem_image_of_mem _ (P1480.slice_mono (min_le_right _ _) (by omega) (lies_edg r3 hu')))
  push_cast
  rcases le_total (o : ℝ) o' with h | h
  · rw [min_eq_left h, max_eq_right h]; rw [abs_of_nonpos (by linarith)] at k1; linarith
  · rw [min_eq_right h, max_eq_left h]; rw [abs_of_nonneg (by linarith)] at k1; linarith

end CriticalFK.P2220
