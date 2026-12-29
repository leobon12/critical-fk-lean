import CriticalFK.P2242Time

/-! P2242: heights of one side at the end of a window which are close to each other carry sets which are close to each other (`close`), if neighbours meet, every set lies
in what its step takes off, and one ring is fine. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2242
open I01 S08 P1153 P1374 P1644 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- If a property of pairs which are close fails for all moduli, then it fails along an ultrafilter for pairs at distance o(P). -/
theorem along {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {D : ℕ → ℕ → ℕ → Prop} (hn : ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ h h' : ℕ, h ≤ h' → (h' : ℝ) - h ≤ ρ * P j → D j h h') :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∃ h h' : ℕ → ℕ, (∀ᶠ j in U, h j ≤ h' j ∧ ¬ D j (h j) (h' j)) ∧ Tendsto (fun j => ((h' j : ℝ) - h j) / P j) U (𝓝 0) := by
  push Not at hn
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently fun n : ℕ => (hn (1 / ((n : ℝ) + 1)) (by positivity)).and_eventually (hP.eventually_gt_atTop 0)
  choose h1 hp using h2
  choose h h' h3 h4 h5 using h1
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hinv : ∀ n, Function.invFun φ (φ n) = n := Function.leftInverse_invFun hφ.injective
  refine ⟨V.map φ, (map_mono hV).trans hφ.tendsto_atTop, fun j => h (Function.invFun φ j), fun j => h' (Function.invFun φ j), ?_, ?_⟩
  · refine show ∀ᶠ n in (V : Filter ℕ), h (Function.invFun φ (φ n)) ≤ h' (Function.invFun φ (φ n)) ∧ ¬ D (φ n) (h (Function.invFun φ (φ n))) (h' (Function.invFun φ (φ n))) from
      .of_forall fun n => ?_
    rw [hinv]; exact ⟨h3 n, h5 n⟩
  · refine show Tendsto (fun n => ((h' (Function.invFun φ (φ n)) : ℝ) - h (Function.invFun φ (φ n))) / P (φ n)) V (𝓝 0) from ?_
    simp only [hinv]
    refine squeeze_zero (fun n => div_nonneg (sub_nonneg.2 (by exact_mod_cast h3 n)) (hp n).le) (fun n => (div_le_iff₀ (hp n)).2 (h4 n)) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hV)

/-- The place of a step with respect to the jump step I (if there is a jump). -/
def part (J : Prop) (I i : ℕ) : Fin 3 := if J ∧ i = I then 0 else if J ∧ I < i then 1 else 2

theorem part_eq {J : Prop} {I i i' : ℕ} (h : part J I i = part J I i') : (i = I ∧ i' = I) ∨ (J → (i < I ∧ i' < I) ∨ (I < i ∧ I < i')) := by
  by_cases hJ : J
  · unfold part at h
    simp only [hJ, true_and] at h
    split_ifs at h with h1 h2 h3 h4 h5 <;> first | exact absurd h (by decide) | (first | exact .inl ⟨h1, by assumption⟩ | exact .inr fun _ => by omega)
  · exact .inr fun h => absurd h hJ

theorem close (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (hM : SweepMesh p ω) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) {A : ℕ → ℕ → Set ST1.Sphere}
    (hn : ∀ᶠ j in atTop, ∀ y, mn p ω a f f' s j ≤ y → y + 1 < len p ω a j (f' j) s → (A j y ∩ A j (y+1)).Nonempty)
    (hr : ∀ᶠ j in atTop, ∀ y i, Made p ω a f f' s j y i → A j y ⊆ p.placement ω j '' exploredCell (p.finite j ω) a i (i+1))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ i y y' : ℕ, Made p ω a f f' s j y i → Made p ω a f f' s j y' i → y ≤ y' → (y' : ℝ) - y ≤ r * p.scale j →
      ∀ q ∈ A j y, ∀ q' ∈ A j y', dist q q' < ε) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ h h' : ℕ, h ≤ h' → (h' : ℝ) - h ≤ ρ * p.scale j → mn p ω a f f' s j ≤ h → h' < len p ω a j (f' j) s →
      ∀ q ∈ A j h, ∀ q' ∈ A j h', dist q q' ≤ κ := by
  by_contra hc
  obtain ⟨U, hU, h, h', h1, hd⟩ := along g.scale hc
  have h2 : ∀ᶠ j in U, h j ≤ h' j ∧ mn p ω a f f' s j ≤ h j ∧ h' j < len p ω a j (f' j) s ∧ ¬ ∀ q ∈ A j (h j), ∀ q' ∈ A j (h' j), dist q q' ≤ κ :=
    h1.mono fun j q => ⟨q.1, by_contra fun q1 => q.2 fun q2 => absurd q2 q1, by_contra fun q1 => q.2 fun _ q2 => absurd q2 q1, fun q1 => q.2 fun _ _ => q1⟩
  have hm : ∀ᶠ j in U, ∀ y, h j ≤ y → y ≤ h' j → ∃ i, Made p ω a f f' s j y i := by
    filter_upwards [h2, hU W.le] with j q1 q2 y q3 q4 using made_ex q2 (q1.2.1.trans q3) (q4.trans_lt q1.2.2.1)
  obtain ⟨θ, θ', t1, t2, hθ⟩ := two_times g hv hF W s hU (h2.mono fun j q => q.1) hd hm
  have hε : 0 < κ / 6 := by positivity
  have jmp : ∀ θ : ℝ≥0, (θ : ℝ≥0∞) < life v → ∃ I : ℕ → ℕ, G (path v) θ ≠ 0 → At p ω a v I θ := fun θ ht => by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, fun h => absurd h0 h⟩
    · obtain ⟨I, hI⟩ := jump_at g hv ht h0; exact ⟨I, fun _ => hI⟩
  obtain ⟨I, hI⟩ := jmp θ t1
  obtain ⟨I', hI'⟩ := jmp θ' t2
  obtain ⟨δ, d0, hδ⟩ := near_small g hv hM hε θ hI
  obtain ⟨δ', d0', hδ'⟩ := near_small g hv hM hε θ' hI'
  obtain ⟨r, r0, hr'⟩ := hs _ hε
  have e1 := Filter.Eventually.filter_mono hU hδ
  have e2 := Filter.Eventually.filter_mono hU hδ'
  have e3 := Filter.Eventually.filter_mono hU hr'
  have e4 := Filter.Eventually.filter_mono hU hn
  have e5 := Filter.Eventually.filter_mono hU hr
  have e6 := Filter.Eventually.filter_mono hU (g.scale.eventually_gt_atTop 0)
  obtain ⟨j, ⟨b1, b2, b3, b4⟩, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := (h2.and (hm.and ((hθ _ (lt_min d0 d0')).and (e1.and (e2.and (e3.and (e4.and
    (e5.and ((hd.eventually_lt_const r0).and e6))))))))).exists
  refine b4 ?_
  rw [div_lt_iff₀ b13] at b12
  have c1 : ∀ y, ∃ i, h j ≤ y → y ≤ h' j → Made p ω a f f' s j y i := fun y => by
    by_cases q : h j ≤ y ∧ y ≤ h' j
    · obtain ⟨i, hi⟩ := b5 y q.1 q.2; exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose c hc using c1
  let cl : ℕ → Fin 3 × Bool := fun y => if |(c y : ℝ) / T p j - θ| < min δ δ' then (part (G (path v) θ ≠ 0) (I j) (c y), false) else
    (part (G (path v) θ' ≠ 0) (I' j) (c y), true)
  have hfin := chain (A := A j) (cl := cl) (h' := h' j) hε.le 6 Finset.univ (h j) (by simp) b1 (fun _ _ _ => Finset.mem_univ _)
    (fun y q1 q2 => b10 y (b2.trans q1) (by omega)) ?_
  · intro q hq q' hq'
    refine (hfin q hq q' hq').trans (le_of_eq ?_)
    push_cast; ring
  intro y y' q1 q2 q3 q4 q hq q' hq'
  have m1 := hc y q1 (q2.trans q3)
  have m2 := hc y' (q1.trans q2) q3
  have hi := m1.mono m2 q2
  have same : c y = c y' → dist q q' ≤ κ / 6 := fun e => by
    refine (b9 (c y') y y' (e ▸ m1) m2 q2 ?_ q hq q' hq').le
    have e1 : (h j : ℝ) ≤ y := by exact_mod_cast q1
    have e2 : (y' : ℝ) ≤ h' j := by exact_mod_cast q3
    linarith
  have run : Small (κ / 6) (p.placement ω j '' exploredCell (p.finite j ω) a (c y) (c y' + 1)) → dist q q' ≤ κ / 6 := fun e => by
    refine (e q (image_mono ?_ (b11 y _ m1 hq)) q' (image_mono ?_ (b11 y' _ m2 hq'))).le
    · rintro z ⟨i, e, z1, z2, z3⟩; exact ⟨i, e, z1, by omega, z3⟩
    · rintro z ⟨i, e, z1, z2, z3⟩; exact ⟨i, e, by omega, z2, z3⟩
  by_cases n1 : |(c y : ℝ) / T p j - θ| < min δ δ' <;> by_cases n2 : |(c y' : ℝ) / T p j - θ| < min δ δ' <;>
    simp only [cl, n1, n2, ite_true, ite_false, Prod.mk.injEq, and_true, and_false, reduceCtorEq] at q4
  · rcases part_eq q4 with e | e
    · exact same (e.1.trans e.2.symm)
    · exact run (b7 _ _ hi (n1.trans_le (min_le_left _ _)) (n2.trans_le (min_le_left _ _)) fun h0 => (e h0).imp (fun e => e.2) fun e => e.1)
  · have k1 := (b6 y _ q1 (q2.trans q3) m1).resolve_left n1
    have k2 := (b6 y' _ (q1.trans q2) q3 m2).resolve_left n2
    rcases part_eq q4 with e | e
    · exact same (e.1.trans e.2.symm)
    · exact run (b8 _ _ hi (k1.trans_le (min_le_right _ _)) (k2.trans_le (min_le_right _ _)) fun h0 => (e h0).imp (fun e => e.2) fun e => e.1)

end CriticalFK.P2242
#print axioms CriticalFK.P2242.close
