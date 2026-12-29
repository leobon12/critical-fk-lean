import CriticalFK.P2052Front
import CriticalFK.P2052Count
import CriticalFK.P2052One
import CriticalFK.P2247Defs
import CriticalFK.P2134

/-! P2052: the choice of the constants. `exact_of`: the repaired `Case.Exact` for one case from the finite facts and the typical properties, each with its small mass. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051
open P2247 (Closed)

/-- `StepBack` and the comparison of the slots give the whole picture: if all slots near Z₁ are filled alike, then all contacts near Z₁ are the same. -/
def FromSlots (S S' : Scene) (η : ℝ) (Z : Set ℂ) : Prop := ∀ Z₁ : Set ℂ, (∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ 40 * η → x ∈ pt '' Z) →
  (∀ k y n a, (Fill S k y n a ∨ Fill S' k y n a) → (∃ x ∈ S.spot a, ∃ z ∈ pt '' Z₁, dist x z ≤ 20 * η) → Same S S' k y n) → S.Alike S' Z₁

theorem Forces.mono {C : Case} {Z : Set ℂ} {Q Q' : Scene → Scene → Prop} (h : ∀ S S' : Scene, S.Fit → S'.Fit → S'.data = S.data → Q S S' → Q' S S') (H : C.Forces Z Q) :
    C.Forces Z Q' := by
  intro bound θ hθ
  obtain ⟨η, hη, H⟩ := H bound θ hθ
  refine ⟨η, hη, H.mono fun j hj => (measure_mono ?_).trans hj⟩
  rintro s ⟨hs, Λ, S', c, c', hn⟩
  exact ⟨hs, Λ, S', c, c', fun hq => hn (h _ _ c.fit c'.fit c'.data hq)⟩

/-- **Rings lie on the same sides**, from P2134. -/
theorem sided_forces (C : Case) (hB : Base) (Z : Set ℂ) : C.Forces Z Sided := by
  intro bound θ hθ
  by_cases hM : ∃ x P m, P2134.Model C.c x P m
  · obtain ⟨x, P, m, M⟩ := hM
    refine ⟨1, one_pos, .of_forall fun j => ?_⟩
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro s ⟨hs, Λ, S', c, c', hn⟩
    exact hn (P2134.Model.sided (S := C.scene j s) M c.fit c'.fit c'.data)
  · refine ⟨1, one_pos, ?_⟩
    have hz : ∀ᵐ z ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ᶠ j in atTop, z ∉ (fun _ : ℕ => (univ : Set (C.Ω × MosaicMarks))) j := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
        (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (mf j)))
      refine (ae_restrict_iff' hS).2 ?_
      filter_upwards [P2134.model_ae C hB.1 hB.2.1] with z hz h1
      exact absurd (hz ((h1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2)) hM
    filter_upwards [(P2046.case_stable C bound).vanish (C := fun _ => univ) (fun _ => .univ) hz hθ] with j hj
    exact (measure_mono (subset_univ _)).trans hj

theorem ten {α : Type} [MeasurableSpace α] (μ : Measure α) {θ : ℝ≥0∞} (A : Fin 10 → Set α) (h : ∀ i, μ (A i) ≤ θ / 10) : μ (⋃ i, A i) ≤ θ := by
  refine (measure_iUnion_fintype_le μ A).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).le

/-- **The deterministic part**: two candidates with the same head, if S has the typical properties. -/
theorem alike_of {S S' : Scene} {η : ℝ} {Z Z₁ : Set ℂ} {N : ℕ} (H : Pair S S' η Z N) (O : Once S) (O' : Once S') (hB : StepBack S S' η Z) (hX : FromSlots S S' η Z)
    {κ ρ r r₀ r₁ : ℝ} {L : ℕ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hM : PortMesh Z κ ρ S) (hL : (L : ℝ) ≤ ρ * S.real.scale)
    (hlong : ∀ k y n v, Slot S k y n v → ∀ m ≤ L, ∃ v', Slot S k y m v') (hbad : (Bad S S' Z₁ r₁).encard < L + 1)
    (hZ : ∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ r₀ → x ∈ pt '' Z) (hr : N * (κ + 10 * η) + 40 * η ≤ r) (hr₁ : r₁ + r ≤ r₀)
    (hs : 20 * η + ((group S).length + 1) * (2 * r) ≤ r₁) (h40 : 40 * η ≤ r₀) : S.Alike S' Z₁ :=
  hX Z₁ (fun x z hz hd => hZ x z hz (hd.trans h40)) fun k y n a hf ⟨x, hx, z, hz, hd⟩ =>
    descend H.twins O O' hB H.live hη hκ hM hL hlong hbad hZ hr hr₁ _ k y n a (age_le k) hf ⟨x, hx, z, hz, by linarith⟩

/-- **The repaired `Case.Exact`** for one case. -/
theorem exact_of (C : Case) (hB : Base)
    (g2 : ∃ N : ℕ → ℕ, ∀ S S' : Scene, S.Fit → S'.Fit → S.data = S'.data → Plain S → Plain S' → Sided S S' → ∀ k, LocalRigid S S' (N S.data.1) k)
    (g4 : ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ bound θ, θ ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ Likely C Z bound θ (LargeRims Z ε δ))
    (g5 : ∀ Z, IsCompact Z → ∀ δ β : ℝ, 0 < δ → 0 < β → ∀ bound θ, θ ≠ 0 → ∃ κ : ℝ, 0 < κ ∧ Likely C Z bound θ (NearOnLoop Z δ β κ))
    (g6 : ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ bound θ, θ ≠ 0 → ∃ β : ℝ, 0 < β ∧ Likely C Z bound θ (LinesApart Z ε β))
    (g7 : ∀ Z, IsCompact Z → ∀ κ : ℝ, 0 < κ → ∀ bound θ, θ ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (PortMesh Z κ ρ))
    (g8 : ∀ Z, IsCompact Z → ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∀ bound θ, θ ≠ 0 → Likely C Z bound θ (ShortTrees Z ε ρ))
    (a1 : ∀ Z, IsCompact Z → C.Forces Z Linked)
    (a2 : ∀ Z, IsCompact Z → ∀ bound θ, θ ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (LongPorts ρ))
    (a4 : ∀ (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ), 0 ≤ η → Pair S S' η Z N → Closed S Z → Closed S' Z → FrontBack S S' η Z)
    (a5 : ∀ (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ), 0 ≤ η → Pair S S' η Z N → Closed S Z → Closed S' Z → FromSlots S S' η Z)
    (a6 : ∀ Z, IsCompact Z → C.Forces Z fun S _ => Closed S Z) : ExactR C := by
  obtain ⟨N₁, g2⟩ := g2
  obtain ⟨N₂, g3⟩ := facts_held
  obtain ⟨d, a3⟩ := order_once
  intro Z₁ Z hZ bound θ hθ
  let ν := P1856.localNumber ⟨C.c,C.b⟩
  let G := (C.c.groups.getD C.b.val []).length
  obtain ⟨N, hN1, hNa, hNb, hNd⟩ : ∃ N : ℕ, 1 ≤ N ∧ N₁ ν ≤ N ∧ N₂ ν ≤ N ∧ C.c.dim C.b ≤ N :=
    ⟨1 + N₁ ν + N₂ ν + C.c.dim C.b, by omega, by omega, by omega, by omega⟩
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨r₀, hr₀, hr⟩ := margin hZ
  have hθ' : θ / 10 ≠ 0 := (ENNReal.div_pos hθ (by norm_num)).ne'
  obtain ⟨r, hr0, hrG⟩ : ∃ r : ℝ, 0 < r ∧ 8 * ((G : ℝ) + 2) * r = r₀ := ⟨r₀ / (8 * ((G : ℝ) + 2)), by positivity, by field_simp⟩
  have hG0 : (0:ℝ) ≤ G * r := by positivity
  -- the walk
  obtain ⟨κw, hκw, hκwN⟩ : ∃ κ : ℝ, 0 < κ ∧ N * κ = r / 4 := ⟨r / (4 * N), by positivity, by field_simp⟩
  obtain ⟨ρw, hρw, l1⟩ := g7 Z hZ.2.1 κw hκw bound _ hθ'
  obtain ⟨ρl, hρl, l2⟩ := a2 Z hZ.2.1 bound _ hθ'
  let ρ₁ := min ρw ρl
  have hρ₁ : 0 < ρ₁ := lt_min hρw hρl
  let K : ℝ := N * (2 + 2 * N * (2 * N * (N * N + N)))
  have hK : 0 ≤ K := by positivity
  let ε₁ : ℝ := ρ₁ / (2 * (K + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hKε : K * ε₁ ≤ ρ₁ / 2 := by
    have : (K + 1) * ε₁ = ρ₁ / 2 := by simp only [ε₁]; field_simp
    nlinarith
  -- the window
  obtain ⟨δ, hδ, l3⟩ := g4 Z hZ.2.1 ε₁ hε₁ bound _ hθ'
  obtain ⟨β, hβ, l4⟩ := g6 Z hZ.2.1 ε₁ hε₁ bound _ hθ'
  obtain ⟨κ₁, hκ₁, l5⟩ := g5 Z hZ.2.1 δ β hδ hβ bound _ hθ'
  let m := min κ₁ r₀
  have hm : 0 < m := lt_min hκ₁ hr₀
  obtain ⟨κ, hκ, hκN⟩ : ∃ κ : ℝ, 0 < κ ∧ N * κ = m / 16 := ⟨m / (16 * N), by positivity, by field_simp⟩
  obtain ⟨ρ, hρ, l6⟩ := g7 Z hZ.2.1 κ hκ bound _ hθ'
  have l7 := g8 Z hZ.2.1 ε₁ ρ hε₁ hρ bound _ hθ'
  obtain ⟨η₁, hη₁, l8⟩ := a1 Z hZ.2.1 bound _ hθ'
  obtain ⟨η₂, hη₂, l9⟩ := sided_forces C hB Z bound _ hθ'
  obtain ⟨η₃, hη₃, l10⟩ := a6 Z hZ.2.1 bound _ hθ'
  let η := min (min (min η₁ η₂) η₃) (min (r / (100 * N)) (m / (1000 * N)))
  have hη : 0 < η := lt_min (lt_min (lt_min hη₁ hη₂) hη₃) (lt_min (by positivity) (by positivity))
  have e1 : N * η ≤ r / 100 := by
    calc N * η ≤ N * (r / (100 * N)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = r / 100 := by field_simp
  have e2 : N * η ≤ m / 1000 := by
    calc N * η ≤ N * (m / (1000 * N)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = m / 1000 := by field_simp
  have e3 : η ≤ N * η := by nlinarith
  have hmr : m ≤ r₀ := min_le_right _ _
  have hmκ : m ≤ κ₁ := min_le_left _ _
  refine ⟨η, hη, ?_⟩
  have hbig : ∀ᶠ j in atTop, (2 * G : ℝ) ≤ ρ₁ / 2 * C.x.primary.scale j :=
    ((scale_tendsto C).const_mul_atTop (half_pos hρ₁)).eventually_ge_atTop _
  filter_upwards [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, hbig, (scale_tendsto C).eventually_gt_atTop 0] with j b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 hj hP
  let W (Q : Scene → Prop) : Set (C.Ω × MosaicMarks) := {s | s ∈ C.Protects Z ∧ ¬ Q (C.scene j s)}
  let V (η : ℝ) (Q : Scene → Scene → Prop) : Set (C.Ω × MosaicMarks) :=
    {s | s ∈ C.Protects Z ∧ ∃ Λ S', (C.scene j s).Certified η Z Λ (C.scene j s).data ∧ S'.Certified η Z Λ (C.scene j s).data ∧ ¬ Q (C.scene j s) S'}
  let A : Fin 10 → Set (C.Ω × MosaicMarks) := ![W (PortMesh Z κw ρw), W (LongPorts ρl), W (LargeRims Z ε₁ δ), W (LinesApart Z ε₁ β), W (NearOnLoop Z δ β κ₁),
    W (PortMesh Z κ ρ), W (ShortTrees Z ε₁ ρ), V η₁ Linked, V η₂ Sided, V η₃ fun S _ => Closed S Z]
  refine (measure_mono ?_).trans (ten _ A (Fin.forall_fin_succ.2 ⟨b1, Fin.forall_fin_succ.2 ⟨b2, Fin.forall_fin_succ.2 ⟨b3, Fin.forall_fin_succ.2 ⟨b4,
    Fin.forall_fin_succ.2 ⟨b5, Fin.forall_fin_succ.2 ⟨b6, Fin.forall_fin_succ.2 ⟨b7, Fin.forall_fin_succ.2 ⟨b8, Fin.forall_fin_succ.2 ⟨b9, Fin.forall_fin_succ.2 ⟨b10, fun i => i.elim0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  rintro s ⟨hs, Λ, S', h, h', hn⟩
  by_contra hc
  have hc' : ∀ i, s ∉ A i := fun i hi => hc (mem_iUnion.2 ⟨i, hi⟩)
  have c1 := hc' 0
  have c2 := hc' 1
  have c3 := hc' 2
  have c4 := hc' 3
  have c5 := hc' 4
  have c6 := hc' 5
  have c7 := hc' 6
  have c8 := hc' 7
  have c9 := hc' 8
  have c10 := hc' 9
  replace c1 : PortMesh Z κw ρw (C.scene j s) := by_contra fun h => c1 ⟨hs, h⟩
  replace c2 : LongPorts ρl (C.scene j s) := by_contra fun h => c2 ⟨hs, h⟩
  replace c3 : LargeRims Z ε₁ δ (C.scene j s) := by_contra fun h => c3 ⟨hs, h⟩
  replace c4 : LinesApart Z ε₁ β (C.scene j s) := by_contra fun h => c4 ⟨hs, h⟩
  replace c5 : NearOnLoop Z δ β κ₁ (C.scene j s) := by_contra fun h => c5 ⟨hs, h⟩
  replace c6 : PortMesh Z κ ρ (C.scene j s) := by_contra fun h => c6 ⟨hs, h⟩
  replace c7 : ShortTrees Z ε₁ ρ (C.scene j s) := by_contra fun h => c7 ⟨hs, h⟩
  have m1 : η ≤ η₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : η ≤ η₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : η ≤ η₃ := (min_le_left _ _).trans (min_le_right _ _)
  replace c8 : Linked (C.scene j s) S' := by_contra fun hl => c8 ⟨hs, Λ, S', h.mono m1, h'.mono m1, hl⟩
  replace c9 : Sided (C.scene j s) S' := by_contra fun hl => c9 ⟨hs, Λ, S', h.mono m2, h'.mono m2, hl⟩
  replace c10 : Closed (C.scene j s) Z := by_contra fun hl => c10 ⟨hs, Λ, S', h.mono m3, h'.mono m3, hl⟩
  refine hn fun hh hcl => ?_
  set S := C.scene j s with hS
  have hd : S.data = S'.data := h'.data.symm
  have p1 := K19.plain_of h.fit
  have p2 := K19.plain_of h'.fit
  have n1 : S.data.1 = ν := rfl
  have n2 : S'.data.1 = ν := (congrArg Prod.fst h'.data).trans rfl
  have R : ∀ k, LocalRigid S S' (N₁ ν) k := fun k => by
    have := g2 S S' h.fit h'.fit hd p1 p2 c9 k
    rwa [n1] at this
  have live' : AllLive S' := live_rigid R c2.1
  obtain ⟨F, H⟩ := g3 S h.fit c2.1
  obtain ⟨F', H'⟩ := g3 S' h'.fit live'
  rw [n1] at F
  rw [n2] at F'
  have T : Twins S S' η Z N := twins_of h h' p1 p2 (F.mono hNb) (F'.mono hNb) H H' hNd fun k => (R k).mono hNa
  have PP : Pair S S' η Z N := ⟨⟨h.fit, h'.fit⟩, hd, T, c9, c8, hh, c2.1⟩
  obtain ⟨o1, o2⟩ := a3 S h.fit c2.1
  obtain ⟨o1', o2'⟩ := a3 S' h'.fit live'
  have hsc : S.real.scale = C.x.primary.scale j := rfl
  have hL : ((⌊ρ₁ * S.real.scale⌋₊ : ℕ) : ℝ) ≤ ρ₁ * S.real.scale := Nat.floor_le (by rw [hsc]; positivity)
  have hP' : 0 < S.real.scale := hP
  have hNκ : N * (κ + 10 * η) = N * κ + 10 * (N * η) := by ring
  have hNw : N * (κw + 10 * η) = N * κw + 10 * (N * η) := by ring
  have hsum : 2 * N * (κ + 10 * η) = 2 * (N * (κ + 10 * η)) := by ring
  have hm0 : m ≤ r₀ := hmr
  have hle : cnt (Bad S S' Z₁ (r₀ / 2)) ≤ N * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) + (2 * (group S).length : ℕ) :=
    bad_le T o2 hN1 (R := r₀ / 4) (r₀ := r₀) (κ₁ := κ₁) hη.le hκ.le (by positivity) hr
      (by linarith) (by rw [hsum, hNκ, hκN]; linarith) (by rw [hsum, hNκ, hκN]; linarith) c3 c5 c4 c6 c7
  have hbad : (Bad S S' Z₁ (r₀ / 2)).encard < (⌊ρ₁ * S.real.scale⌋₊ : ℕ∞) + 1 := bad_lt (G := G) (K := K) rfl hP' hε₁.le hle hKε hj
  have sb : StepBack S S' η Z := stepBack_of hη.le PP o1 o1' (a4 S S' η Z N hη.le PP c10 hcl)
  have fs : FromSlots S S' η Z := a5 S S' η Z N hη.le PP c10 hcl
  have hGG : ((group S).length : ℝ) = G := rfl
  have hr8 : 8 * (G * r) + 16 * r = r₀ := by rw [← hrG]; ring
  have q1 : N * (κw + 10 * η) + 40 * η ≤ r := by rw [hNw, hκwN]; linarith
  have q2 : r₀ / 2 + r ≤ r₀ := by linarith
  have q3 : 20 * η + ((group S).length + 1) * (2 * r) ≤ r₀ / 2 := by
    rw [hGG, show ((G:ℝ) + 1) * (2 * r) = 2 * (G * r) + 2 * r by ring]; linarith
  have q4 : 40 * η ≤ r₀ := by linarith
  have q5 : ((⌊ρ₁ * S.real.scale⌋₊ : ℕ) : ℝ) ≤ ρw * S.real.scale := hL.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hP'.le)
  have q6 : ∀ k y n v, Slot S k y n v → ∀ m ≤ ⌊ρ₁ * S.real.scale⌋₊, ∃ v', Slot S k y m v' := fun k y n v hv m hm =>
    c2.2 k y n v hv m (((Nat.cast_le (α := ℝ)).2 hm).trans (hL.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hP'.le)))
  exact alike_of PP o2 o2' sb fs hη.le hκw.le c1 q5 q6 hbad hr q1 q2 q3 q4
end CriticalFK.P2052
