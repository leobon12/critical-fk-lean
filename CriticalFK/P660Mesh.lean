import CriticalFK.P660Fine

/-! P660: the four moduli of `I01.ExplorationMesh` at one sample of the glued sphere, from the estimates in the frames of the two disks. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The estimates of one caller, with everything which is used of its partner. -/
def Fine (C : FineClause) (κ η : ℝ) (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (zz : Bool → Z) (E : Bool → ST3.Sphere ≃ₜ ST3.Sphere) (x : PalmSample)
    (H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere) (side : Bool) (a : List ℕ) (n : ℕ) : Prop :=
  ∃ (k' : ℕ) (x' : FiniteSample k') (c : _) (c' : FanCaller (ST1.representative x'.1.1)) (g : ST1.FlagSphere (ST1.representative x'.1.1).1.val → ST3.Sphere),
    finiteCaller x (sideAddress side a) = some c ∧ c.disk.filling.1 = c'.disk.filling.1 ∧ callerSteps x.2.1 c = callerSteps x' c' ∧
    StepsBeside (κ * η) x.2.1 x' c c' H (fun p => E side (g p)) ∧
    C _ x' c' g c'.disk.filling.1 (Φ.path (zz side) a).1.toReal (s (zz side) a n) (1 / ((n : ℝ) + 1))

/-- One side of a glued sphere: the estimate at one caller. -/
theorem glued_fine {C : FineClause} {κ : ℝ} (hκ : Transfer κ) {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {zz : Bool → Z}
    {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {η : ℝ} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)} {F : ∀ side, Frame (codeDisk w.1 side)}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (hG : Glued η x w E F H) (side : Bool) {a : List ℕ} {n d : ℕ} {ε : ℝ}
    (hs : ε ≤ Φ.size (zz side) a) (h1 : a.length < d) (h2 : ∀ i ∈ a, (i : ℝ) < 1 / ε) (h3 : (n : ℝ) < 1 / ε)
    (hC : CallersNear Φ none d ε (codeDisk w.1 side, w.2 side) (F side) (zz side))
    (hX : FineAt C Φ s d ε (codeDisk w.1 side, w.2 side) (F side) (zz side)) : Fine C κ η Φ s zz E x H side a n := by
  obtain ⟨c', h8, h9⟩ := hX a h1 h2 n h3
  obtain ⟨c'', h10, h11⟩ := hC a h1.le h2
  obtain rfl : c'' = c' := Option.some.inj (h10.symm.trans h8)
  have h12 : 0 < c''.disk.filling.1 := by
    by_contra h
    have h13 := h11.1
    have h0 : c''.disk.filling.1 = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg, one_mul] at h13
    linarith [le_abs_self (Φ.size (zz side) a)]
  have hG' := hG
  obtain ⟨b, m, e, -, hL, hJ, -, -⟩ := hG
  obtain ⟨J, hJ', h14⟩ := hL side (hJ side).1
  obtain rfl : J = (F side).cap := Option.some.inj (hJ'.symm.trans (hJ side).2)
  obtain ⟨c, h15, -, h16, -⟩ := h14 a c'' h8 h12
  have h17 := hκ η x w E F H hG' side a c c'' h8 h12 h15
  exact ⟨(F side).cap.index, seeded (F side).cap (w.2 side), c, c'', fun p => (F side).place p, h15, congrArg Sigma.fst h16.1.choose, h16.2.2.2.2.2.1, h17, h9⟩

/-- The frames of a term of the sequence. -/
theorem term_glued {X : Extra Z} {Φ : FanSpace T Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {η η' δ : ℝ} (g1 : η' ≤ η)
    (hE : ∀ side u v, dist u v < δ → dist (E side u) (E side v) < η) (g2 : η' ≤ δ) {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (hw : ∀ side, 0 < (codeDisk w.1 side).1)
    (h : Term Φ X zz E (x, w) η' H) : ∃ F : ∀ side, Frame (codeDisk w.1 side), Glued η x w E F H ∧
      ∀ side, ∃ d : ℕ, 1 / η' ≤ d ∧ ∃ ε, 0 < ε ∧ ε ≤ η' ∧ BoundaryNear ε (F side) (Φ.rooted (zz side) []) ∧
        CallersNear Φ none d ε (codeDisk w.1 side, w.2 side) (F side) (zz side) ∧ X d ε (codeDisk w.1 side, w.2 side) (F side) (zz side) := by
  obtain ⟨b, m, e, F, h2, h3, h4, h5⟩ := h
  refine ⟨F, ⟨b, m, e, h2, h3, fun side => ⟨hw side, (h4 side).1⟩, fun side t p q hp hq => ?_, h5.mono g1⟩, fun side => ?_⟩
  · obtain ⟨-, d, -, ε, -, hε, hS, -⟩ := h4 side
    exact hE side _ _ (((hS.2.1 t).resolve_right InsideOne.empty p q hp hq).trans_le (hε.trans g2))
  · obtain ⟨-, d, hd, ε, hε0, hε, hS, hC, hX⟩ := h4 side
    exact ⟨d, hd, ε, hε0, hε, hS.1, hC, hX⟩

/-- As fine as wanted. -/
theorem term_fine {C : FineClause} {κ : ℝ} (hκ : Transfer κ) {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {zz : Bool → Z}
    (hz : ∀ side, GoodFan Φ (zz side)) {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {η : ℝ} (hη : 0 < η) (side : Bool) (a : List ℕ) (n : ℕ) :
    ∃ η' > 0, ∀ (x : PalmSample) (w : P191.CutCode × (Bool → Seeds)) (H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere),
      (∀ side, 0 < (codeDisk w.1 side).1) → Term Φ (FineAt C Φ s) zz E (x, w) η' H →
      Fine C κ η Φ s zz E x H side a n ∧
      ∃ F : ∀ side, Frame (codeDisk w.1 side), Glued η x w E F H ∧ BoundaryNear η (F false) (Φ.rooted (zz false) []) := by
  choose δ hδ hE using fun side => uniform (f := E side) hη
  have hsp : 0 < Φ.size (zz side) a := (hz side).2.1 a
  have hM : (0 : ℝ) < (a.length : ℝ) + a.sum + n + 1 := by positivity
  have h00 := hδ false
  have h01 := hδ true
  obtain ⟨η', h0, h1⟩ := exists_between (show 0 < min η (min (min (δ false) (δ true)) (min (Φ.size (zz side) a) (1 / ((a.length : ℝ) + a.sum + n + 1)))) from
    lt_min hη (lt_min (lt_min h00 h01) (lt_min hsp (by positivity))))
  obtain ⟨g1, h1⟩ := lt_min_iff.1 h1
  obtain ⟨g2, h1⟩ := lt_min_iff.1 h1
  obtain ⟨g4, g5⟩ := lt_min_iff.1 h1
  have g6 : (a.length : ℝ) + a.sum + n + 1 < 1 / η' := by
    rw [lt_div_iff₀ h0]; rwa [lt_div_iff₀ hM, mul_comm] at g5
  refine ⟨η', h0, fun x w H hw h => ?_⟩
  obtain ⟨F, hG, hF⟩ := term_glued g1.le (δ := min (δ false) (δ true)) (fun side u v h => by
    cases side
    · exact hE false u v (h.trans_le (min_le_left _ _))
    · exact hE true u v (h.trans_le (min_le_right _ _))) g2.le hw h
  refine ⟨?_, F, hG, ?_⟩
  · obtain ⟨d, hd, ε, hε0, hε, -, hC, hX⟩ := hF side
    have hηε : 1 / η' ≤ 1 / ε := one_div_le_one_div_of_le hε0 hε
    have p1 := Nat.cast_nonneg (α := ℝ) a.length
    have p2 := Nat.cast_nonneg (α := ℝ) a.sum
    have p3 := Nat.cast_nonneg (α := ℝ) n
    refine glued_fine hκ hG side (hε.trans g4.le) ?_ (fun i hi => ?_) (by linarith) hC hX
    · have : (a.length : ℝ) < d := by linarith
      exact_mod_cast this
    · have : (i : ℝ) ≤ a.sum := by exact_mod_cast List.le_sum_of_mem hi
      linarith
  · obtain ⟨d, -, ε, -, hε, hB, -⟩ := hF false
    exact fun i s t ht p hp => (hB i s t ht p hp).trans_le (hε.trans g1.le)

/-- The perimeter of the caller at an address (0 if there is none). -/
def perAt (x : PalmSample) (A : S12.Address) : ℕ := ((finiteCaller x A).map fun c => c.disk.filling.1).getD 0

theorem perAt_eq {x : PalmSample} {A : S12.Address} {c} (h : finiteCaller x A = some c) : perAt x A = c.disk.filling.1 := by
  unfold perAt; rw [h]; rfl

theorem perAt_tendsto {Φ : FanSpace T Z} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} (h : PlacedAt Φ P x q e H) (side : Bool) (a : List ℕ) :
    Tendsto (fun j => (perAt (x j) (sideAddress side a) : ℝ) / P j) atTop (𝓝 (q.1 * Φ.size (q.2 side) a)) :=
  Metric.tendsto_nhds.2 fun ε hε => ((h ε hε).2 side a).mono fun j ⟨c, h1, h2⟩ => by
    rw [perAt_eq h1]; exact h2.1

theorem large_of_ratio {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {k : ℕ → ℕ} {R : ℝ} (hR : 0 < R)
    (h : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 R)) (N : ℕ) : ∀ᶠ j in atTop, N ≤ k j := by
  have h1 : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hP.const_mul_atTop (half_pos hR))
    filter_upwards [hP.eventually_gt_atTop 0, h.eventually (lt_mem_nhds (half_lt_self hR))] with j h1 h2
    rw [lt_div_iff₀ h1] at h2
    exact h2.le
  exact (tendsto_natCast_atTop_iff.1 h1).eventually_ge_atTop N

/-- All estimates of the plan. -/
abbrev AllFine : FineClause := Both RingFine (Both SweepFine EndFine)

/-- The pointwise data of one sample. -/
def oneData (P : ℕ → ℝ) (x : ℕ → PalmSample) (H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere)
    (L : PrimaryLimit) : PrimaryData Unit := ⟨Measure.dirac (), P, fun j _ => x j, fun _ => L, fun _ j => H j⟩

section one
variable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {B : ℝ → ℝ → PalmSample → Prop} {L : PrimaryLimit}

/-- The common part of the three estimates: near a caller everything holds up to `ε`, with the perimeter and the clock of the caller. -/
theorem fine_eventually {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1)
    (hT : Traced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) (side : Bool) (a : List ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, (∀ u v, dist u v < 1 / ((n : ℝ) + 1) → dist (E side u) (E side v) < ε / 3) ∧
      ∀ᶠ j in atTop, Fine AllFine κ (ε / (3 * κ)) Φ s q.2 E (x j) (H j) side a n := by
  obtain ⟨δ, hδ, hE⟩ := uniform (f := E side) (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun u v h => hE u v (h.trans hn), ?_⟩
  obtain ⟨hz, -, v, hv, hT⟩ := hT
  obtain ⟨η', h1, h2⟩ := term_fine (C := AllFine) (s := s) (E := E) hκ hz (show 0 < ε / (3 * κ) by positivity) side a n
  have hpos : ∀ side, ∀ᶠ j in atTop, 0 < (codeDisk (v j).1 side).1 := fun side => by
    filter_upwards [(hv side).eventually (lt_mem_nhds hr), hP.eventually_gt_atTop 0] with j h3 h4
    by_contra h
    have : (codeDisk (v j).1 side).1 = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at h3
    exact lt_irrefl _ h3
  filter_upwards [hT η' h1, hpos false, hpos true] with j h3 h4 h5
  exact (h2 (x j) (v j) (H j) (fun side => by cases side; exacts [h4, h5]) h3).1

theorem sweep_mesh {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : Traced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) :
    SweepMesh (oneData P x H L) () := by
  intro A ε hε
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  have h2k : ∀ᶠ j in atTop, 2 ≤ perAt (x j) (sideAddress side a) := large_of_ratio hP hR h3 2
  have h4 := P661.clock_ratio hP h2k h3
  set R := q.1 * Φ.size (q.2 side) a with hRd
  have hs0 := hs side a n
  refine ⟨s (q.2 side) a n * R / 2, by positivity, ?_⟩
  have h5 : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 R) → ∀ᶠ j in atTop, R / 2 < f j := fun h => h.eventually (lt_mem_nhds (half_lt_self hR))
  filter_upwards [h2, h5 h3, h5 h4, hP.eventually_gt_atTop 1] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g6 g7 g8 l r hlr hst
  have hP0 : 0 < P j := by linarith
  have hT0 : 0 < F05.peelingTime (P j) := by
    have := Real.log_pos g8; have := Real.pi_pos; unfold F05.peelingTime; positivity
  rw [perAt_eq g1, g2, lt_div_iff₀ hP0] at g6
  rw [perAt_eq g1, g2, lt_div_iff₀ hT0] at g7
  change Small ε (H j '' exploredCell (x j) (sideAddress side a) l r)
  rw [explored_eq g1]
  have h6 : Small (1 / ((n : ℝ) + 1)) (g '' takenCell x' c' l r) := by
    refine g5.2.1 l r (hlr.trans ?_) fun i e hl hi he => ?_
    · change _ * F05.peelingTime (P j) ≤ _
      nlinarith
    · have h7 : (callerSteps (x j).2.1 c)[i]? = some e.step := by rw [g3]; unfold callerSteps; rw [List.getElem?_map, he]; rfl
      unfold callerSteps at h7
      rw [List.getElem?_map, Option.map_eq_some_iff] at h7
      obtain ⟨e', h8, h9⟩ := h7
      have h10 := hst i e' hl hi (by change (requestTrace (x j) (sideAddress side a))[i]? = _; rw [trace_eq g1]; exact h8)
      rw [h9] at h10
      refine h10.trans ?_
      change _ * P j ≤ _
      nlinarith
  have h7 := (g4.1 l r).small (E := E side) h1 h6
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h7

end one
end CriticalFK.P660
