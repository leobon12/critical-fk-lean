import CriticalFK.P2013Sets
import CriticalFK.P1491Goals
import CriticalFK.P1491Good

/-! P2013: beginning and end of the inner exploration in the limit (`P1491.GapStartLimit`), for a limit path without jumps at the cuts. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491 P1930

section Final
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x o : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {e : PassageCase}

theorem image_disjoint {A B : Set ℂ} (hi : InjOn view (closedBall 0 1)) (hA : A ⊆ closedBall 0 1) (hB : B ⊆ closedBall 0 1) (hd : Disjoint A B) :
    Disjoint (view '' A) (view '' B) := by
  rw [disjoint_left] at hd ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h1⟩
  exact hd ha (hi (hB hb) (hA ha) h1 ▸ hb)

/-- All clauses of `P1491.StartSets`. -/
theorem Good.sets (K : Good e ρ G x o h s X view σ) : StartSets e ρ G o h (view '' closedBall 0 1)
    (view '' fill X (early' e s X (41/10 + 1/5))) (view '' fill X (late' e s X)) := by
  have hg := K.tr.geometry
  have hk := rims_of K.tr
  have C := K.limits
  have hc := K.tr.disc.cont
  have hi := K.tr.disc.inj
  obtain ⟨n1, n2, n3⟩ := sets_near C hg hk (c := 41/10 + 1/5) (by norm_num) (by norm_num)
  obtain ⟨f1, f2, f3⟩ := sets_far C hg hk
  have hvP := K.unit_large 0
  have near_in : ∀ᶠ n in atTop, nearStart e (ρ n) (unitPerimeter (ρ n)) (G n) ⊆ ((G n).state 0).cell := by
    filter_upwards [K.nums] with n hn using (K.drew n).near_sub (hn.1.cut.trans hn.1.long)
  have far_in : ∀ᶠ n in atTop, farStart e (ρ n) (G n) ⊆ ((G n).state 0).cell := Eventually.of_forall fun n => (K.drew n).far_sub
  have hcl : ∀ n, IsClosed ((G n).state 0).cell := fun n => P1491.cell_closed _
  have a1 := K.arc_near' (c := 4) (by norm_num) (by norm_num)
  have a2 := K.arc_near' (c := 6) (by norm_num) (by norm_num)
  have a3 := K.arc_deep (c := 6)
  have s1 : skel X (early' e s X (6 + 1/10 + 1/5)) ⊆ fill X (early' e s X (6 + 1/10 + 1/5)) := subset_union_left
  have s2 : skel X (below X.path ((e.regime.v : ℝ)/s) (6 - 1/10)) ⊆ fill X (below X.path ((e.regime.v : ℝ)/s) (6 - 1/10)) := subset_union_left
  have b1 : skel X (early' e s X (6 + 1/10 + 1/5)) ⊆ closedBall 0 1 := s1.trans (sets_near C hg hk (by norm_num) (by norm_num)).2.2
  have b2 : skel X (below X.path ((e.regime.v : ℝ)/s) (6 - 1/10)) ⊆ closedBall 0 1 :=
    s2.trans (fill_ball hg hk (C.below_sub (label_of hg).1 (by norm_num)))
  have b3 : IsCompact (skel X (early' e s X (6 + 1/10 + 1/5))) :=
    skel_compact hg (C.start_sub (label_of hg).1 (by norm_num)) fun _ => isCompact_Icc
  refine ⟨n1.image_of_continuousOn (hc.mono n3), n2.image _ (hc.mono n3), image_mono n3, f1.image_of_continuousOn (hc.mono f3),
    f2.image _ (hc.mono f3), image_mono f3, image_disjoint hi n3 f3 (near_far C hg hk (by norm_num) (by norm_num)),
    near_in.mono fun n hn => closure_minimal hn (hcl n), far_in.mono fun n hn => closure_minimal hn (hcl n), ?_,
    tends_closure K.near_all K.cont hcl near_in, ?_, tends_closure K.far_all K.cont hcl far_in, K.touch, ?_, ?_⟩
  · filter_upwards [K.nums, hvP] with n hn hP
    obtain ⟨b, hb⟩ := slotTrace_nonempty ((G n).state 0) (o n)
    have ho : o n < ((G n).state 0).filling.1 := by rw [(K.drew n).zero]; exact hn.2
    refine ⟨b, mem_iUnion₂.2 ⟨o n, ⟨ho, ?_⟩, hb⟩⟩
    change (cyc ((G n).state 0).filling.1 (o n) (o n) : ℝ) ≤ 4 * (e.regime.v : ℝ) * unitPerimeter (ρ n)
    have h0 : cyc ((G n).state 0).filling.1 (o n) (o n) = 0 := by
      unfold cyc
      rw [Nat.mod_eq_of_lt ho, Nat.add_sub_cancel' ho.le, Nat.mod_self, Nat.zero_min]
    rw [h0, Nat.cast_zero]
    linarith
  · intro ε hε
    filter_upwards [a1 ε hε] with n hn p hp
    obtain ⟨u, hu, h1⟩ := hn p hp
    have h2 : (4:ℝ) + 1/10 + 1/5 = 41/10 + 1/5 := by norm_num
    rw [h2] at hu
    exact ⟨u, image_mono subset_union_left hu, h1⟩
  · exact away_of a2 (b3.image_of_continuousOn (hc.mono b1)) (f1.image_of_continuousOn (hc.mono f3)).isClosed
      (image_disjoint hi b1 f3 ((near_far C hg hk (by norm_num) (by norm_num)).mono_left s1))
  · exact away_of a3 ((below_skel C hg (by norm_num)).image_of_continuousOn (hc.mono b2)) (n1.image_of_continuousOn (hc.mono n3)).isClosed
      (image_disjoint hi b2 n3 ((near_below C hg hk (by norm_num) (by norm_num) (by norm_num)).symm.mono_left s2))
end Final

/-- The perimeter of the disk in use, for all sizes. -/
theorem core_size {e : PassageCase} (he : e.regime.Valid) (hh : e.hasHelper = true) {r P : ℝ} {y w : TargetedSample}
    (ht : Tested e r P y) (hc : IsCore e r y w) : 1 < w.trace.perimeter ∧ coreSlot e r y < w.trace.perimeter := by
  obtain ⟨q, h⟩ := raw_of he hh ht.1
  have hP := h.hP
  obtain ⟨v0, v1, -, v3, v4⟩ := reals he
  have hS : w.trace = q.run.trace := by
    obtain ⟨x, E, -, hE, -, rfl⟩ := charge_read h.charge
    obtain ⟨E', hE', h1, h2, h3⟩ := hc
    obtain rfl := Option.some.inj (hE.symm.trans hE')
    unfold TargetedSample.trace
    rw [h1, h2, h3]
  have hp : w.trace.perimeter = (y.offspring e r).1 := by
    obtain ⟨x, E, -, -, -, rfl⟩ := charge_read h.charge
    rw [hS]; rfl
  have h1 := h.helperWidth he 0 (Nat.zero_le _)
  rw [← hS] at h1
  have h2 : (0:ℝ) ≤ recordBound e P := Nat.cast_nonneg _
  have h3 : (0:ℝ) < (e.regime.separation : ℝ) * P := mul_pos (by linarith) hP
  have h4 : (0:ℝ) < ((w.trace.height 0 - w.trace.floor 0 : ℤ) : ℝ) := by linarith
  have h5 : w.trace.height 0 - w.trace.floor 0 = (w.trace.perimeter : ℤ) - 1 := by
    simp [SegmentTrace.height, SegmentTrace.floor, SegmentTrace.path]
  have h6 : 0 < w.trace.height 0 - w.trace.floor 0 := by exact_mod_cast h4
  have h7 : 1 < w.trace.perimeter := by omega
  refine ⟨h7, ?_⟩
  rw [hp] at h7 ⊢
  exact Nat.mod_lt _ (by omega)

/-- `P1491.StartLimit` for a limit path without jumps at the rational multiples of `1/s`. -/
def StartLimitQuiet : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d → e.hasHelper = true →
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (y : ℕ → TargetedSample) (w : ℕ → PalmSample × TargetedSample)
    (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere),
    (∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (y n)) → (∀ n, IsCore e (ρ n) (y n) (w n).2) →
    (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) → ∀ s X view σ,
    Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ →
    (∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (Real.toNNReal ((q : ℝ) / s), a)) → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ N F, StartSets e (ρ ∘ θ) (fun n => drawnMain red (w (θ n)).2 (J (θ n))) (fun n => coreSlot e (ρ (θ n)) (y (θ n)))
        (fun n => h (θ n)) (view '' closedBall 0 1) N F

theorem StartLimitQuiet_of : StartLimitQuiet := by
  intro _ red d e he hh ρ hρ y w J h ht hc hJ hh' s X view σ hT hq
  have hsz := fun n => core_size he.1 hh (ht n) (hc n)
  have K : Good e ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) (fun n => coreSlot e (ρ n) (y n)) h s X view σ := {
    tr := hT
    rho := hρ
    quiet := hq
    valid := he.1
    nums := by
      filter_upwards [((unit_tendsto hρ).const_mul_atTop (reals he.1).1).eventually (eventually_ge_atTop 1)] with n hn
      exact ⟨nums_of he.1 hh (ht n) (hc n) hn, (hsz n).2⟩
    drew := fun n => drew_main (hJ n)
    one := fun n => by exact_mod_cast (hsz n).1
    word := hT.target.mono fun n hn => steps_lengths _ (w n).2.main (w n).2.target (w n).2.coins hn.1 hn.2
    cont := fun n => by rw [state_zero]; exact (hh' n).cont }
  exact ⟨id, strictMono_id, _, _, K.sets⟩

/-- The statement of the plan follows as soon as `Traced` excludes jumps at the cuts. -/
theorem StartLimit_of_quiet (H : ∀ {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
    {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ},
    Traced ρ G x h s X view σ → ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (Real.toNNReal ((q : ℝ) / s), a)) : P1491.StartLimit :=
  fun hD red d e he hh ρ hρ y w J h ht hc hJ hh' s X view σ hT =>
    StartLimitQuiet_of hD red d e he hh ρ hρ y w J h ht hc hJ hh' s X view σ hT (H hT)

end CriticalFK.P2013
#print axioms CriticalFK.P2013.StartLimitQuiet_of
#print axioms CriticalFK.P2013.StartLimit_of_quiet

/-- **`P1491.GapStartLimit`**, with the clause `quiet` in `Traced`. -/
theorem CriticalFK.P2013.GapStartLimit_of : CriticalFK.P1491.GapStartLimit := CriticalFK.P2013.StartLimit_of_quiet fun h => h.quiet
#print axioms CriticalFK.P2013.GapStartLimit_of
