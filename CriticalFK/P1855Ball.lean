import CriticalFK.P1855Disk
import CriticalFK.P1244Local

/-! P1855: directions of loops in disjoint sets of loops, for the sphere (`all_fair`): given ALL unsigned loops, the directions of the loops in a set
which lies in one disk are independent fair coins. Local events pass from the disks (`P1243.event_tendsto`), and the local collections determine
the collection. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint BoundedContinuousFunction
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855.Fair
open S10 P38 P203 P1084 P1166 P1243 P1244

/-- The pole is on the left. -/
def Up (W : S10.Wall) : Prop := pole ∈ W.left
def Obeys (A B : Set ST3.Loop) (S : WallSystem) : Prop := ∀ W, Occurs S W → (W.loop ∈ A → Up W) ∧ (W.loop ∈ B → ¬Up W)

theorem labelled_up {p e k : Bool} {W : S10.Wall} (hW : W.Valid) (h : W = labelled p e k W.loop) : Up W ↔ W.leftPoint = pole := by
  have hl : W.leftPoint ∈ W.left := mem_connectedComponentIn hW.2
  constructor
  · intro hp
    by_contra hn
    have h1 : W.leftPoint = if e then pole else pt (rationalPoint (insideIndex W.loop)) := congrArg S10.Wall.leftPoint h
    cases e with
    | true => exact hn h1
    | false =>
      obtain ⟨h2, h3⟩ := outer_side hW (s := .left) hp
      have h4 : W.leftPoint ∈ offRegion W.loop (pt (rationalPoint (insideIndex W.loop))) := h3 ▸ hl
      have h5 : W.leftPoint = pt (rationalPoint (insideIndex W.loop)) := h1
      rw [h5] at h4
      exact h4.2 (mem_connectedComponentIn h2)
  · intro e; rw [e] at hl; exact hl

theorem obeysT_iff {A B : Set ST3.Loop} {S : WallSystem} :
    ObeysT A B S ↔ ∀ W, Occurs S W → (W.loop ∈ A → W.leftPoint = pole) ∧ (W.loop ∈ B → W.leftPoint ≠ pole) := by
  have key : ∀ {n W}, S n = some W → (slotSign S n = true ↔ W.leftPoint = pole) := fun {n W} h => by
    unfold slotSign selectedWall; rw [h]; simp
  constructor
  · rintro h W ⟨n, hn⟩
    exact ⟨fun hA => (key hn).1 ((h n).1 (mem_hits.2 ⟨W, hn, hA⟩)), fun hB e => by
      have h1 := (h n).2 (mem_hits.2 ⟨W, hn, hB⟩)
      rw [(key hn).2 e] at h1; exact Bool.noConfusion h1⟩
  · intro h n
    constructor
    · intro hn
      obtain ⟨W, hW, hA⟩ := mem_hits.1 hn
      exact (key hW).2 ((h W ⟨n, hW⟩).1 hA)
    · intro hn
      obtain ⟨W, hW, hB⟩ := mem_hits.1 hn
      exact Bool.eq_false_iff.2 fun e => (h W ⟨n, hW⟩).2 hB ((key hW).1 e)

/-- The loops in A. -/
def loopsIn (A : Set ST3.Loop) (S : WallSystem) : Set ST3.Loop := {L | L ∈ A ∧ ∃ W, Occurs S W ∧ W.loop = L}

theorem hits_encard {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (A : Set ST3.Loop) : (hits A S).encard = (loopsIn A S).encard := by
  have h1 : InjOn (fun n => (selectedWall S n).loop) (hits A S) := by
    intro n hn m hm e
    obtain ⟨W, hW, -⟩ := mem_hits.1 hn
    obtain ⟨V, hV, -⟩ := mem_hits.1 hm
    refine hS.2.1 n m W V hW hV ?_
    simpa [selectedWall, hW, hV] using e
  rw [← h1.encard_image]
  congr 1
  ext L
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨W, hW, hA⟩ := mem_hits.1 hn
    have : (selectedWall S n).loop = W.loop := by simp [selectedWall, hW]
    dsimp only
    rw [this]; exact ⟨hA, W, ⟨n, hW⟩, rfl⟩
  · rintro ⟨hA, W, ⟨n, hW⟩, rfl⟩
    exact ⟨n, mem_hits.2 ⟨W, hW, hA⟩, by simp [selectedWall, hW]⟩

def ball (n : ℕ) : Set ST3.Sphere := S43.disk ((n : ℝ) + 1)
def Within (n : ℕ) (A : Set ST3.Loop) : Prop := ∀ L ∈ A, L.trace ⊆ ball n

section Agree
variable {p : Bool} {n : ℕ} {S T : WallSystem} (h : Agree n S T) {A B : Set ST3.Loop}
include h

theorem agree_loops (hA : Within n A) : loopsIn A S = loopsIn A T := by
  ext L
  refine and_congr_right fun hL => ⟨fun ⟨W, h1, h2⟩ => ⟨W, (h W (h2 ▸ hA L hL)).1 h1, h2⟩, fun ⟨W, h1, h2⟩ => ⟨W, (h W (h2 ▸ hA L hL)).2 h1, h2⟩⟩

theorem agree_obeysT (hA : Within n A) (hB : Within n B) (ho : ObeysT A B S) : ObeysT A B T := by
  rw [obeysT_iff] at ho ⊢
  exact fun W hW => ⟨fun h1 => (ho W ((h W (hA _ h1)).2 hW)).1 h1, fun h1 => (ho W ((h W (hB _ h1)).2 hW)).2 h1⟩

theorem agree_local (hS : ValidSystem p S) (hT : ValidSystem p T) : localCollection (ball n) (unmarked S) = localCollection (ball n) (unmarked T) := by
  refine (filterCollection_eq_iff _ _ _).2 fun V hV => ?_
  rw [multiplicity_eq hS, multiplicity_eq hT]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  exact ⟨fun ⟨W, h1, h2⟩ => ⟨W, (h W (h2 ▸ hV)).1 h1, h2⟩, fun ⟨W, h1, h2⟩ => ⟨W, (h W (h2 ▸ hV)).2 h1, h2⟩⟩
end Agree

/-- The trees whose loops in the ball lie in C. -/
def treeSet (n : ℕ) (C : Set ST3.LoopCollection) : Set UnsignedTree := {T | localCollection (ball n) (unmarked (liftTree T)) ∈ C}

theorem mem_treeSet {n : ℕ} {C : Set ST3.LoopCollection} {S : WallSystem} : unsignedTree S ∈ treeSet n C ↔ localCollection (ball n) (unmarked S) ∈ C := by
  change localCollection _ (unmarked (liftTree (unsignedTree S))) ∈ C ↔ _
  rw [unmarked_liftTree]

theorem local_measurable (n : ℕ) : Measurable (localCollection (ball n)) := measurable_localCollection (P1243.isOpen_disk _)

theorem treeSet_measurable (n : ℕ) {C : Set ST3.LoopCollection} (hC : MeasurableSet C) : MeasurableSet (treeSet n C) :=
  ((local_measurable n).comp (measurable_unmarked.comp measurable_liftTree)) hC

variable {p : Bool} {Q : Measure WallSample}

/-- **The loops in one ball.** -/
theorem ball_fair (hF : S43.U6_1a) (hd : DiskSignFactorization) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) {n : ℕ} {A B : Set ST3.Loop}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (wA : Within n A) (wB : Within n B) {C : Set ST3.LoopCollection}
    (hC : MeasurableSet C) (k : ℕ) :
    Q {x | x.2 ∈ {S | (unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S}} =
      (1 / 2 : ℝ≥0∞) ^ k * Q {x | x.2 ∈ {S | unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k}} := by
  have wAB : Within n (A ∪ B) := fun L hL => hL.elim (wA L) (wB L)
  have m0 : MeasurableSet {S | unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k} :=
    (measurable_unsignedTree (treeSet_measurable n hC)).inter (encard_measurable (hA.union hB) k)
  have m1 : MeasurableSet {S | (unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S} := m0.inter (obeysT_measurable hA hB)
  have i0 : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T → S ∈ {S | unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k} →
      T ∈ {S | unsignedTree S ∈ treeSet n C ∧ (hits (A ∪ B) S).encard = k} := by
    rintro S T hS hT h ⟨h1, h2⟩
    refine ⟨mem_treeSet.2 ?_, ?_⟩
    · rw [← agree_local h hS hT]; exact mem_treeSet.1 h1
    · rw [hits_encard hT, ← agree_loops h wAB, ← hits_encard hS]; exact h2
  have t0 := event_tendsto hF hg hl n m0 i0
  have t1 := event_tendsto hF hg hl n m1 fun S T hS hT h ⟨h1, h2⟩ => ⟨i0 S T hS hT h h1, agree_obeysT h wA wB h2⟩
  refine tendsto_nhds_unique t1 (((ENNReal.Tendsto.const_mul t0 (.inr ?_))).congr fun R => (disk_fair hF hd p R hA hB hAB (treeSet_measurable n hC) k).symm)
  exact ENNReal.pow_ne_top (by simp)

theorem Within.mono {n m : ℕ} (h : n ≤ m) {A : Set ST3.Loop} (hA : Within n A) : Within m A := fun L hL => (hA L hL).trans (P1166.disk_mono h)

/-- **All loops.** -/
theorem all_fairT (hF : S43.U6_1a) (hd : DiskSignFactorization) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) {n : ℕ} {A B : Set ST3.Loop}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (wA : Within n A) (wB : Within n B) {C : Set ST3.LoopCollection}
    (hC : MeasurableSet C) (k : ℕ) :
    Q {x | unmarked x.2 ∈ C ∧ (hits (A ∪ B) x.2).encard = k ∧ ObeysT A B x.2} =
      (1 / 2 : ℝ≥0∞) ^ k * Q {x | unmarked x.2 ∈ C ∧ (hits (A ∪ B) x.2).encard = k} := by
  have := hg.probability
  have mu : Measurable fun x : WallSample => unmarked x.2 := measurable_unmarked.comp measurable_snd
  have e0 : MeasurableSet {x : WallSample | (hits (A ∪ B) x.2).encard = k} := measurable_snd (encard_measurable (hA.union hB) k)
  have e1 : MeasurableSet {x : WallSample | (hits (A ∪ B) x.2).encard = k ∧ ObeysT A B x.2} := e0.inter (measurable_snd (obeysT_measurable hA hB))
  let μ1 := (Q.restrict {x | (hits (A ∪ B) x.2).encard = k ∧ ObeysT A B x.2}).map fun x => unmarked x.2
  let μ2 := (1 / 2 : ℝ≥0∞) ^ k • (Q.restrict {x | (hits (A ∪ B) x.2).encard = k}).map fun x => unmarked x.2
  have ht : (1 / 2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have f2 : IsFiniteMeasure μ2 := Measure.smul_finite _ ht
  have hloc : ∀ m, n ≤ m → μ1.map (localCollection (ball m)) = μ2.map (localCollection (ball m)) := fun m hm => by
    ext D hD
    have hD' := local_measurable m hD
    have h := ball_fair hF hd hg hl hA hB hAB (wA.mono hm) (wB.mono hm) hD k
    rw [Measure.map_apply (local_measurable m) hD, Measure.map_apply (local_measurable m) hD, Measure.map_apply mu hD', Measure.restrict_apply (mu hD'),
      Measure.smul_apply, Measure.map_apply mu hD', Measure.restrict_apply (mu hD'), smul_eq_mul]
    convert h using 2
    · ext x
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨mem_treeSet.2 h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨mem_treeSet.1 h1, h2, h3⟩⟩
    · congr 1
      ext x
      exact ⟨fun ⟨h1, h2⟩ => ⟨mem_treeSet.2 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨mem_treeSet.1 h1, h2⟩⟩
  have hsup : ∀ᵐ x ∂Q, PlaneSupported (unmarked x.2) := by
    filter_upwards [hg.valid, hg.avoids_pole] with x h1 h2 using planeSupported_unmarked h1 h2
  have hlim : ∀ᵐ x ∂Q, Tendsto (fun m => localCollection (ball m) (unmarked x.2)) atTop (𝓝 (unmarked x.2)) := hsup.mono fun x hx => localCollection_tendsto hx
  have hlim' : ∀ {E : Set WallSample}, ∀ᵐ Γ ∂(Q.restrict E).map fun x => unmarked x.2, Tendsto (fun m => localCollection (ball m) Γ) atTop (𝓝 Γ) := fun {E} => by
    refine (ae_map_iff mu.aemeasurable ?_).2 (ae_restrict_of_ae hlim)
    exact measurableSet_tendsto_fun (fun m => local_measurable m) measurable_id
  have key : ∀ (ν : Measure ST3.LoopCollection) [IsFiniteMeasure ν] (_ : ∀ᵐ Γ ∂ν, Tendsto (fun m => localCollection (ball m) Γ) atTop (𝓝 Γ))
      (f : ST3.LoopCollection →ᵇ ℝ), Tendsto (fun m => ∫ Γ, f Γ ∂ν.map (localCollection (ball m))) atTop (𝓝 (∫ Γ, f Γ ∂ν)) := fun ν _ h f => by
    simp only [integral_map (local_measurable _).aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun m => (f.continuous.measurable.comp (local_measurable m)).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun Γ => f.norm_coe_le_norm _) (h.mono fun Γ hΓ => (f.continuous.tendsto Γ).comp hΓ)
  have main : μ1 = μ2 := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    refine tendsto_nhds_unique (key μ1 hlim' f) ((key μ2 (Measure.ae_smul_measure hlim' _) f).congr' ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [hloc m hm]
  have h := congrArg (fun μ => μ C) main
  dsimp only [μ1, μ2] at h
  rw [Measure.map_apply mu hC, Measure.restrict_apply (mu hC), Measure.smul_apply, Measure.map_apply mu hC, Measure.restrict_apply (mu hC), smul_eq_mul] at h
  exact h

/-- Under the limit law the stored point tells the side of the pole. -/
theorem stored_up (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (n : ℕ) :
    ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → W.loop.trace ⊆ ball n → (Up W ↔ W.leftPoint = pole) := by
  refine ae_iff.2 (le_antisymm (P1197.transfer_le hF hg hl n (P := fun S => ∀ W, Occurs S W → W.loop.trace ⊆ ball n → (Up W ↔ W.leftPoint = pole))
    (fun S T _ _ h hS W hW hn => hS W ((h W hn).2 hW) hn) (Eventually.of_forall fun R => ?_)) zero_le)
  refine le_of_eq (ae_iff.1 ?_)
  filter_upwards [disk_labelled hF p R, mixedDiskSamples_valid hF p R] with x h1 h2 W hW _
  exact labelled_up (h2.1 W hW).1 (h1 W hW)

theorem all_fair (hF : S43.U6_1a) (hd : DiskSignFactorization) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) {n : ℕ} {A B : Set ST3.Loop}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (wA : Within n A) (wB : Within n B) {C : Set ST3.LoopCollection}
    (hC : MeasurableSet C) (k : ℕ) :
    Q {x | unmarked x.2 ∈ C ∧ (hits (A ∪ B) x.2).encard = k ∧ Obeys A B x.2} =
      (1 / 2 : ℝ≥0∞) ^ k * Q {x | unmarked x.2 ∈ C ∧ (hits (A ∪ B) x.2).encard = k} := by
  rw [← all_fairT hF hd hg hl hA hB hAB wA wB hC k]
  refine measure_congr ((stored_up hF hg hl n).mono fun x hx => propext ?_)
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [obeysT_iff]
  exact forall₂_congr fun W hW => and_congr (forall_congr' fun h => hx W hW (wA _ h)) (forall_congr' fun h => not_congr (hx W hW (wB _ h)))

end CriticalFK.P1855.Fair
