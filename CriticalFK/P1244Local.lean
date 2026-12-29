import CriticalFK.P1166Plan
import CriticalFK.P38PlaneExhaustion

/-! P1244: the loops inside the first disk which contains a loop around the disk of
index `n`. Functions of them are local observables, and they exhaust the collection. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

/-- Loops in the disk of index `m` around the disk of index `n`. -/
def aroundSet (n m : ℕ) : Set ST3.Loop :=
  {L | L.trace ⊆ S43.disk ((m : ℝ) + 1) ∧ S43.disk ((n : ℝ) + 1) ⊆ offRegion L pole}

def Around (n m : ℕ) (Γ : ST3.LoopCollection) : Prop :=
  ∃ V : ST3.NonconstantLoop, Γ.multiplicity V ≠ 0 ∧ V.val ∈ aroundSet n m

theorem isOpen_disk (r : ℝ) : IsOpen (S43.disk r) :=
  OnePoint.isOpen_image_coe.2 Metric.isOpen_ball

theorem measurableSet_aroundSet (n m : ℕ) : MeasurableSet (aroundSet n m) := by
  have he : aroundSet n m = {L : ST3.Loop | L.trace ⊆ S43.disk ((m : ℝ) + 1)} ∩
      ({L : ST3.Loop | (L.trace ∩ S43.disk ((n : ℝ) + 1)).Nonempty}ᶜ ∩
        {L : ST3.Loop | pt 0 ∈ offRegion L pole}) := by
    ext L
    have h0 : pt 0 ∈ S43.disk ((n : ℝ) + 1) :=
      mem_image_of_mem _ (Metric.mem_ball_self (by positivity))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨x, hx, hxd⟩ => (h2 hxd).1 hx, h2 h0⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      have hs : S43.disk ((n : ℝ) + 1) ⊆ L.traceᶜ := fun x hx h => h2 ⟨x, h, hx⟩
      intro x hx
      refine ⟨hs hx, fun hp => h3.2 ?_⟩
      have hc := (disk_connected ((n : ℝ) + 1)).subset_connectedComponentIn hx hs
      rw [connectedComponentIn_eq hp]
      exact hc h0
  rw [he]
  exact (measurableSet_trace_subset_open (isOpen_disk _)).inter
    ((P781.isOpen_hit (isOpen_disk _)).measurableSet.compl.inter (measurableSet_offRegion _ _))

theorem around_iff (n m : ℕ) (Γ : ST3.LoopCollection) :
    Around n m Γ ↔ P13.counting Γ (aroundSet n m) ≠ 0 := by
  rw [P13.counting_apply _ (measurableSet_aroundSet n m), P13.loopSum_eq, ne_eq,
    ENNReal.tsum_eq_zero, not_forall]
  refine exists_congr fun V => ?_
  by_cases h : V.val ∈ aroundSet n m <;> simp [h]

theorem measurableSet_around (n m : ℕ) : MeasurableSet {Γ | Around n m Γ} := by
  have he : {Γ | Around n m Γ} = {Γ | P13.counting Γ (aroundSet n m) = 0}ᶜ := by
    ext Γ
    exact around_iff n m Γ
  rw [he]
  exact (((Measure.measurable_coe (measurableSet_aroundSet n m)).comp P13.counting_measurable)
    (measurableSet_singleton 0)).compl

/-- The first disk which contains a loop around the disk of index `n`. -/
def cutIndex (n : ℕ) (Γ : ST3.LoopCollection) : ℕ := sInf {m | n ≤ m ∧ Around n m Γ}

theorem measurable_sInf_nat {X : Type*} [MeasurableSpace X] {A : ℕ → X → Prop}
    (hA : ∀ m, MeasurableSet {x | A m x}) : Measurable fun x => sInf {m | A m x} := by
  refine measurable_to_countable' fun k => ?_
  have he : (fun x => sInf {m | A m x}) ⁻¹' {k} =
      ({x | A k x} ∩ ⋂ j ∈ Finset.range k, {x | A j x}ᶜ) ∪
        (if k = 0 then ⋂ j, {x | A j x}ᶜ else ∅) := by
    ext x
    have hr : x ∈ (⋂ j ∈ Finset.range k, {x | A j x}ᶜ) ↔ ∀ j < k, ¬ A j x := by simp
    rw [mem_union, mem_inter_iff, hr, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      by_cases hne : {m | A m x}.Nonempty
      · have h1 : A (sInf {m | A m x}) x := Nat.sInf_mem hne
        rw [h] at h1
        exact Or.inl ⟨h1, fun j hj hjS => (h ▸ Nat.sInf_le (s := {m | A m x}) hjS).not_gt hj⟩
      · have h0 := not_nonempty_iff_eq_empty.1 hne
        rw [h0, Nat.sInf_empty] at h
        rw [ite_eq_left h.symm]
        exact Or.inr (mem_iInter.2 fun j hj => hne ⟨j, hj⟩)
    · rintro (⟨h1, h2⟩ | h)
      · refine le_antisymm (Nat.sInf_le h1) (not_lt.1 fun hlt => ?_)
        exact h2 _ hlt (Nat.sInf_mem (s := {m | A m x}) ⟨k, h1⟩)
      · split_ifs at h with hk
        · have h0 : {m | A m x} = ∅ := eq_empty_iff_forall_notMem.2 fun j hj => mem_iInter.1 h j hj
          rw [h0, Nat.sInf_empty, hk]
        · exact h.elim
  rw [he]
  refine ((hA k).inter (Finset.measurableSet_biInter _ fun j _ => (hA j).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun j => (hA j).compl
  · exact MeasurableSet.empty

theorem measurable_cutIndex (n : ℕ) : Measurable (cutIndex n) := by
  refine measurable_sInf_nat (A := fun m Γ => n ≤ m ∧ Around n m Γ) fun m => ?_
  have h1 : MeasurableSet {_Γ : ST3.LoopCollection | n ≤ m} := MeasurableSet.const _
  rw [ofPred_and]
  exact h1.inter (measurableSet_around n m)

/-- The loops in the first such disk. -/
def cutLoops (n : ℕ) (Γ : ST3.LoopCollection) : ST3.LoopCollection :=
  localCollection (S43.disk ((cutIndex n Γ : ℝ) + 1)) Γ

theorem measurable_cutLoops (n : ℕ) : Measurable (cutLoops n) := by
  intro B hB
  have he : cutLoops n ⁻¹' B = ⋃ m : ℕ, cutIndex n ⁻¹' {m} ∩
      localCollection (S43.disk ((m : ℝ) + 1)) ⁻¹' B := by
    ext Γ
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, h1, h2⟩ => by unfold cutLoops; rw [h1]; exact h2⟩
  rw [he]
  exact MeasurableSet.iUnion fun m => (measurable_cutIndex n (measurableSet_singleton m)).inter
    (measurable_localCollection (isOpen_disk ((m : ℝ) + 1)) hB)

theorem around_congr {n m r : ℕ} (hr : r ≤ m) {Γ Δ : ST3.LoopCollection}
    (h : ∀ V : ST3.NonconstantLoop, V.val.trace ⊆ S43.disk ((m : ℝ) + 1) →
      Γ.multiplicity V = Δ.multiplicity V) : Around n r Γ ↔ Around n r Δ := by
  refine exists_congr fun V => ⟨fun hV => ⟨?_, hV.2⟩, fun hV => ⟨?_, hV.2⟩⟩
  · rw [← h V (hV.2.1.trans (P1166.disk_mono hr))]
    exact hV.1
  · rw [h V (hV.2.1.trans (P1166.disk_mono hr))]
    exact hV.1

/-- The cut only depends on the loops in any disk with a loop around. -/
theorem cutLoops_congr {n m : ℕ} (hnm : n ≤ m) {Γ Δ : ST3.LoopCollection}
    (h : ∀ V : ST3.NonconstantLoop, V.val.trace ⊆ S43.disk ((m : ℝ) + 1) →
      Γ.multiplicity V = Δ.multiplicity V) (hΓ : Around n m Γ) :
    cutLoops n Γ = cutLoops n Δ := by
  have hΔ : Around n m Δ := (around_congr le_rfl h).1 hΓ
  have h1 : cutIndex n Γ ≤ m := Nat.sInf_le ⟨hnm, hΓ⟩
  have h2 : cutIndex n Δ ≤ m := Nat.sInf_le ⟨hnm, hΔ⟩
  have m1 : n ≤ cutIndex n Γ ∧ Around n (cutIndex n Γ) Γ :=
    Nat.sInf_mem (s := {m | n ≤ m ∧ Around n m Γ}) ⟨m, hnm, hΓ⟩
  have m2 : n ≤ cutIndex n Δ ∧ Around n (cutIndex n Δ) Δ :=
    Nat.sInf_mem (s := {m | n ≤ m ∧ Around n m Δ}) ⟨m, hnm, hΔ⟩
  have he : cutIndex n Γ = cutIndex n Δ :=
    le_antisymm (Nat.sInf_le ⟨m2.1, (around_congr h2 h).2 m2.2⟩)
      (Nat.sInf_le ⟨m1.1, (around_congr h1 h).1 m1.2⟩)
  unfold cutLoops
  rw [← he]
  exact (filterCollection_eq_iff _ _ _).2 fun V hV => h V (hV.trans (P1166.disk_mono h1))

/-- Functions of the cut collection and of the wall are local. -/
theorem localObservable_cut (n : ℕ) (g : ST3.LoopCollection × S10.Wall → ℂ) :
    LocalObservable n fun x => g (cutLoops n x.1, x.2) := by
  intro m Γ Δ hnm _ _ hag ⟨V, h0, h1, h2⟩ W _
  dsimp only
  rw [cutLoops_congr hnm hag ⟨V, h0, h1, h2⟩]

/-- With loops around every disk the cuts exhaust the collection. -/
theorem cutLoops_tendsto {Γ : ST3.LoopCollection} (hp : PlaneSupported Γ)
    (h : ∀ n, ∃ m, n ≤ m ∧ Around n m Γ) : Tendsto (fun n => cutLoops n Γ) atTop (𝓝 Γ) := by
  have h1 (n : ℕ) : n ≤ cutIndex n Γ :=
    (Nat.sInf_mem (s := {m | n ≤ m ∧ Around n m Γ}) (h n)).1
  exact (localCollection_tendsto hp).comp (tendsto_atTop_mono h1 tendsto_id)

/-- A listed wall of a valid system has positive multiplicity. -/
theorem multiplicity_ne_zero {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) (h0 : 0 < W.loop.diameter) :
    (unmarked S).multiplicity ⟨W.loop, h0⟩ ≠ 0 := by
  obtain ⟨n, hn⟩ := hW
  intro hz
  have he := valid_enumerates_unmarked hS ⟨W.loop, h0⟩
  rw [hz, Nat.cast_zero] at he
  exact (encard_ne_zero_of_mem (s := {n | ∃ V, S n = some V ∧ V.loop = W.loop})
    (a := n) ⟨W, hn, rfl⟩) he.symm

theorem planeSupported_unmarked {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace) : PlaneSupported (unmarked S) := by
  intro V hV
  have he := valid_enumerates_unmarked hS V
  have hne : {n | ∃ W, S n = some W ∧ W.loop = V.val}.encard ≠ 0 := by
    rw [← he]
    exact_mod_cast hV
  obtain ⟨n, W, hn, hW⟩ := encard_ne_zero.1 hne
  rw [← hW]
  exact hp W ⟨n, hn⟩

theorem ae_cut_tendsto {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (he : Enclosed Q) :
    ∀ᵐ x ∂Q, Tendsto (fun n => cutLoops n (unmarked x.2)) atTop (𝓝 (unmarked x.2)) := by
  filter_upwards [hg.valid, hg.avoids_pole, he] with x hv hp hx
  refine cutLoops_tendsto (planeSupported_unmarked hv hp) fun n => ?_
  obtain ⟨W, s, hW, hps, hd⟩ := hx n
  have hWv := (hv.1 W hW).1
  have h0 := simple_loop_positive_diameter hWv.1
  obtain ⟨r, hr⟩ := loop_trace_bounded_in_plane (hp W hW)
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hside : pole ∈ W.side s.opp := by
    have h1 : pole ∈ W.side s ∪ W.side s.opp := (P209.sides hWv s).union ▸ hp W hW
    exact h1.resolve_left hps
  refine ⟨max n N, le_max_left _ _, ⟨W.loop, h0⟩, multiplicity_ne_zero hv hW h0, ?_, ?_⟩
  · refine hr.trans (P38.disk_mono (hN.trans ?_))
    have : (N : ℝ) ≤ ((max n N : ℕ) : ℝ) := by exact_mod_cast le_max_right n N
    linarith
  · rw [← (inner_side hWv hside).2]
    exact hd

end CriticalFK.P1244
