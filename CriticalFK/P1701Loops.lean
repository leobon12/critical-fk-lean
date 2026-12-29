import CriticalFK.P654Cells
import CriticalFK.P913Area
import CriticalFK.P660Weld
import CriticalFK.P484Jump

/-! P1701: at a good sample of a fan the loops of the root disk are the boundaries of the positive cells, one for each positive
address below the root; the length of the loop is the size of the cell. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1701
open S48 P654

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

theorem geo_of (h : P913.SampleGood Φ z) : Geo Φ z where
  step a := (h.1 a).1.1
  some a i := (h.1 a).1.1.2.2.2.2.2.2.2.2.1 _ (((h.1 a).2.2.2 _).2 ⟨i, rfl⟩)
  inj a := (h.1 a).2.2.1
  field a i := by rw [h.2, given_fst]
  loops a i := by rw [h.2, given_snd]
  kid a i := ((h.1 a).2.1.2 _).1

/-- The loop `i` of the disk at `a` is the boundary of the positive cell at `a ++ b`. -/
def Traces (Φ : FanSpace T Z) (z : Z) (a b : List ℕ) (i : ST3.Occurrence (T.disk (Φ.node z a)).2) : Prop :=
  b ≠ [] ∧ Φ.positive z (a ++ b) = true ∧
    (ST3.occurrenceLoop i).trace = OnePoint.some '' (Φ.viewFrom z a b '' sphere 0 1) ∧
    cutLength (T.disk (Φ.node z a)).1.1 (ST3.occurrenceLoop i) = Φ.sizeFrom z a b

theorem piece_rim {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c)
    (hr : RegularDisk (T.disk (T.shift n ω))) : c.image '' Icc 0 c.perimeter = T.map ω n '' sphere 0 1 := by
  obtain ⟨hc0, -, -, hl, -⟩ := P485.piece_geometry h hc
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have h1 := hl (s / c.perimeter) ⟨div_nonneg hs.1 hc0.le, (div_le_one hc0).2 hs.2⟩
    rw [div_mul_cancel₀ _ hc0.ne'] at h1
    rw [← h1]
    exact ⟨_, mem_sphere_zero_iff_norm.2 (P660.label_norm hr _), rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht, rfl⟩ := P485.label_surj' one_pos hr.2.1 (mem_sphere_zero_iff_norm.1 hr.1) (forward c) w hw
    exact ⟨t * c.perimeter, ⟨mul_nonneg ht.1 hc0.le, mul_le_of_le_one_left hc0.le ht.2⟩, (hl t ht).symm⟩

theorem perimeter_eq {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) :
    c.perimeter = S07.jumpSize (T.path ω) n := by
  obtain ⟨_, _, _, _, h4⟩ := P484.piece_data h hc
  exact h4

theorem traces_one (h : Geo Φ z) (a : List ℕ) (n : ℕ) (hn : P485.PosAt T (Φ.node z a) (num Φ z a n)) :
    Traces Φ z a [n] (P485.sp (P485.step_loops (h.step a)) (.inl ⟨num Φ z a n, hn⟩)) := by
  have hs := (P485.step_loops (h.step a)).choose_spec
  obtain ⟨c, hc, -⟩ := id hn
  obtain ⟨e1, e2⟩ := hs.1 ⟨num Φ z a n, hn⟩ c hc
  refine ⟨by simp, (positive_snoc h a n).2 hn, ?_, ?_⟩
  · refine Eq.trans e1 ?_
    rw [piece_rim (h.step a) hc (h.kid a n)]; rfl
  · refine Eq.trans e2 ?_
    rw [perimeter_eq (h.step a) hc]
    exact (mul_one _).symm

theorem traces_cons (h : Geo Φ z) {a b : List ℕ} {n : ℕ} {j : ST3.Occurrence (T.disk (Φ.node z (a ++ [n]))).2}
    {k : ST3.Occurrence (T.disk (T.shift (num Φ z a n) (Φ.node z a))).2} (hjk : j.val = k.val) (hj : Traces Φ z (a ++ [n]) b j) :
    Traces Φ z a (n :: b) (P485.sp (P485.step_loops (h.step a)) (.inr ⟨⟨num Φ z a n, h.some a n⟩, k⟩)) := by
  have hs := (P485.step_loops (h.step a)).choose_spec
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.some a n)
  have e0 := hs.2 ⟨num Φ z a n, h.some a n⟩ k c hc
  have e1 : (ST3.occurrenceLoop (P485.sp (P485.step_loops (h.step a)) (.inr ⟨⟨num Φ z a n, h.some a n⟩, k⟩))).trace =
      (fun w => OnePoint.some (T.map (Φ.node z a) (num Φ z a n) w)) '' {w : ℂ | OnePoint.some w ∈ (ST3.occurrenceLoop k).trace} := e0.1
  have e2 : cutLength (T.disk (Φ.node z a)).1.1 (ST3.occurrenceLoop (P485.sp (P485.step_loops (h.step a))
      (.inr ⟨⟨num Φ z a n, h.some a n⟩, k⟩))) =
      c.perimeter * cutLength (T.disk (T.shift (num Φ z a n) (Φ.node z a))).1.1 (ST3.occurrenceLoop k) := e0.2
  have e : ST3.occurrenceLoop k = ST3.occurrenceLoop j := by unfold ST3.occurrenceLoop; rw [hjk]
  obtain ⟨-, h2, h3, h4⟩ := hj
  refine ⟨by simp, by simpa using h2, ?_, ?_⟩
  · refine Eq.trans e1 ?_
    rw [e, h3]
    have : {w : ℂ | (OnePoint.some w : ST3.Sphere) ∈ OnePoint.some '' (Φ.viewFrom z (a ++ [n]) b '' sphere 0 1)} =
        Φ.viewFrom z (a ++ [n]) b '' sphere 0 1 := OnePoint.coe_injective.preimage_image _
    rw [this]
    ext x; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · refine Eq.trans e2 ?_
    rw [perimeter_eq (h.step a) hc, e, ← h.field a n, h4]; rfl

/-- Every positive address below `a` carries a loop. -/
theorem loop_exists (h : Geo Φ z) : ∀ (b a : List ℕ), b ≠ [] → Φ.positive z (a ++ b) = true → ∃ i, Traces Φ z a b i
  | [], _, h0, _ => absurd rfl h0
  | [n], a, _, hp => ⟨_, traces_one h a n ((positive_snoc h a n).1 hp)⟩
  | n :: m :: b, a, _, hp => by
    obtain ⟨j, hj⟩ := loop_exists h (m :: b) (a ++ [n]) (by simp) (by simpa using hp)
    exact ⟨_, traces_cons h (k := ⟨j.val, h.loops a n ▸ j.2⟩) rfl hj⟩

/-- A loop is found, or it lies in a cell of generation `d`. -/
theorem found_or_deep (h : Geo Φ z) (hn : ∀ a n, (T.piece (Φ.node z a) n).isSome → ∃ i, num Φ z a i = n) :
    ∀ (d : ℕ) (a : List ℕ) (i : ST3.Occurrence (T.disk (Φ.node z a)).2), (∃ b, Traces Φ z a b i) ∨
      ∃ b : List ℕ, b.length = d ∧ (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' (Φ.viewFrom z a b '' closedBall 0 1)
  | 0, a, i => by
    refine Or.inr ⟨[], rfl, ?_⟩
    refine ((h.step a).1.2.2.2.2.2 i).trans (image_mono ?_)
    change _ ⊆ id '' _
    rw [image_id]; exact ball_subset_closedBall
  | d + 1, a, i => by
    have hs := (P485.step_loops (h.step a)).choose_spec
    obtain ⟨u, rfl⟩ := (P485.sp (P485.step_loops (h.step a))).surjective i
    rcases u with ⟨n, hp⟩ | ⟨⟨n, hp⟩, k⟩
    · obtain ⟨m, rfl⟩ := hn a n (by obtain ⟨c, hc, -⟩ := hp; rw [hc]; rfl)
      exact Or.inl ⟨_, traces_one h a m hp⟩
    · obtain ⟨m, rfl⟩ := hn a n hp
      let j : ST3.Occurrence (T.disk (Φ.node z (a ++ [m]))).2 := ⟨k.val, (h.loops a m).symm ▸ k.2⟩
      rcases found_or_deep h hn d (a ++ [m]) j with ⟨b, hb⟩ | ⟨b, hb, hb'⟩
      · exact Or.inl ⟨_, traces_cons h (j := j) rfl hb⟩
      · refine Or.inr ⟨m :: b, by simp [hb], ?_⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hp
        refine (hs.2 ⟨num Φ z a m, hp⟩ k c hc).1.subset.trans ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := hb' hw
        obtain rfl := OnePoint.coe_injective h2
        exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

/-- **Every loop of the root disk is the boundary of a positive cell.** -/
theorem address_exists (h : P913.SampleGood Φ z) (hm : ∀ ε > 0, {a | ε ≤ diam (Φ.view z a '' closedBall 0 1)}.Finite)
    (i : ST3.Occurrence (T.disk (Φ.node z [])).2) : ∃ b, Traces Φ z [] b i := by
  have hG := geo_of h
  have h0 : 0 < (ST3.occurrenceLoop i).diameter := i.val.1.property
  obtain ⟨D, -, hD⟩ := P913.fine_of_mesh h hm 0 (half_pos h0)
  rcases found_or_deep hG (fun a n hn => ((h.1 a).2.2.2 n).1 ((P484.piece_iff (hG.step a) n).1 hn)) D [] i with h1 | ⟨b, hb, hb'⟩
  · exact h1
  · exfalso
    have : (ST3.occurrenceLoop i).diameter ≤ (ST3.occurrenceLoop i).diameter / 2 := by
      refine diam_le_of_forall_dist_le (half_pos h0).le fun x hx y hy => ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hb' hx
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hb' hy
      exact hD b hb u hu v hv
    linarith

end CriticalFK.P1701
#print axioms CriticalFK.P1701.loop_exists
#print axioms CriticalFK.P1701.address_exists
