import CriticalFK.P1337Env
import CriticalFK.P1337Frame
import CriticalFK.P956Geometry

/-! P1337: the key of the target mark of a caller: it does not change along the sequence, and different callers have different keys. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1337
open I01 S08 P965 P1645 P872 P865 P1514 P1374 P1513
open P873 (IsCentral)

section finite
variable {x : PalmSample} {n : S12.Address}

/-- Different ancestors of the name have different disks. -/
def Apart (x : PalmSample) (n : S12.Address) : Prop :=
  ∀ i ≤ n.length, ∀ j ≤ n.length, ∀ c d, mosaicCaller x (n.take i) = some c → mosaicCaller x (n.take j) = some d →
    c.disk.key = d.disk.key → n.take i = n.take j

theorem apart_of {P : ℝ} {h : ℕ} {m : MosaicMarks} (H : finiteMosaicAdmissible x P h m) {r} (hr : r ∈ mosaicRequests h) : Apart x r.address :=
  fun i hi j hj c d hc hd hk => H.2.2.2.2.2.2.2.2.2 r hr r hr i hi j hj c d hc hd hk

theorem index_of {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) :
    ∃ N, targetPoolIndex x n = some N ∧ c.targetAt x.2.1 N = some u := by
  unfold FanCaller.target at hu
  split_ifs at hu with h
  exact ⟨Nat.find h, by unfold targetPoolIndex; simp only [hc]; rw [dite_eq_left h], hu⟩

/-- The birth of the pool: the same rim and the same pool, and the name itself exactly for a fresh caller. -/
theorem birth_of (hA : Apart x n) {c} (hc : mosaicCaller x n = some c) : ∃ b, mosaicCaller x (poolBirth x n) = some b ∧
    c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim ∧ (c.fresh = true ↔ poolBirth x n = n) := by
  obtain ⟨J, b, h1, h2, -, h4, h5⟩ := P964.last_fresh n hc
  have h6 := P964.poolBirth_eq hc hA h1
  refine ⟨b, by rw [h6]; exact h2, h4, h5, fun hf => ?_, fun hf => ?_⟩
  · rw [h6]
    refine List.take_of_length_le (not_lt.1 fun hl => ?_)
    have := h1.old n.length hl le_rfl
    rw [List.take_length, hc] at this
    simp [hf] at this
  · rw [h6] at hf
    have := h1.fresh
    rw [hf, hc] at this
    simpa using this

theorem targetAt_congr {c b : FanCaller (ST1.representative x.2.1.1.1)} (h1 : c.poolKey = b.poolKey) (h2 : c.originalRim = b.originalRim) (N : ℕ) :
    c.targetAt x.2.1 N = b.targetAt x.2.1 N := by unfold FanCaller.targetAt; rw [h1, h2]

/-- The value of the coordinate. -/
theorem mark_value (hA : Apart x n) {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) {N : ℕ}
    (hN : targetPoolIndex x n = some N) : birthMarkValue x (poolBirth x n, N + 1) = markOf x n := by
  obtain ⟨N', h1, h2⟩ := index_of hc hu
  cases hN.symm.trans h1
  obtain ⟨b, h3, h4, h5, -⟩ := birth_of hA hc
  rw [targetAt_congr h4 h5] at h2
  simp [birthMarkValue, h3, h2, markOf, hc, hu, h5]

/-- The target of a caller is not in a disk which it cuts off. -/
theorem target_out {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e)
    {d} (hd : d ∈ range e.child.dart) : sideNumber d ≠ u := by
  have he' : (callerTrace x.2.1 c)[l]? = some e := by simpa [mosaicTrace, hc] using he
  have K := P964.clear_mosaic n hc
  have hv : P656.CallerValid c := by
    obtain ⟨-, -, h3, -, -, -⟩ := first_frame hc hu
    exact ⟨K.inj, fun t ht => ((K.el t).1 ht).2, .inl (by rw [← P656.boundary_length]; exact h3)⟩
  rintro rfl
  obtain ⟨a, rfl⟩ := hd
  have hr := (P1374.after_keep (Q := P964.Rimmed (x := x.2.1) c.originalRim) (P964.rimmed_event _) K.rim (List.mem_of_getElem? he')).1
  have h1 := P964.slot_boundary (hr a ((K.el _).1 (P656.target_spec hu).1).1)
  exact ((P956.caller_sep c hv).1 l e he' _ h1).2 hu

/-- **Different callers have different keys.** -/
theorem key_inj {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (A : Adm x P q m) (S : Sit x P q m) {n' : S12.Address} (hn : Named q n) (hn' : Named q n')
    (hA : Apart x n) (hA' : Apart x n') {c c' u u'} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u)
    (hc' : mosaicCaller x n' = some c') (hu' : c'.target x.2.1 = some u') (hb : poolBirth x n = poolBirth x n')
    (hN : targetPoolIndex x n = targetPoolIndex x n') : n = n' := by
  obtain ⟨N, h1, h2⟩ := index_of hc hu
  obtain ⟨N', h1', h2'⟩ := index_of hc' hu'
  obtain rfl : N = N' := Option.some.inj (h1.symm.trans (hN.trans h1'))
  obtain ⟨b, h3, h4, h5, -⟩ := birth_of hA hc
  obtain ⟨b', h3', h4', h5', -⟩ := birth_of hA' hc'
  rw [hb] at h3
  cases h3.symm.trans h3'
  rw [targetAt_congr h4 h5] at h2
  rw [targetAt_congr h4' h5'] at h2'
  obtain rfl : u = u' := Option.some.inj (h2.symm.trans h2')
  have dart : ∀ {n : S12.Address} {c}, mosaicCaller x n = some c → c.target x.2.1 = some u → ∃ d ∈ P873.nameDarts x n, sideNumber d = u := by
    intro n c hc hu
    have K := P964.clear_mosaic n hc
    obtain ⟨a, -, ha⟩ := P964.boundary_slot ((K.el _).1 (P656.target_spec hu).1).2
    exact ⟨_, by rw [nameDarts_eq hc]; exact ⟨a, rfl⟩, ha⟩
  have strict : ∀ {n n' : S12.Address} {c c'}, mosaicCaller x n = some c → c.target x.2.1 = some u → mosaicCaller x n' = some c' →
      c'.target x.2.1 = some u → ¬ ∃ s, Under (P873.child n s) n' := by
    rintro n n' c c' hc hu hc' hu' ⟨s, hs⟩
    obtain ⟨d, h6, h7⟩ := dart hc' hu'
    obtain ⟨e, -, -, he, h8, -⟩ := below_birth hs hc'
    exact target_out hc hu he (h8 h6) h7
  rcases nest S (births_of S A.unique) hn hn' with h | h | h | h
  · exact h
  · exact (strict hc hu hc' hu' h).elim
  · exact (strict hc' hu' hc hu h).elim
  · obtain ⟨d, h6, h7⟩ := dart hc hu
    obtain ⟨d', h6', h7'⟩ := dart hc' hu'
    obtain rfl := P656.sideNumber_injective (h7.trans h7'.symm)
    exact (Set.disjoint_left.mp h h6 h6').elim
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- **The key of the target settles.** -/
theorem key_ev (E : Env p ω h m) {j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) :
    ∃ b N, ∀ᶠ j in atTop, poolBirth (p.finite j ω) r0.address = b ∧ targetPoolIndex (p.finite j ω) r0.address = some N := by
  have hA := E.adm.mono fun j hj' => apart_of hj' (List.mem_of_getElem? hj)
  have hl := alive_ev E hj h0
  obtain ⟨q, hq⟩ := P964.keys_stable E.ready.base E.ready.conv E.keyed r0.address
    ((hA.and hl).mono fun j ⟨h1, c, u, hc, _⟩ => ⟨⟨c, hc⟩, h1⟩)
  have key : ∀ᶠ j in atTop, ∃ N, targetPoolIndex (p.finite j ω) r0.address = some N ∧
      q = [(poolBirth (p.finite j ω) r0.address, 0), (poolBirth (p.finite j ω) r0.address, N + 1)] := by
    filter_upwards [hq, hl] with j h1 ⟨c, u, hc, hu⟩
    obtain ⟨N, h2, -⟩ := index_of hc hu
    refine ⟨N, h2, ?_⟩
    rw [← h1]; unfold callerMarkKeys; rw [h2]; rfl
  obtain ⟨j1, N, -, h1⟩ := key.exists
  refine ⟨poolBirth (p.finite j1 ω) r0.address, N, ?_⟩
  filter_upwards [key] with j ⟨N', h2, h3⟩
  have := h3.symm.trans h1
  simp only [List.cons.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff, and_true] at this
  exact ⟨this.1, by rw [h2, this.2.2]⟩

end CriticalFK.P1337
#print axioms CriticalFK.P1337.key_ev
#print axioms CriticalFK.P1337.key_inj
