import CriticalFK.P1981Anchor
import CriticalFK.P1648Source
import CriticalFK.P1921Index

/-! P1981. The labels of an interface which are seen on the rim of a caller are all slots of the rim of its birth, or none is (`Pure`). This is
used for a disk which is kept whole and has no target: there one slot only comes from the rim of the birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P965 P1645 P872 P865 P1893
open P1647
open P1514 (birthStep birth_data)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

theorem kin {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft ch P m x) (hn : n ∈ callers ch) {c} (hc : mosaicCaller x n = some c) : P1921.Kin c :=
  P1921.kin_of (P1986.st' D) _ rfl hn hc

def Pure (X : ℕ → PalmSample) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∀ c, mosaicCaller (X j) n = some c → (∀ v ∈ Lb (S j), v ∈ c.disk.boundary → v ∈ c.originalRim) ∨
    ∀ v ∈ Lb (S j), v ∈ c.disk.boundary → v ∉ c.originalRim

theorem fresh_rim {k : ℕ} {x : FiniteSample k} (D) (b : Bool) {v : ℕ} (h : v ∈ (freshCaller x D b).disk.boundary) :
    v ∈ (freshCaller x D b).originalRim := List.mem_rotate.2 h

theorem Pure.root (E : Env ch Q M X) (hn : n = [] ∨ n = [0]) (h : n ∈ callers ch) : Pure X S n := .of_forall fun j c hc => by
  rcases P1921.kind (P1986.st' (E.draft j)) h hc with ⟨D, b, rfl⟩ | ⟨_, _, _, _, _, _, -, h1, h2, -⟩
  · exact .inl fun v _ h => fresh_rim D b h
  · exact (hn.elim h1 h2).elim

theorem Pure.none (h : ∀ᶠ j in atTop, ∃ c, mosaicCaller (X j) n = some c ∧ ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : Pure X S n := by
  filter_upwards [h] with j ⟨c, h1, h2⟩ c' h3
  cases h1.symm.trans h3
  refine .inl fun v hv hb => ?_
  obtain ⟨d, hd, rfl⟩ := slot_of hb
  exact (h2 d hd hv).elim

/-- A child has the list of its parent, or is fresh. -/
theorem child_list {x : PalmSample} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) : ∃ (c : _) (e : PeelEvent (ST1.representative x.2.1.1.1)),
    mosaicCaller x n = some c ∧ (mosaicTrace x n)[birthStep x n s]? = some e ∧ d.disk = e.child ∧
    ((∀ v ∈ d.disk.boundary, v ∈ d.originalRim) ∨ d.originalRim = c.originalRim) := by
  obtain ⟨c, e, hc, he, rfl, -⟩ := P1648.birth_call h
  refine ⟨c, e, hc, he, P505.detachedCaller_disk .., ?_⟩
  rcases P1595.detached_cases (x := x.2.1) c e with ⟨b, h⟩ | h
  · rw [h]; exact .inl fun v hv => fresh_rim _ b hv
  · rw [h]; exact .inr rfl

theorem Pure.down (E : Env ch Q M X) {b : S12.Address} (hu : Under b n') (A : RimOK ch Q M X S b) (B : Pure X S b) (hn' : n' ∈ callers ch) : Pure X S n' := by
  induction hu with
  | refl => exact B
  | @tail v a hu hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hv := kid_mem hn'
    filter_upwards [ih hv, (A.down E hu hv).old] with j h1 ⟨c, h2, h3⟩ d hd
    obtain ⟨c', e, h4, h5, h6, h7⟩ := child_list hd
    cases h2.symm.trans h4
    rcases h7 with h7 | h7
    · exact .inl fun v _ h => h7 v h
    · obtain ⟨z, hz, -⟩ := step_data h2 h5
      have up : ∀ w ∈ Lb (S j), w ∈ d.disk.boundary → w ∈ c.disk.boundary := fun w hw hb => by
        obtain ⟨d', h8, h9⟩ := slot_of hb
        rw [h6] at h8
        exact old_mem h3 hw ⟨d', by
          have := (birth_data hd)
          obtain ⟨e', c1, k1, k2, k3, k4, k5, -⟩ := this
          cases h5.symm.trans k2
          exact st_sub h2 (birthStep (X j) v s) (by
            obtain ⟨z', e', q1, -, q2, -⟩ := k5 h8
            exact ⟨z', q1, q2⟩) |> fun q => by rwa [nameDarts_eq h2] at q, h9⟩
      rw [h7]
      exact (h1 c h2).imp (fun h w hw hb => h w hw (up w hw hb)) fun h w hw hb => h w hw (up w hw hb)

/-- Labels which are new after a sweep or a jump of `n`, at a child of `n`. -/
theorem Pure.later (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hm : P1986.Move ch n i t u) (rd : readsTarget ch n)
    (mem : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp ch Q M X n t j) = some z → mosaicState (X j) n (stp ch Q M X n u j) = some w →
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) (s : ℕ) : Pure X S (child n s) := by
  filter_upwards [mem] with j h1 d hd
  obtain ⟨ct, cu⟩ := hm.cuts
  obtain ⟨c, z, hc, h0, hz⟩ := live E rd ct j
  obtain ⟨-, w, -, -, hw⟩ := live E rd cu j
  obtain ⟨c', e, h4, h5, h6, h7⟩ := child_list hd
  cases hc.symm.trans h4
  rcases h7 with h7 | h7
  · exact .inl fun v _ h => h7 v h
  · refine .inr fun v hv _ h => ?_
    rw [h7] at h
    obtain ⟨k1, k2⟩ := h1 z w hz hw v hv
    obtain ⟨d', q1, q2⟩ := slot_of k1
    exact k2 (old_mem (P1648.old_run hc (kin (E.draft j) (reads_mem rd) hc).old hz) h
      ⟨d', (state_anti hc (P1986.move_lt (E.draft j) hm).1.le hz hw).2 q1, q2⟩)

end CriticalFK.P1981
