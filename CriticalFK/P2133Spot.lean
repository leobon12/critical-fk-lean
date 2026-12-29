import CriticalFK.P2133Tree
import CriticalFK.P1664Decode
import CriticalFK.P1664Seeds
import CriticalFK.P1713
import CriticalFK.P1714
import CriticalFK.P1715
import CriticalFK.P1361
import CriticalFK.P1291Resume
import CriticalFK.P659Directions

/-! P2133: in the actual map no disk of an exploration has a long tree run on its rim. The disk after a fixed number of steps of a named caller, and the disk which a fixed step cuts
off, are dominated by critical disks (`P1664.PairSpots`, proved in P1713 to P1715). There are only polynomially many steps, and one critical disk has a run of length m with
probability at most p (31/32)^m (`crit_treeRun`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P2133
open S03 I01 S08 S48 P487 P490 P1664

theorem pairSpots : PairSpots := P1715.Gap3_of (P1714.Gap2_of P1713.Gap1_of)

theorem crit_same (p : ℕ) : P480.crit p = P487.crit p := rfl

/-- One spot. -/
theorem spot_tree {P : ℝ} (hP : 0 < P) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (hs : ∀ p, (s p).Legal) (N m : ℕ) :
    pairLaw P {x | ∃ D, palmFound x red fs s = some D ∧ D.filling.1 ≤ N ∧ D.filling ∈ TreeRun m} ≤ N * rate ^ m := by
  obtain ⟨q, hq, h⟩ := pairSpots P hP red fs s hs
  let B : Set Filling := {F | F.1 ≤ N ∧ F ∈ TreeRun m}
  calc _ ≤ pairLaw P (⋃ C : B, {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C}) := measure_mono (by
        rintro x ⟨D, h1, h2, h3⟩
        exact mem_iUnion.2 ⟨⟨D.filling, h2, h3⟩, D, h1, rfl⟩)
    _ ≤ ∑' C : B, pairLaw P {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C} := measure_iUnion_le _
    _ ≤ ∑' C : B, ∑' n, q n * (if n ≤ N then P487.crit n {C.1} else 0) := ENNReal.tsum_le_tsum fun C => by
        have hC : 0 < C.1.1 := by obtain ⟨-, -, i, hi, -⟩ := C.2; omega
        refine (h C.1 hC).trans ?_
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum C.1.1)
        rw [ite_eq_left C.2.1, crit_same]
    _ = ∑' n, q n * ∑' C : B, (if n ≤ N then P487.crit n {C.1} else 0) := by
        rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' n, q n * (N * rate ^ m) := by
        refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _
        by_cases hn : n ≤ N
        · simp only [ite_eq_left hn]
          have h1 : ∑' C : B, P487.crit n {C.1} = P487.crit n B :=
            (measure_biUnion (μ := P487.crit n) (f := fun F : Filling => {F}) B.to_countable (fun a _ b _ hab => by simpa [Function.onFun] using hab)
              fun _ _ => measurableSet_singleton _).symm.trans (by rw [biUnion_of_singleton])
          rw [h1]
          refine ((measure_mono fun F hF => hF.2).trans (crit_treeRun n m)).trans ?_
          gcongr
        · simp [hn]
    _ ≤ N * rate ^ m := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left zero_le hq

/-! Deterministic: names, sizes. -/

theorem treeRun_rer {i m : ℕ} {E F : Filling} (h : P480.Rer i E F) (hF : F ∈ TreeRun m) : E ∈ TreeRun m := by
  have h1 : E.1 = F.1 := by obtain ⟨q, h1, -⟩ := h; exact h1
  obtain ⟨hm, i₀, hi, H⟩ := hF
  have h0 : 0 < F.1 := by omega
  refine ⟨h1 ▸ hm, (i₀ + (F.1 - i % F.1)) % F.1, by rw [h1]; exact Nat.mod_lt _ h0, fun r hr => ?_⟩
  refine paired_rer h (Nat.mod_lt _ (by omega)) ?_
  have h2 : ((r + (i₀ + (F.1 - i % F.1)) % F.1) % E.1 + i) % F.1 = (r + i₀) % F.1 := by
    have h3 := Nat.mod_lt i h0
    have h4 := Nat.div_add_mod i F.1
    rw [h1, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_mod_mod,
      show r + i + (i₀ + (F.1 - i % F.1)) = r + i₀ + F.1 * (i / F.1 + 1) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left]
  rw [h2]; exact H r hr

theorem perimeter_le {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Function.Injective D.dart) : D.filling.1 ≤ 8 * n := by
  have h1 := Nat.card_le_card_of_injective D.dart h
  have h2 : Nat.card (TutteTriangle M) ≤ Nat.card (ST1.Flag n) := Nat.card_le_card_of_surjective (triangleOf M) Quot.mk_surjective
  rw [card_dart, Nat.card_sum] at h1
  rw [Nat.card_eq_fintype_card (α := ST1.Flag n), P84.flag_card] at h1 h2
  omega

theorem trace_len {k : ℕ} (x : FiniteSample k) (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) : (peelTrace x fuel z).length ≤ fuel := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ f ih =>
    unfold peelTrace
    split
    · simp
    · simpa using ih _

theorem mosaic_len (x : PalmSample) (a : S12.Address) : (mosaicTrace x a).length ≤ 6 * (x.1 + 1) + 1 := by
  unfold mosaicTrace callerTrace
  cases mosaicCaller x a with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.getD_some]
    split
    · simp
    · exact trace_len _ _ _

/-- The disks of the exploration at an address: the states and the parts cut off. -/
def Arises (x : PalmSample) (a : S12.Address) (F : Filling) : Prop :=
  (∃ l z, mosaicState x a l = some z ∧ z.disk.filling = F) ∨ ∃ e ∈ mosaicTrace x a, e.child.filling = F

/-- The spots at an address: the whole disk, the state after l steps, the disk cut off by step l. -/
def spotNo : ℕ ⊕ ℕ → Spot
  | .inl 0 => .whole
  | .inl (l+1) => .front (clock (l+1))
  | .inr l => .kid (clock l)

theorem spotNo_legal (o : ℕ ⊕ ℕ) : (spotNo o).Legal := by
  rcases o with (_ | l) | l
  exacts [trivial, clock_stops _, trivial]

theorem arises_found {x : PalmSample} {a : S12.Address} {F : Filling} {m : ℕ} (h : Arises x a F) (hF : F ∈ TreeRun m) :
    ∃ o : ℕ ⊕ ℕ, (∀ l, o = .inl l ∨ o = .inr l → l ≤ 6 * (x.1 + 1) + 1) ∧
      ∃ D, palmFound x (sideOf a) (rulesOf a) (fun _ => spotNo o) = some D ∧ D.filling.1 ≤ 8 * (x.1 + 1) ∧ D.filling ∈ TreeRun m := by
  have hlen := mosaic_len x a
  rcases h with ⟨l, z, hz, rfl⟩ | ⟨e, he, rfl⟩
  · obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 hz
    have hl := state_length hc hz
    rw [show (word x a).length = (mosaicTrace x a).length from List.length_map _] at hl
    refine ⟨.inl l, by rintro _ (h | h) <;> cases h; omega, ?_⟩
    simp only [palmFound_eq hc]
    rw [state_eq hc] at hz
    rcases l with _ | l
    · unfold P660.stateOf at hz
      simp only [ite_true, Option.some.injEq] at hz
      subst hz
      exact ⟨c.disk, rfl, perimeter_le (P1647.mosaic_valid hc).1, hF⟩
    · have hv : z.Valid := by
        unfold P660.stateOf at hz
        rw [ite_eq_right (Nat.succ_ne_zero l)] at hz
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz
        have he := List.mem_of_getElem? he
        unfold callerTrace at he
        split at he
        · simp at he
        · obtain ⟨y, hy⟩ := P656.trace_event _ _ he
          exact hy.2.1
      obtain ⟨E, r, h1, ⟨i, hi⟩, -⟩ := P1291.pointed_root hv
      have h2 : z.pointedDisk.filling = E := by rw [h1]; rfl
      refine ⟨z.pointedDisk, ?_, ?_, ?_⟩
      · change (clock (l+1) (callerSteps x.2.1 c)).bind _ = _
        rw [← word_eq hc, clock_eq (by rw [show (word x a).length = (mosaicTrace x a).length from List.length_map _]; exact hl), Option.bind_some,
          ite_eq_right (by simp), hz]
        rfl
      · rw [h2, hi.1]; exact perimeter_le hv.1
      · rw [h2]; exact treeRun_rer ⟨r, hi⟩ hF
  · obtain ⟨l, hl, he⟩ := List.getElem_of_mem he
    obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x a = some c := by
      cases hc : mosaicCaller x a with
      | none => simp [mosaicTrace, hc] at hl
      | some c => exact ⟨c, rfl⟩
    refine ⟨.inr l, by rintro _ (h | h) <;> cases h; omega, ?_⟩
    simp only [palmFound_eq hc]
    have ht : mosaicTrace x a = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
    refine ⟨e.child, ?_, ?_, hF⟩
    · change (clock l (callerSteps x.2.1 c)).bind _ = _
      rw [← word_eq hc, clock_eq (by rw [show (word x a).length = (mosaicTrace x a).length from List.length_map _]; exact hl.le), Option.bind_some,
        ← ht, List.getElem?_eq_getElem hl, he]
      rfl
    · have he' : e ∈ callerTrace x.2.1 c := by rw [← ht, ← he]; exact List.getElem_mem _
      unfold callerTrace at he'
      split at he'
      · simp at he'
      · obtain ⟨y, hy⟩ := P656.trace_event _ _ he'
        obtain ⟨⟨f, hf, h1⟩, -⟩ := P659.event_sub hy
        exact perimeter_le (D := e.child) fun a b hab => hf.inj (hy.1.1 (by rw [← h1, ← h1]; exact hab))

end CriticalFK.P2133
