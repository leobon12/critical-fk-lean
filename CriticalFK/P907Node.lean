import CriticalFK.P907Numbers
import CriticalFK.P493TreeArea
import CriticalFK.P488Level
import CriticalFK.P488Near
import CriticalFK.P658Contracts

/-! P907: deterministic part: one good sample gives the level data of the root and the comparison of the numbers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open S48 P658 P798

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Words near to the path make the level data converge. -/
theorem level_of {t : Ω} {L : LevelData} {k : ℕ → ℕ} {σ : ℕ → ℕ → P488.Word × S07.CornerPath → ℕ} (hk : Tendsto k atTop atTop) (hpos : ∀ n, 0 < k n)
    (hsize : ∀ n, L.size n = k n) (hl : ∀ n, Explores (L.x n) (L.split n) (L.word n) (L.pieces n))
    (hstep : ∀ j n, L.step j n = σ n j ((L.split n, L.word n), T.path t))
    (hG : P488.Good k σ (fun n => (L.split n, L.word n), T.path t)) (hS : StepGeometry (T.step t)) (hr : ∀ j, RegularDisk (T.disk (T.shift j t))) :
    Level T t L ∧ LateSmall T t L := by
  have hsp : ∀ j c, T.piece t j = some c → ∃ a, S07.jumpEnumeration (T.path t) j = some a ∧ c.time = a.1 ∧ c.side = S07.toBool a.2 ∧
      c.perimeter = |S07.sideJump (T.path t) a.2 a.1| := fun j c hc => P488.piece_spec hS hc
  refine ⟨⟨hk.congr fun n => (hsize n).symm, hl, ?_, hS, hr, ?_, ?_⟩, ?_⟩
  · simp only [hsize]; exact hG.marked
  · intro j c hc ε hε
    obtain ⟨a, h1, h2, h3, -⟩ := hsp j c hc
    refine (hG.near j a h1 ε hε).mono fun n hn => ⟨a.2, h3.symm, ?_⟩
    rw [hsize, hstep, h2]; exact hn
  · intro ε hε
    refine (hG.path ε hε).mono fun n hn => ?_
    rw [hsize]; exact hn
  · intro ε hε
    filter_upwards [hG.late ε hε] with n hn i P hP hno
    by_contra hc
    rw [hsize, not_lt, le_div_iff₀ (by exact_mod_cast hpos n)] at hc
    obtain ⟨m, a, h1, h2, h3⟩ := hn i P.filling.1 (P488.piece_child (hl n) hP) (by linarith)
    have h4 : (T.piece t m).isSome := hS.2.2.2.2.2.2.2.2.1 m (by
      change (S07.jumpEnumeration (T.path t) m).isSome; rw [h1]; rfl)
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 h4
    obtain ⟨a', h5, -, -, h6⟩ := hsp m c hc'
    obtain rfl := Option.some.inj (h1.symm.trans h5)
    exact hno m c hc' (h6 ▸ h2) ((hstep m n).trans h3)

variable {k : ℕ} {w : Window}

/-- The place of the entry `j` in the finite disk. -/
def spot (k : ℕ) (w : Window) (v : ℕ → ℝ) (j : ℕ) : ℕ := (slot k (v (j + 1)) + sourceSlot k w (nums v)) % k

theorem fresh_root {z : Z} : Φ.Fresh z [] ↔ Φ.start = none := by
  have h : (Φ.rim z []).birth = [] := by
    change (startRim Φ.start).birth = []
    cases Φ.start <;> rfl
  exact ⟨fun h1 => h1.2 rfl, fun h1 => ⟨h, fun _ => h1⟩⟩

theorem birth_root {z : Z} : (Φ.rim z []).birth = [] := by
  change (startRim Φ.start).birth = []
  cases Φ.start <;> rfl

/-- All clauses for the numbers at the root. -/
theorem numbers_root {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (hk : 0 < D.1) (hw : P657.ValidWindow D.1 w)
    (hs : Φ.start = none ↔ w = none) {z : Z} (hv : row (P657.numbersAt J.interior.key u) = Φ.marks z []) {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ j : ℕ, (j : ℝ) < 1 / ε → |(spot D.1 w (Φ.marks z []) j : ℝ) / D.1 - placeAt Φ z [] j| < ε)
    (hpath : PathNearLate ε D.1 (callerSplit (seeded J u) (startCaller J u w)) (callerSteps (seeded J u) (startCaller J u w)) (Φ.path z [])) :
    Numbers Φ ε D.1 (seeded J u) (startCaller J u w) z [] True := by
  have hS := P953.start_root J u w hk hw
  have hkey : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
  have hdisk : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  have hsize : (startCaller J u w).disk.filling.1 = D.1 := by rw [hdisk]; rfl
  have hsrc : I01.sourceSeed u J.interior.key = Φ.marks z [] 0 := congrFun hv 0
  have htar (j : ℕ) : I01.targetSeed u J.interior.key j = Φ.marks z [] (j + 1) := congrFun hv (j + 1)
  have hnum : P657.numbersAt J.interior.key u = nums (Φ.marks z []) := by rw [← hv]; rfl
  have hkR : (0 : ℝ) < D.1 := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, fun h => absurd rfl h, ?_, fun j _ => ?_, fun j hj hin => ?_, fun _ => by rw [hsize]; exact hpath⟩
  · rw [hsize, div_self hkR.ne']
    change |(1 : ℝ) - 1| < ε
    simpa using hε
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, fresh_root, hs]
    cases w <;> simp [startCaller, I01.freshCaller]
  · change _ = Φ.start.isNone
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, hs]
    cases w <;> simp [startCaller, I01.freshCaller]
  · rw [hdisk, hsrc, sub_self, abs_zero]; exact hε
  · rw [birth_root, hkey, htar, sub_self, abs_zero]; exact hε
  · have hlt : spot D.1 w (Φ.marks z []) j < (startCaller J u w).disk.boundary.length := by rw [hS.length]; exact Nat.mod_lt _ hk
    have h1 := hS.targetAt j
    rw [hkey, hnum] at h1
    change _ = (startCaller J u w).disk.boundary[(slot D.1 (I01.targetSeed u J.interior.key j) + _) % D.1]? at h1
    rw [htar] at h1
    change _ = (startCaller J u w).disk.boundary[spot D.1 w (Φ.marks z []) j]? at h1
    rw [List.getElem?_eq_getElem hlt] at h1
    refine ⟨_, h1, ?_⟩
    have h2 : entryAt Φ z [] j ∈ Ioo (Φ.rim z []).lo (Φ.rim z []).hi := hin birth_root
    rw [ite_eq_left h2]
    refine ⟨List.getElem_mem _, ?_⟩
    rw [hS.nodup.idxOf_getElem, hsize]
    exact hp j hj

/-- The places converge. -/
theorem spot_tendsto {k : ℕ → ℕ} {w : ℕ → Window} (hk : Tendsto k atTop atTop) (hs : ∀ n, Φ.start = none ↔ w n = none) {z : Z}
    (hv : GoodRow Φ (Φ.marks z [])) (j : ℕ) : Tendsto (fun n => (spot (k n) (w n) (Φ.marks z []) j : ℝ) / k n) atTop (𝓝 (placeAt Φ z [] j)) := by
  have hen : entryAt Φ z [] j = Φ.marks z [] (j + 1) := by unfold entryAt; rw [birth_root]
  unfold placeAt
  rw [hen]
  by_cases h : Φ.start = none
  · rw [ite_eq_left (fresh_root.2 h)]
    refine (place_tendsto hk (hv.unit (j + 1)) (hv.unit 0) (hv.wrap j)).congr fun n => ?_
    rw [spot, (hs n).1 h]; rfl
  · rw [ite_eq_right fun h1 => h (fresh_root.1 h1)]
    have e : (Φ.rim z []).own (Φ.marks z [] (j + 1)) = Φ.marks z [] (j + 1) := by
      change (startRim Φ.start).own _ = _
      cases hst : Φ.start with
      | none => exact absurd hst h
      | some p => simp [startRim, Rim.own]
    rw [e]
    refine (slot_tendsto hk (hv.unit (j + 1)).1 (hv.unit (j + 1)).2).congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    have h2 : sourceSlot (k n) (w n) (nums (Φ.marks z [])) = 0 := by
      cases hw : w n with
      | none => exact absurd ((hs n).2 hw) h
      | some p => rfl
    rw [spot, h2, add_zero, Nat.mod_eq_of_lt (show slot (k n) (Φ.marks z [] (j + 1)) < k n from Nat.mod_lt _ hn)]

/-- `CallerExplores` for almost every fan input. -/
theorem explores_ae (hC : CallerExplores) (k : ℕ) : ∀ᵐ x ∂fanLaw k, ∀ J, I01.joinedDisk x.1.2 = some J → J.Exact →
    ∀ w a c, fanFrom J x.2 w a = some c → (c.target (seeded J x.2)).isSome →
      ∃ (τ : Tape) (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart c.disk.filling.2) (l : List (Piece E)),
      IsReroot E c.disk.filling c.sourceIndex r ∧
      Explores (E, τ) (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) l ∧
      ∀ (i : ℕ) ev, (I01.callerTrace (seeded J x.2) c)[i]? = some ev → ∃ P, l[i]? = some P ∧ P.filling = ev.child.filling ∧
        ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2, ∀ b, ev.child.dart (σ b) = c.disk.dart (r (P.dart b)) := by
  have hc : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  have : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩
  have : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have h1 : ∀ᵐ u ∂I01.seedsLaw, ∀ D : S08.Filling, ∀ J, I01.joinedDisk D.2 = some J → J.Exact →
      ∀ w a c, fanFrom J u w a = some c → (c.target (seeded J u)).isSome →
      ∃ (τ : Tape) (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart c.disk.filling.2) (l : List (Piece E)),
      IsReroot E c.disk.filling c.sourceIndex r ∧
      Explores (E, τ) (callerSplit (seeded J u) c) (callerSteps (seeded J u) c) l ∧
      ∀ (i : ℕ) ev, (I01.callerTrace (seeded J u) c)[i]? = some ev → ∃ P, l[i]? = some P ∧ P.filling = ev.child.filling ∧
        ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2, ∀ b, ev.child.dart (σ b) = c.disk.dart (r (P.dart b)) := by
    refine ae_all_iff.2 fun D => ?_
    by_cases h : ∃ J, I01.joinedDisk D.2 = some J ∧ J.Exact
    · obtain ⟨J, hJ, hE⟩ := h
      filter_upwards [hC D J hE] with u hu J' hJ' _
      obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
      exact hu
    · exact .of_forall fun u J hJ hE => absurd ⟨J, hJ, hE⟩ h
  exact (Measure.quasiMeasurePreserving_snd.ae h1).mono fun x hx => hx x.1

end CriticalFK.P907
#print axioms CriticalFK.P907.level_of
#print axioms CriticalFK.P907.numbers_root
#print axioms CriticalFK.P907.spot_tendsto
#print axioms CriticalFK.P907.explores_ae
