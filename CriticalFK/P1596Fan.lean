import CriticalFK.P1596Address
import CriticalFK.P1596Side
import CriticalFK.P1596Tape

/-! P1596: a chart with a given code gives in each of the two capped disks the event of `P1302.FanMass`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1596
open I01 P1404 P873 P872 P865 S48
open P1302 (callers entered stopStep readsTarget stepCaller codeOf CallerCode callerMass chartCode FanMass)

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The code of one caller of a chart. -/
def codeAt (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : Option CallerCode :=
  (mosaicCaller x a).map fun d => codeOf x.2.1 d (stopStep c x P m a) (entered c x a)
      (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))

def noCode : CallerCode := ⟨0, none, none, [], ⟨0, S03.pointDisk⟩, []⟩

def theCode (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : CallerCode :=
  (codeAt c x P m a).getD noCode

theorem codes_eq (h : chartCode c x P m = chartCode c y P m) : ∀ a ∈ callers c, codeAt c x P m a = codeAt c y P m a :=
  List.map_inj_left.1 (congrArg Prod.snd h)

theorem code_some {a : S12.Address} {d} (h : mosaicCaller x a = some d) : theCode c x P m a =
    codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) := by
  rw [theCode, codeAt, h]; rfl

theorem code_length {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (L : ℕ) (E : List ℕ) (s t : Bool) :
    (codeOf x d L E s t).steps.length = min L (callerTrace x d).length := by simp [codeOf]

theorem code_cut {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (L : ℕ) (E : List ℕ) (s t : Bool) :
    codeOf x d (codeOf x d L E s t).steps.length E s t = codeOf x d L E s t := by
  rw [code_length, codeOf_eq, codeOf_eq]
  congr 1
  rw [← List.length_map (f := readEvent (x := x)) (as := callerTrace x d)]
  exact (List.take_eq_take_min).symm

/-- The callers of one side. -/
def sideCallers (c : FiniteChartCode) (s : Bool) : Finset S12.Address := (callers c).toFinset.filter fun a => sideOf a = s

theorem mem_side {s : Bool} {a : S12.Address} : a ∈ sideCallers c s ↔ a ∈ callers c ∧ sideOf a = s := by
  simp [sideCallers]

/-- The event which the chart x gives in the disk of the side s. -/
def fanEvent (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (s : Bool) : Set FanInput :=
  {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ sideCallers c s, ∃ d,
    stepCaller (seeded J v.2) (startCaller J v.2 none) (stepAddr x a) = some d ∧
      codeOf (seeded J v.2) d (theCode c x P m a).steps.length (entered c x a)
        (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) = theCode c x P m a}

theorem root_mem {a : S12.Address} (ha : a ∈ callers c) : ∃ b ∈ callers c, sideOf b = sideOf a ∧ stepAddr x b = [] := by
  induction hL : a.length using Nat.strong_induction_on generalizing a with
  | _ L ih =>
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · exact ⟨_, ha, rfl, rfl⟩
  · exact ⟨_, ha, rfl, stepAddr_zero⟩
  · obtain ⟨b, h1, h2, h3⟩ := ih n.length (by rw [← hL, child_length]; omega) (child_mem ha) rfl
    exact ⟨b, h1, h2.trans (side_child n s).symm, h3⟩

/-- The mass of the event of one side. -/
theorem fan_bound (hF : FanMass) (hr : S03.U3_ring) (hb : x.2.2.2 = false) (hG : Good c P x m) (s : Bool) {n : ℕ} (hn : 0 < n) :
    fanLaw n (fanEvent c x P m s) ≤ ∏ a ∈ sideCallers c s, callerMass (theCode c x P m a) := by
  have A := alive_of hG
  obtain ⟨D, hD, -⟩ := tapes_match hr x hb
  rcases Finset.eq_empty_or_nonempty (sideCallers c s) with h0 | ⟨a₀, ha₀⟩
  · rw [h0, Finset.prod_empty]
    have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
    refine (measure_mono (subset_univ _)).trans ?_
    rw [fanLaw, Measure.prod_apply .univ]
    simp only [preimage_univ, measure_univ, lintegral_const, one_mul]
    exact le_rfl
  have hinj : Set.InjOn (stepAddr x) (sideCallers c s : Set S12.Address) := by
    intro a ha b hb h
    obtain ⟨h1, h2⟩ := mem_side.1 (Finset.mem_coe.1 ha)
    obtain ⟨h3, h4⟩ := mem_side.1 (Finset.mem_coe.1 hb)
    exact steps_injective hD hG.1.1 A h1 h3 (h2.trans h4.symm) h
  let inv : List ℕ → S12.Address := Function.invFunOn (stepAddr x) (sideCallers c s : Set S12.Address)
  have hinv : ∀ a ∈ sideCallers c s, inv (stepAddr x a) = a := fun a ha =>
    hinj.leftInvOn_invFunOn (Finset.mem_coe.2 ha)
  have hlt : ∀ a ∈ callers c, ∀ i ∈ entered c x a, i < (theCode c x P m a).steps.length := by
    intro a ha i hi
    obtain ⟨d, hd⟩ := caller_some A ha
    rw [code_some hd, code_length]
    refine lt_min (entered_lt hi) ?_
    obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := mem_entered.1 hi
    obtain ⟨l, _, _, h4, hN⟩ := entered_need A hb h1 h2
    obtain rfl := Option.some.inj (h3.symm.trans h4)
    have := hN.some A
    rwa [mosaicTrace, hd] at this
  have key := hF n hn ((sideCallers c s).image (stepAddr x)) (fun t => entered c x (inv t))
    (fun t => (theCode c x P m (inv t)).steps.length) (fun t => decide ((inv t,0) ∈ c.key.marks))
    (fun t => decide (readsTarget c (inv t))) (fun t => theCode c x P m (inv t)) ?_ ?_ ?_
  · rw [Finset.prod_image hinj] at key
    refine (measure_mono ?_).trans (key.trans_eq (Finset.prod_congr rfl fun a ha => by rw [hinv a ha]))
    rintro v ⟨J, hJ, h⟩
    refine ⟨J, hJ, fun t ht => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    simp only [hinv a ha]
    exact h a ha
  · obtain ⟨h1, h2⟩ := mem_side.1 ha₀
    obtain ⟨b, h3, h4, h5⟩ := root_mem (x := x) h1
    exact Finset.mem_image.2 ⟨b, mem_side.2 ⟨h3, h4.trans h2⟩, h5⟩
  · intro t i
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := mem_side.1 hb
      rcases P1311.address_cases b with rfl | rfl | ⟨n, k, rfl⟩
      · simp [stepAddr_nil] at he
      · simp [stepAddr_zero] at he
      · obtain ⟨l, _, _, h3, -⟩ := entered_need A h1 (child_ne n k).1 (child_ne n k).2
        rw [stepAddr_child, h3, Option.toList_some] at he
        obtain ⟨h4, h5⟩ := List.append_inj' he rfl
        have hn : n ∈ sideCallers c s := mem_side.2 ⟨child_mem h1, (side_child n k).symm.trans h2⟩
        refine ⟨Finset.mem_image.2 ⟨n, hn, h4⟩, ?_⟩
        rw [← h4, hinv n hn]
        refine mem_entered.2 ⟨_, h1, ⟨(child_ne n k).1, (child_ne n k).2, child_drop n k⟩, ?_⟩
        rw [h3, List.cons.inj h5 |>.1]
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h1
      rw [hinv n hn] at h2
      obtain ⟨b, hb, ⟨h3, h4, h5⟩, h6⟩ := mem_entered.1 h2
      obtain ⟨k, hk⟩ := child_of h3 h4
      rw [h5] at hk
      subst hk
      refine Finset.mem_image.2 ⟨_, mem_side.2 ⟨hb, (side_child n k).trans (mem_side.1 hn).2⟩, ?_⟩
      rw [stepAddr_child, h6]; rfl
  · intro t ht i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [hinv a ha] at hi ⊢
    exact hlt a (mem_side.1 ha).1 i hi

/-- Another chart with the same code lies in the same events. -/
theorem fan_mem (hr : S03.U3_ring) (hx : Good c P x m) (hy : Good c P y m) (h : chartCode c y P m = chartCode c x P m)
    (s : Bool) (hs : 0 < (codeDisk (P659.readCode y) s).1) :
    (codeDisk (P659.readCode y) s, tapes hr y s) ∈ fanEvent c x P m s := by
  have A := alive_of hx
  have B := alive_of hy
  obtain ⟨D, hD, hM⟩ := tapes_match hr y hy.2.2
  obtain ⟨J, hJ, hM⟩ := hM s hs
  have hcode : ∀ a ∈ callers c, theCode c y P m a = theCode c x P m a := fun a ha => by
    rw [theCode, theCode, codes_eq h a ha]
  have hent : ∀ a ∈ callers c, entered c y a = entered c x a := by
    intro a ha
    obtain ⟨d, hd⟩ := caller_some A ha
    obtain ⟨e, he⟩ := caller_some B ha
    have h1 := congrArg CallerCode.entered (hcode a ha)
    rwa [code_some hd, code_some he] at h1
  refine ⟨J, hJ, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  obtain ⟨e, he⟩ := caller_some B h1
  have h3 := caller_step hD a he
  rw [h2] at h3
  obtain ⟨e', h4, h5⟩ := hM _ _ h3
  rw [steps_unique B A hent a h1] at h4
  refine ⟨e', h4, ?_⟩
  rw [h5, ← hcode a h1, ← hent a h1, code_some he, code_cut]

/-- The product of a chart code splits over the two sides. -/
theorem mass_split : ((chartCode c x P m).2.map fun q => (q.map callerMass).getD 1).prod =
    ∏ s : Bool, ∏ a ∈ sideCallers c s, ((codeAt c x P m a).map callerMass).getD 1 := by
  have h1 : (chartCode c x P m).2 = (callers c).map (codeAt c x P m) := rfl
  have hn : (callers c).Nodup := List.nodup_dedup _
  rw [h1, List.map_map, ← List.prod_toFinset _ hn,
    ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := sideOf) fun _ _ => Finset.mem_univ _]
  rfl

end CriticalFK.P1596
