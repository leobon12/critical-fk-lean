import CriticalFK.P587RawPath

/-! The charges of one run as `PathRequests`: one target for each side and each distinct depth,
with the width of the finest probe, and one origin request for each level. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P587
open S21

variable {d : ℕ}

def dep (p : ChargePlacement) (a : Fin 2) : ℝ := if a = 0 then p.leftDepth else p.rightDepth

/-- The part of an auxiliary test which reads the path of the run. -/
def rawTest (s : Scales) (C c : ℝ) (p : ChargePlacement) (y : AuxiliaryCharge d) {n : ℕ}
    (z : Fin n → Fin 2 × ℤ) : Prop :=
  match y.tag.kind with
  | .obstruction => F10.recordIn (fun k => if (z k).1 = y.tag.side then (z k).2 else 0)
      (dep p y.tag.side) (C * s.P y.probe)
  | .origin => 2 * s.r y.level ≤ n ∧ if y.tag.originSingular then
      Singularity (wordPath z) 0 (s.r (y.level+1)) (c * s.P y.level) true
      else y.tag.originBit.forward = true ∧ PositiveBit (wordPath z) 0 y.tag.originBit
        (s.r (y.level+1)) (2*s.r y.level) (C * s.P (y.level+1))

/-- What is known about the charges of one run at its start. -/
structure Charged (s : Scales) (C c L M A : ℝ) (Y : Finset (AuxiliaryCharge d))
    (pl : AuxiliaryCharge d → ChargePlacement) : Prop where
  level : ∀ y ∈ Y, y.level ≤ s.J ∧ y.probe ≤ s.J
  long : ∀ y ∈ Y, y.tag.kind = .obstruction →
    LongPlacement (pl y) (c * Real.exp (2*L) * s.P y.probe)
  seed : ∀ y ∈ Y, ∀ y' ∈ Y, y.tag.seed = y'.tag.seed → dep (pl y) = dep (pl y')
  apart : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y.level = y'.level → y.tag.kind = .obstruction →
    y'.tag.kind = .obstruction → ∀ a, A * s.P y.level < |dep (pl y) a - dep (pl y') a|
  origin : ∀ y ∈ Y, ∀ y' ∈ Y, y.level = y'.level → y.tag.kind = .origin →
    y'.tag.kind = .origin → y = y'
  near : ∀ y ∈ Y, A * s.P y.level ≤ c * Real.exp (2*L) * s.P y.probe
  thin : ∀ y ∈ Y, C * s.P y.probe ≤ s.P (y.level+1)
  wide : ∀ i ≤ s.J, M * (C * s.P i) ≤ c * Real.exp (2*L) * s.P i
  anti : ∀ i i', i ≤ i' → i' ≤ s.J → s.P i' ≤ s.P i
  radius : ∀ j ≤ s.J, s.r (j+1) ≤ 2 * s.r j
  pos : ∀ j ≤ s.J, 0 ≤ s.P (j+1)

theorem requests_bound {s : Scales} {C c L M A b κ : ℝ} (hC : 0 < C)
    (hpos : ∀ j ≤ s.J, 0 < A * s.P j)
    {Y : Finset (AuxiliaryCharge d)} {pl : AuxiliaryCharge d → ChargePlacement}
    (h : Charged s C c L M A Y pl) (n : ℕ)
    (hb : ∀ (q : PathRequests) (Ko Ki : ℕ), q.Placed s d 0 Ko Ki C c L M A → Inside q s n →
      rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - κ * (Ko+Ki : ℕ)))) :
    rawIntegral n (fun z => if ∀ y ∈ Y, rawTest s C c (pl y) y z then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (b - κ * Y.card)) := by
  by_cases hz : ∃ z : Fin n → Fin 2 × ℤ, ∀ y ∈ Y, rawTest s C c (pl y) y z
  swap
  · have : ∀ z : Fin n → Fin 2 × ℤ, ¬ ∀ y ∈ Y, rawTest s C c (pl y) y z := fun z hc => hz ⟨z,hc⟩
    simp [rawIntegral, this]
  obtain ⟨z₀,hz₀⟩ := hz
  set Ob := Y.filter fun y => y.tag.kind = .obstruction with hOb
  set Or := Y.filter fun y => y.tag.kind = .origin with hOr
  let Dv : Fin 2 → Finset ℝ := fun a =>
    (Ob.filter fun y => y.tag.side = a).image fun y => dep (pl y) a
  let dd : (a : Fin 2) → Fin (Dv a).card → ℝ := fun a i => ((Dv a).equivFin.symm i).1
  have hbest : ∀ (a : Fin 2) (i : Fin (Dv a).card), ∃ y ∈ Ob, y.tag.side = a ∧
      dep (pl y) a = dd a i ∧ ∀ y' ∈ Ob, y'.tag.side = a → dep (pl y') a = dd a i →
        y'.probe ≤ y.probe := by
    intro a i
    obtain ⟨y,hy,hyd⟩ := Finset.mem_image.1 ((Dv a).equivFin.symm i).2
    obtain ⟨hy1,hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨y',hy',hm⟩ := Finset.exists_max_image
      (Ob.filter fun y => y.tag.side = a ∧ dep (pl y) a = dd a i) (fun y => y.probe)
      ⟨y,Finset.mem_filter.2 ⟨hy1,hy2,hyd⟩⟩
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.1 hy'
    exact ⟨y',h1,h2,h3,fun u hu1 hu2 hu3 => hm u (Finset.mem_filter.2 ⟨hu1,hu2,hu3⟩)⟩
  choose best hb1 hb2 hb3 hb4 using hbest
  have hOb' : ∀ {y}, y ∈ Ob → y ∈ Y ∧ y.tag.kind = .obstruction := fun hy => Finset.mem_filter.1 hy
  have hOr' : ∀ {y}, y ∈ Or → y ∈ Y ∧ y.tag.kind = .origin := fun hy => Finset.mem_filter.1 hy
  have hinj : ∀ a, Function.Injective (dd a) := fun a i i' he =>
    (Dv a).equivFin.symm.injective (Subtype.ext he)
  let sing : ℕ → Bool := fun j => if he : ∃ y ∈ Or, y.level = j then
    he.choose.tag.originSingular else false
  let bit : ℕ → Bit := fun j => if he : ∃ y ∈ Or, y.level = j then
    (if he.choose.tag.originSingular then ⟨0,true⟩ else he.choose.tag.originBit) else ⟨0,true⟩
  have hsel : ∀ y ∈ Or, sing y.level = y.tag.originSingular ∧
      bit y.level = if y.tag.originSingular then ⟨0,true⟩ else y.tag.originBit := by
    intro y hy
    have he : ∃ y' ∈ Or, y'.level = y.level := ⟨y,hy,rfl⟩
    have hc : he.choose = y := h.origin _ (hOr' he.choose_spec.1).1 _ (hOr' hy).1
      he.choose_spec.2 (hOr' he.choose_spec.1).2 (hOr' hy).2
    simp only [sing, bit, he, dite_true, hc, and_self]
  have horig : ∀ y ∈ Or, ∀ z : Fin n → Fin 2 × ℤ, rawTest s C c (pl y) y z →
      2 * s.r y.level ≤ n ∧ (bit y.level).forward = true ∧
      if sing y.level then Singularity (wordPath z) 0 (s.r (y.level+1)) (c * s.P y.level) true
      else PositiveBit (wordPath z) 0 (bit y.level) (s.r (y.level+1)) (2*s.r y.level)
        (C * s.P (y.level+1)) := by
    intro y hy z ht
    obtain ⟨h1,h2⟩ := hsel y hy
    unfold rawTest at ht
    rw [(hOr' hy).2] at ht
    refine ⟨ht.1, ?_⟩
    have ht2 := ht.2
    rw [h1, h2]
    by_cases hs : y.tag.originSingular = true
    · simp only [hs, ite_true] at ht2 ⊢; exact ⟨trivial, ht2⟩
    · simp only [hs] at ht2 ⊢; exact ht2
  let q : PathRequests :=
    { perimeter := 1, enabled := true, count := fun a => (Dv a).card, depth := dd
      probe := fun a i => (best a i).probe, placement := fun a i => pl (best a i)
      charged := fun a j => Finset.univ.filter fun i =>
        ∃ y ∈ Ob, y.tag.side = a ∧ y.level = j ∧ dep (pl y) a = dd a i
      origins := Or.image fun y => y.level, originBit := bit, originSingular := sing
      originPlacement := ⟨true,true,true,0,0,0,0,0⟩ }
  have hq1 : q.obstructions s.J = Ob.card := by
    have hcard : ∀ (a : Fin 2) (j : ℕ), (q.charged a j).card =
        (Ob.filter fun y => y.tag.side = a ∧ y.level = j).card := by
      intro a j
      have hmem : ∀ y ∈ Ob.filter (fun y => y.tag.side = a ∧ y.level = j), dep (pl y) a ∈ Dv a :=
        fun y hy => by
          obtain ⟨h1,h2,-⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_image.2 ⟨y,Finset.mem_filter.2 ⟨h1,h2⟩,rfl⟩
      refine (Finset.card_bij (fun y hy => (Dv a).equivFin ⟨dep (pl y) a,hmem y hy⟩) ?_ ?_ ?_).symm
      · intro y hy
        obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,y,h1,h2,h3,by simp [dd]⟩
      · intro y hy y' hy' he
        obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.1 hy
        obtain ⟨h1',h2',h3'⟩ := Finset.mem_filter.1 hy'
        by_contra hne
        have hs := h.apart y (hOb' h1).1 y' (hOb' h1').1 hne (h3.trans h3'.symm) (hOb' h1).2
          (hOb' h1').2 a
        have he' : dep (pl y) a = dep (pl y') a :=
          congrArg Subtype.val ((Dv a).equivFin.injective he)
        rw [he', sub_self, abs_zero] at hs
        exact absurd (hpos _ (h.level y (hOb' h1).1).1) (not_lt.2 hs.le)
      · intro i hi
        obtain ⟨-,y,h1,h2,h3,h4⟩ := Finset.mem_filter.1 hi
        refine ⟨y,Finset.mem_filter.2 ⟨h1,h2,h3⟩,?_⟩
        refine ((Dv a).equivFin.eq_symm_apply).1 (Subtype.ext h4)
    unfold PathRequests.obstructions
    simp only [hcard]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y.tag.side) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y.level) (t := Finset.range (s.J+1))
      fun y hy => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
        (h.level y (hOb' (Finset.mem_filter.1 hy).1).1).1))]
    refine Finset.sum_congr rfl fun j _ => congrArg Finset.card ?_
    ext y
    simp only [Finset.mem_filter]
    tauto
  have hq2 : q.origins.card = Or.card := Finset.card_image_of_injOn fun y hy y' hy' he =>
    h.origin y (hOr' hy).1 y' (hOr' hy').1 he (hOr' hy).2 (hOr' hy').2
  have hcount : ∀ a, (Dv a).card ≤ 2*d := by
    intro a
    have hsub : Dv a ⊆ (Finset.univ : Finset (Fin (2*d))).image fun σ =>
        if he : ∃ y ∈ Y, y.tag.seed = σ then dep (pl he.choose) a else 0 := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hv
      have hyY := (hOb' (Finset.mem_filter.1 hy).1).1
      have he : ∃ y' ∈ Y, y'.tag.seed = y.tag.seed := ⟨y,hyY,rfl⟩
      refine Finset.mem_image.2 ⟨y.tag.seed,Finset.mem_univ _,?_⟩
      simp only [he, dite_true]
      rw [h.seed _ he.choose_spec.1 _ hyY he.choose_spec.2]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hbestY : ∀ a i, best a i ∈ Y ∧ (best a i).tag.kind = .obstruction := fun a i => hOb' (hb1 a i)
  have hplaced : q.Placed s d 0 Ob.card Or.card C c L M A := by
    refine ⟨rfl,Nat.zero_lt_one,fun _ => Nat.zero_le _,hq1,hq2,?_,?_,?_⟩
    · intro a
      refine ⟨hcount a,hinj a,fun i => ⟨(h.level _ (hbestY a i).1).2,?_,h.long _ (hbestY a i).1 (hbestY a i).2⟩⟩
      have hl := h.long _ (hbestY a i).1 (hbestY a i).2
      refine lt_of_le_of_lt (h.wide _ (h.level _ (hbestY a i).1).2) ?_
      change _ < dd a i
      rw [← hb3 a i]
      unfold dep
      split_ifs
      · exact hl.2.2.2.2.2.1
      · exact hl.2.2.2.2.2.2
    · intro a j hj i hi
      obtain ⟨-,y,h1,h2,h3,h4⟩ := Finset.mem_filter.1 hi
      have hy := hOb' h1
      refine ⟨?_,?_,?_⟩
      · refine le_trans ?_ (h3 ▸ h.thin y hy.1)
        exact mul_le_mul_of_nonneg_left (h.anti _ _ (hb4 a i y h1 h2 h4)
          (h.level _ (hbestY a i).1).2) hC.le
      · have hl := h.long y hy.1 hy.2
        change _ < dd a i
        rw [← h4]
        refine lt_of_le_of_lt (h3 ▸ h.near y hy.1) ?_
        unfold dep
        split_ifs
        · exact hl.2.2.2.2.2.1
        · exact hl.2.2.2.2.2.2
      · intro i' hi' hne
        obtain ⟨-,y',h1',h2',h3',h4'⟩ := Finset.mem_filter.1 hi'
        change _ < |dd a i - dd a i'|
        rw [← h4, ← h4', ← h3]
        refine h.apart y hy.1 y' (hOb' h1').1 (fun he => hne (hinj a ?_)) (h3.trans h3'.symm) hy.2
          (hOb' h1').2 a
        rw [← h4, ← h4', he]
    · intro j hj
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hj
      refine ⟨(h.level y (hOr' hy).1).1,(horig y hy z₀ (hz₀ y (hOr' hy).1)).2.1,rfl,rfl,rfl,?_⟩
      change |(0:ℝ)| ≤ _
      rw [abs_zero]
      have h1 := (h.level y (hOr' hy).1).1
      exact mul_nonneg hC.le (h.pos _ h1)
  have hinside : Inside q s n := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hj
    have h1 := (horig y hy z₀ (hz₀ y (hOr' hy).1)).1
    exact ⟨(h.radius _ (h.level y (hOr' hy).1).1).trans h1,h1⟩
  have hK : Ob.card + Or.card = Y.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Y) fun y => y.tag.kind = .obstruction]
    congr 2
    refine Finset.filter_congr fun y _ => ?_
    cases y.tag.kind <;> simp
  have hfin := hb q Ob.card Or.card hplaced hinside
  rw [hK] at hfin
  refine le_trans (P419.rawIntegral_mono fun z => ?_) hfin
  by_cases ht : ∀ y ∈ Y, rawTest s C c (pl y) y z
  swap
  · rw [ite_eq_right ht]; exact zero_le
  rw [ite_eq_left ht, ite_eq_left]
  refine ⟨fun a i => ?_, fun j hj => ?_⟩
  · have h1 := ht _ (hbestY a i).1
    unfold rawTest at h1
    rw [(hbestY a i).2, hb2 a i] at h1
    change F10.recordIn _ (dd a i) _
    rw [← hb3 a i]
    exact h1
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hj
    exact (horig y hy z (ht y (hOr' hy).1)).2.2

end CriticalFK.P587
