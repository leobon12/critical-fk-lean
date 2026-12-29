import CriticalFK.P1734Sum
import CriticalFK.P1734Read
import CriticalFK.P1158Plan

/-! P1734: the exchange of the disk at the address `l`, for the law of the pair. `A` is a set of samples whose disk at `l` is in `H`; in a class of
samples with the same outside the disk is a critical disk conditioned on `H`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open I01 P594 S03 P1158 P480

/-- The probability, over the tape, that the disk `z.2` is the disk at `l` and the sample is in `A`. -/
def prt (l : S12.Address) (A : Set PalmSample) (z : Pt) : ℝ≥0∞ :=
  seedsLaw {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ withTape z.1 u ∈ A}

theorem prt_ne {l : S12.Address} {A : Set PalmSample} {z : Pt} (h : prt l A z ≠ 0) :
    ∃ u, HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ withTape z.1 u ∈ A := by
  by_contra hn
  push Not at hn
  refine h ?_
  unfold prt
  rw [show {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ withTape z.1 u ∈ A} = ∅ from
    eq_empty_of_forall_notMem fun u hu => hn u hu.1 hu.2, measure_empty]

/-- What the exchange needs of the set `A`. -/
structure Good (P : ℝ) (l : S12.Address) (A : Set PalmSample) (H : Set S08.Filling) : Prop where
  meas : MeasurableSet A
  some : ∀ x ∈ A, (finiteCaller x l).isSome
  hold : ∀ x ∈ A, ∀ D, HoleDisk l x D → D.filling ∈ H ∧ 0 < D.filling.1
  same : ∀ a b : Pt, palmWeight P a.1 ≠ 0 → palmWeight P b.1 ≠ 0 → Same a b → fillOf a ∈ H → fillOf b ∈ H → prt l A a = prt l A b

variable {P : ℝ} {l : S12.Address} {A : Set PalmSample} {H : Set S08.Filling}

theorem outside_tape {x x' : PalmSample} {D : ED x} {q' : Core x'} {ρ : Sd x → Sd x' → Prop} {D' : ED x'} (h : Outside x x' D D' ρ)
    (hq : q' = core D') : Outside x x' D (ofCore q') ρ := by
  subst hq
  exact ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located,
    ⟨⟨h.located'.flip, h.located'.cross, h.located'.vertex, h.located'.color, h.located'.rim⟩, h.located'.next⟩,
    h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩

theorem fibre (h2 : CriticalFK.P1158.Gap2) (a : Pt) (y : PalmSample) (ha : palmWeight P a.1 ≠ 0) (hy : palmWeight P y ≠ 0)
    (hc : P659.readCode a.1 = P659.readCode y) (hv : ∃ u, HoleDisk l (withTape a.1 u) (ofCore (x := a.1) a.2)) (hp : 0 < (fillOf a).1) :
    ∃ q : Core y, Same a ⟨y,q⟩ ∧ q.1.1 = fillOf a := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨D', ρ, h, hf⟩ := h2.1 P l a.1 y u (ofCore a.2) ha hy hc hu hp
  exact ⟨core D', ⟨ρ, outside_tape h rfl⟩, hf⟩

theorem total_same (h2 : CriticalFK.P1158.Gap2) (hA : ∀ x ∈ A, ∀ D, HoleDisk l x D → 0 < D.filling.1)
    (hs : ∀ a b : Pt, palmWeight P a.1 ≠ 0 → palmWeight P b.1 ≠ 0 → Same a b → fillOf a = fillOf b → prt l A a = prt l A b) {x y : PalmSample}
    (hx : palmWeight P x ≠ 0) (hy : palmWeight P y ≠ 0) (hxy : P659.readCode x = P659.readCode y) :
    ∑' q : Core x, prt l A ⟨x,q⟩ = ∑' q : Core y, prt l A ⟨y,q⟩ := by
  have fib : ∀ {x y : PalmSample}, palmWeight P x ≠ 0 → palmWeight P y ≠ 0 → P659.readCode x = P659.readCode y → ∀ q : Core x,
      prt l A ⟨x,q⟩ ≠ 0 → ∃ q' : Core y, Same ⟨x,q⟩ ⟨y,q'⟩ ∧ q'.1.1 = q.1.1 := by
    intro x y hx hy hxy q hq
    obtain ⟨u, h1, h3⟩ := prt_ne hq
    exact fibre h2 ⟨x,q⟩ y hx hy hxy ⟨u, h1⟩ (hA _ h3 _ h1)
  have tr : ∀ {a b c : Pt}, Same a b → Same b c → Same a c := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  have sy : ∀ {a b : Pt}, Same a b → Same b a := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  have un : ∀ {x} {q q' : Core x}, Same ⟨x,q⟩ ⟨x,q'⟩ → q.1.1 = q'.1.1 → q = q' := fun ⟨_, h⟩ he => h2.2.2 _ _ _ _ h he
  let i : Function.support (fun q : Core y => prt l A ⟨y,q⟩) → Core x := fun q => (fib hy hx hxy.symm q.1 q.2).choose
  have hi : ∀ q, Same ⟨y,q.1⟩ ⟨x,i q⟩ ∧ (i q).1.1 = q.1.1.1 := fun q => (fib hy hx hxy.symm q.1 q.2).choose_spec
  refine tsum_eq_tsum_of_ne_zero_bij i ?_ ?_ ?_
  · intro q q' h
    have h1 := hi q
    have h2 := hi q'
    rw [h] at h1
    exact Subtype.ext (un (tr h1.1 (sy h2.1)) (h1.2.symm.trans h2.2))
  · intro q hq
    obtain ⟨q', h1, h3⟩ := fib hx hy hxy q hq
    have h4 : prt l A ⟨y,q'⟩ ≠ 0 := by rw [← hs _ _ hx hy h1 h3.symm]; exact hq
    have h5 := hi ⟨q', h4⟩
    exact ⟨⟨q', h4⟩, un (tr (sy h5.1) (sy h1)) (h5.2.trans h3)⟩
  · intro q
    exact (hs _ _ hy hx (hi q).1 (hi q).2.symm).symm

/-- The points of the sum. -/
abbrev Zt (P : ℝ) := Σ c : Codes P, Core (rep c)

theorem mass_sum (h2 : CriticalFK.P1158.Gap2) (hm : MeasurableSet A) (h0 : ∀ x ∈ A, (finiteCaller x l).isSome)
    (hA : ∀ x ∈ A, ∀ D, HoleDisk l x D → 0 < D.filling.1)
    (hs : ∀ a b : Pt, palmWeight P a.1 ≠ 0 → palmWeight P b.1 ≠ 0 → Same a b → fillOf a = fillOf b → prt l A a = prt l A b) :
    pairLaw P A = ∑' z : Zt P, S48.mixedCode P {z.1.1} * prt l A ⟨rep z.1,z.2⟩ := by
  let κ : P191.CutCode → ℝ≥0∞ := fun c =>
    if h : ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c then ∑' q : Core (rep (P := P) ⟨c,h⟩), prt l A ⟨_,q⟩ else 0
  -- the disks at `l` split the tapes
  have split : ∀ x : PalmSample, ∫⁻ u, A.indicator 1 (withTape x u) ∂seedsLaw = ∑' q : Core x, prt l A ⟨x,q⟩ := by
    intro x
    have hmA : MeasurableSet {u | withTape x u ∈ A} := withTape_measurable x hm
    have e1 : ∫⁻ u, A.indicator 1 (withTape x u) ∂seedsLaw = seedsLaw {u | withTape x u ∈ A} := by
      rw [← lintegral_indicator_one hmA]
      rfl
    have e2 : {u | withTape x u ∈ A} = ⋃ q : Core x, {u | HoleDisk l (withTape x u) (ofCore (x := x) q) ∧ withTape x u ∈ A} := by
      ext u
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.2⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (h0 _ h)
      exact ⟨core (x := x) d.disk, ⟨d, hd, rfl⟩, h⟩
    rw [e1, e2, measure_iUnion]
    · rfl
    · intro q q' hne
      refine disjoint_left.2 ?_
      rintro u ⟨⟨d, hd, h1⟩, -⟩ ⟨⟨d', hd', h2⟩, -⟩
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      exact hne (h1.symm.trans h2)
    · exact fun q => (holeDisk_measurable l x q).inter hmA
  have hT := code_sum (P := P) (g := A.indicator 1) (measurable_one.indicator hm) κ fun x hx => by
      have h : ∃ y, palmWeight P y ≠ 0 ∧ P659.readCode y = P659.readCode x := ⟨x, hx, rfl⟩
      rw [split x]
      change _ = dite _ _ _
      rw [dite_eq_left h]
      exact total_same h2 hA hs hx (rep_weight _) (rep_code (P := P) ⟨_,h⟩).symm
  rw [lintegral_indicator_one hm] at hT
  rw [hT]
  have hs' : ∑' c, S48.mixedCode P {c} * κ c = ∑' c : Codes P, S48.mixedCode P {c.1} * ∑' q : Core (rep c), prt l A ⟨_,q⟩ := by
    symm
    refine (tsum_congr fun c : Codes P => ?_).trans (tsum_subtype_eq_of_support_subset
      (s := {c | ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c}) ?_)
    · have hc : ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c.1 := c.2
      have h1 : κ c.1 = ∑' q : Core (rep c), prt l A ⟨_,q⟩ := dite_eq_left hc
      rw [h1]
    · intro c hc
      by_contra hn
      have hn' : ¬ ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c := hn
      have h1 : κ c = 0 := dite_eq_right hn'
      exact hc (by simp [h1])
  rw [hs']
  refine Eq.trans (tsum_congr fun c => ?_) (ENNReal.tsum_sigma' _).symm
  exact ENNReal.tsum_mul_left.symm

theorem fill_volume {x : PalmSample} {D : ED x} (h : HoleDisk l x D) : diskVolume D.filling.2 ≤ 2 * (x.1 + 1) := by
  rw [← h.size]; exact diskSize_le l x

/-- **A given size.** -/
theorem size_bound (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (hP : 1 < P) (G : Good P l A H) (n : ℕ) (θ : ℝ≥0∞)
    (hθ : ∀ x ∈ A, ∀ D, HoleDisk l x D → ∀ v ≤ 2 * (n + 1), crit D.filling.1 {F | F ∈ H ∧ diskVolume F.2 = v} ≤ θ * crit D.filling.1 H) :
    pairLaw P (A ∩ sizeSet n) ≤ θ * pairLaw P A := by
  have zero : ∀ a : Pt, fillOf a ∉ H → prt l A a = 0 := fun a ha => by
    by_contra h
    obtain ⟨u, h3, h4⟩ := prt_ne h
    exact ha (G.hold _ h4 _ h3).1
  have hs : ∀ a b : Pt, palmWeight P a.1 ≠ 0 → palmWeight P b.1 ≠ 0 → Same a b → fillOf a = fillOf b → prt l A a = prt l A b := by
    intro a b ha hb h he
    by_cases hf : fillOf a ∈ H
    · exact G.same a b ha hb h hf (he ▸ hf)
    · rw [zero a hf, zero b (he ▸ hf)]
  have cut : ∀ a : Pt, prt l (A ∩ sizeSet n) a = if a.1.1 = n then prt l A a else 0 := by
    intro a
    split_ifs with ha
    · unfold prt
      congr 1
      ext u
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ha⟩⟩
    · by_contra h
      obtain ⟨u, -, -, h3⟩ := prt_ne h
      exact ha h3
  have sz : ∀ a b : Pt, Same a b → 2 * (2 * (b.1.1 + 1)) + 2 * diskVolume (fillOf a).2 = 2 * (2 * (a.1.1 + 1)) + 2 * diskVolume (fillOf b).2 :=
    fun a b ⟨_, h⟩ => h.size
  have hA : ∀ x ∈ A, ∀ D, HoleDisk l x D → 0 < D.filling.1 := fun x hx D hD => (G.hold x hx D hD).2
  rw [mass_sum h2 G.meas G.some hA hs, mass_sum h2 (G.meas.inter (measurableSet_size n)) (fun x hx => G.some x hx.1) (fun x hx => hA x hx.1)
    fun a b ha hb h he => by
      rw [cut, cut, hs a b ha hb h he]
      have h3 := sz a b h
      rw [he] at h3
      simp only [show a.1.1 = b.1.1 by omega]]
  have tr : ∀ {a b c : Pt}, Same a b → Same b c → Same a c := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  have sy : ∀ {a b : Pt}, Same a b → Same b a := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  let pt : Zt P → Pt := fun z => ⟨rep z.1,z.2⟩
  let E : Set (Zt P) := {z | (rep z.1).1 = n}
  have key := swap_bound (Z := Zt P) (fun z => S48.mixedCode P {z.1.1}) (fun z => z.2.1.1) (fun z z' => z = z' ∨ Same (pt z) (pt z'))
    (fun z => prt l A (pt z)) H E θ (fun a => .inl rfl) (fun h => h.elim (fun h => .inl h.symm) fun h => .inr (sy h))
    (fun {a b c} h h' => by
      rcases h with rfl | h
      · exact h'
      · rcases h' with rfl | h'
        · exact .inr h
        · exact .inr (tr h h'))
    (fun {a b} h he => by
      rcases h with h | h
      · exact h
      obtain ⟨c, q⟩ := a
      obtain ⟨c', q'⟩ := b
      obtain ⟨ρ, ho⟩ := h
      obtain rfl : c = c' := Subtype.ext ((rep_code c).symm.trans
        ((h2.2.1 P _ _ _ _ _ (rep_weight c) (rep_weight c') ho he).trans (rep_code c')))
      exact congrArg _ (h2.2.2 _ _ _ _ ho he))
    (fun {a b} h ha hb => by
      rcases h with rfl | h
      · rfl
      · exact G.same _ _ (rep_weight _) (rep_weight _) h ha hb)
    (fun z hz => by by_contra hn; exact hz (zero (pt z) hn))
    (fun z hz F hF hp => by
      obtain ⟨c, q⟩ := z
      obtain ⟨u, h3, h4⟩ := prt_ne hz
      obtain ⟨p, F⟩ := F
      obtain rfl : p = q.1.1.1 := hp
      obtain ⟨x', D', ρ, hx, h, hf, hw⟩ := h1 P l (rep c) u (ofCore q) hP (rep_weight c) h3 (hA _ h4 _ h3) F
      let b : Pt := ⟨x',core D'⟩
      have hb : Same ⟨rep c,q⟩ b := ⟨ρ, outside_tape h rfl⟩
      have hbf : fillOf b = ⟨q.1.1.1,F⟩ := hf
      have hbp : prt l A b ≠ 0 := by
        rw [← G.same ⟨rep c,q⟩ b (rep_weight c) hx hb (G.hold _ h4 _ h3).1 (by rw [hbf]; exact hF)]; exact hz
      let c' : Codes P := ⟨P659.readCode x', x', hx, rfl⟩
      obtain ⟨u', h5, h6⟩ := prt_ne hbp
      obtain ⟨q', h7, h8⟩ := fibre (P := P) h2 b (rep c') hx (rep_weight c') (rep_code c').symm ⟨u', h5⟩ (hA _ h6 _ h5)
      refine ⟨⟨c',q'⟩, .inr (tr hb h7), h8.trans hbf, ?_⟩
      rw [rep_code c] at hw
      exact hw)
    (fun {a b} h => by
      rcases h with rfl | ⟨ρ, h⟩
      · rfl
      · exact h.per.symm)
    (fun z hz => by
      obtain ⟨u, h3, h4⟩ := prt_ne hz
      have hin := hθ _ h4 _ h3
      set v := 2 * (n + 1) + diskVolume z.2.1.1.2 - 2 * ((rep z.1).1 + 1)
      have vol : ∀ F : S08.Filling, (F ∈ H ∧ ∃ z' ∈ E, (z = z' ∨ Same (pt z) (pt z')) ∧ z'.2.1.1 = F) →
          diskVolume F.2 = v ∧ v ≤ 2 * (n + 1) := by
        rintro F ⟨hF, z', hz', h5, rfl⟩
        have h6 : prt l A (pt z') ≠ 0 := by
          rcases h5 with rfl | h5
          · exact hz
          · rw [← G.same _ _ (rep_weight _) (rep_weight _) h5 (G.hold _ h4 _ h3).1 hF]; exact hz
        obtain ⟨u', h7, h8⟩ := prt_ne h6
        have h9 : diskVolume z'.2.1.1.2 ≤ 2 * ((rep z'.1).1 + 1) := fill_volume h7
        have hz' : (rep z'.1).1 = n := hz'
        have h10 : diskVolume z'.2.1.1.2 = v := by
          rcases h5 with rfl | h5
          · omega
          · have h11 : 2 * (2 * ((rep z'.1).1 + 1)) + 2 * diskVolume z.2.1.1.2 = 2 * (2 * ((rep z.1).1 + 1)) + 2 * diskVolume z'.2.1.1.2 :=
              sz _ _ h5
            omega
        exact ⟨h10, by omega⟩
      by_cases hv : v ≤ 2 * (n + 1)
      · exact (measure_mono (t := {F | F ∈ H ∧ diskVolume F.2 = v}) fun F hF => ⟨hF.1, (vol F hF).1⟩).trans (hin v hv)
      · refine le_trans (le_of_eq ?_) (zero_le (a := _))
        rw [show {F : S08.Filling | F ∈ H ∧ ∃ z' ∈ E, (z = z' ∨ Same (pt z) (pt z')) ∧ z'.2.1.1 = F} = ∅ from
          eq_empty_of_forall_notMem fun F hF => hv (vol F hF).2, measure_empty])
  refine le_trans (le_of_eq (tsum_congr fun z => ?_)) key
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz, cut, ite_eq_left (show (rep z.1).1 = n from hz)]
  · rw [indicator_of_notMem hz, cut, ite_eq_right (show ¬ (rep z.1).1 = n from hz), mul_zero]

end CriticalFK.P1734
