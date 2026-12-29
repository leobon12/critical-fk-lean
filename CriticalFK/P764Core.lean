import CriticalFK.P764Clock

/-! Birth data of one sample, from the geometry, the good nodes, the children and the roots. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P764
open S41 S44 P468 P469

/-- Everything which is used at one sample. -/
structure Sample (c : ℝ) (w : DiskInput) (v : S07.CornerPath) : Prop where
  geo : GeometryData w.1 (duoOf c w) (sampleGeometry c w)
  nodes : NodesGood (duoOf c w)
  cells : ∀ s σ, (cell s (duoOf c w) σ).isSome →
    ∃! j, IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j
  kids : ∀ j, ((branchInField w.1 c w.2).exploration.offspring j).isSome →
    ∃! p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j
  mass : ∀ s σ j n ch, IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j →
    cell s (duoOf c w) σ = some n → (branchInField w.1 c w.2).exploration.offspring j = some ch →
    boundaryMass ch.disk = boundaryMass (rootedDisk n.duo.1 (decide (Even σ.length)))
  root : ∀ s σ n, cell s (duoOf c w) σ = some n → ∀ j raw,
    S05.rawCut 2 w.1 (sampleGeometry c w) j = some raw →
    raw.chart '' IGBlueprint.D = P114.Ma w.1 '' n.region →
    RootAt w.1 n (decide (Even σ.length)) raw
  fits : FitsNests (duoNests (duoOf c w)) v
  reg : S07.CornerRegular v

variable {c : ℝ} {w : DiskInput} {v : S07.CornerPath}

theorem Sample.nest (S : Sample c w v) (s : Side) :
    S42.Fills (nestLens s (duoOf c w)) ∧ S42.Shrinks (nestLens s (duoOf c w)) ∧
      S42.Traces (nestLens s (duoOf c w)) (S42.trunkPath v (side7 s)) := by
  obtain ⟨-, -, -, h1, h2, h3, -, -⟩ := S.fits
  have h := And.intro (h1 (side7 s)) (And.intro (h2 (side7 s)) (h3 (side7 s)))
  simpa only [duoNests, ofSide7_side7] using h

theorem Sample.life (S : Sample c w v) (s : Side) :
    v.1 = ENNReal.ofReal (2 / Real.pi * (trunkLen s (duoOf c w)).toReal) ∧
      trunkLen s (duoOf c w) < ⊤ := by
  obtain ⟨a, T, h0, -, -, -, ht, -⟩ := S.fits
  have hs := h0 (side7 s)
  simp only [duoNests, ofSide7_side7, nestLens, ite_true] at hs
  have hT : (trunkLen s (duoOf c w)).toReal = T :=
    congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Option.some.inj hs)
  have hv : v.1 = ENNReal.ofReal (2 / Real.pi * (trunkLen s (duoOf c w)).toReal) := by
    rw [hT]; exact ht
  refine ⟨hv, ?_⟩
  have hp := S.reg.1
  rw [hv, ENNReal.ofReal_pos] at hp
  exact (ENNReal.toReal_pos_iff.1 (pos_of_mul_pos_right hp clockFactor_pos.le)).2

theorem Sample.clock (S : Sample c w v) : ClockData (duoOf c w) :=
  clockData S.nodes fun s => (S.life s).2

/-- The jump of the path which belongs to an address. -/
def slot (c : ℝ) (w : DiskInput) (p : Side × List ℕ) : ℝ≥0 × S07.Side :=
  ((2 / Real.pi * foundAt (nestLens p.1 (duoOf c w)) p.2).toNNReal, side7 p.1)

theorem Sample.slot_coe (S : Sample c w v) {s : Side} {σ : List ℕ} {n : Node}
    (hn : cell s (duoOf c w) σ = some n) :
    ((slot c w (s, σ)).1 : ℝ) = 2 / Real.pi * foundAt (nestLens s (duoOf c w)) σ := by
  obtain ⟨p, hp⟩ := cell_nest_some hn
  have h0 : nestLens s (duoOf c w) [] = some
      (0, ((len 2 s (duoOf c w).1).toReal, (trunkLen s (duoOf c w)).toReal)) := by
    simp only [nestLens, ite_true]
  exact Real.coe_toNNReal _
    (mul_nonneg clockFactor_pos.le (foundAt_bounds (S.nest s).1 h0 hp).1)

/-- Size, sign and position of the jump of a cell. -/
theorem Sample.jump (S : Sample c w v) {s : Side} {σ : List ℕ} {n : Node}
    (hn : cell s (duoOf c w) σ = some n) :
    S07.IsJump v (slot c w (s, σ)) ∧
      |S07.sideJump v (side7 s) (slot c w (s, σ)).1| =
        (cellLens s (nestLens s (duoOf c w)) σ).1 + (cellLens s (nestLens s (duoOf c w)) σ).2 ∧
      (0 < S07.sideJump v (side7 s) (slot c w (s, σ)).1 ↔ Even σ.length) := by
  have hσ := cell_nonempty_address hn
  obtain ⟨p, hp⟩ := cell_nest_some hn
  obtain ⟨hF, -, hT⟩ := S.nest s
  have h1 := traces_jump_abs hF hT s hσ hp
  have h2 := traces_jump_pos_iff hF hT s hσ hp
  rw [trunkPath_jump] at h1 h2
  refine ⟨nonzero_jump_isJump S.reg ?_, h1, h2⟩
  intro h
  have h3 := cellLens_sum_pos hF s hp
  change S07.sideJump v (side7 s) (2 / Real.pi * foundAt _ σ).toNNReal = 0 at h
  rw [h, abs_zero] at h1
  exact h3.ne h1

theorem Sample.found_lt (S : Sample c w v) {s : Side} {σ : List ℕ} {n : Node}
    (hn : cell s (duoOf c w) σ = some n) :
    foundAt (nestLens s (duoOf c w)) σ < (trunkLen .left (duoOf c w)).toReal := by
  have h := (S.jump hn).1.2.1
  rw [(S.life .left).1, ENNReal.coe_lt_ofReal, S.slot_coe hn] at h
  exact lt_of_mul_lt_mul_left h clockFactor_pos.le

/-- The raw record of a child: birth coordinate, perimeter, sign. -/
theorem Sample.birth (S : Sample c w v) {s : Side} {σ : List ℕ} {j : ℕ}
    (h : IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j) :
    ∃ raw, S05.rawCut 2 w.1 (sampleGeometry c w) j = some raw ∧
      bankParameter (duoOf c w) (sampleGeometry c w) raw.time = (slot c w (s, σ)).1 ∧
      raw.perimeter = (cellLens s (nestLens s (duoOf c w)) σ).1 +
        (cellLens s (nestLens s (duoOf c w)) σ).2 ∧
      (raw.positive = true ↔ Even σ.length) := by
  have h' := h
  obtain ⟨n, ch, hn, hch, he, -, hpos⟩ := h'
  have hch' := hch
  change (S05.rawCut 2 w.1 (sampleGeometry c w) j).map
    (S05.pinchChild 2 w.1 (sampleGeometry c w)) = some ch at hch'
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.1 hch'
  have he' : raw.chart '' IGBlueprint.D = P114.Ma w.1 '' n.region := by
    rw [← cell_parent_image S.geo.marks hn]
    exact he
  have hσ := cell_nonempty_address hn
  obtain ⟨b, hb⟩ : ∃ b, bead s (duoOf c w) σ = some b := by
    have hn' := hn
    simp only [cell, hσ, ite_false] at hn'
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 hn'
    exact ⟨b, hb⟩
  refine ⟨raw, hraw, ?_, ?_, hpos⟩
  · apply NNReal.coe_injective
    rw [S.slot_coe hn]
    exact bank_at_birth S.geo S.nodes S.clock hn (S.found_lt hn) hraw (S.root s σ n hn j raw hraw he')
  · have hper := child_nested_perimeter
      (ch := S05.pinchChild 2 w.1 (sampleGeometry c w) raw) hσ hb hn (S.nodes s σ b hb)
      (S.nest s).1 (fun k u hu => ((S.nodes s (k :: σ) u hu).lens s).2) (branch_perimeter hch)
      (S.mass s σ j n _ h hn hch)
    exact hper

theorem slot_injective (S : Sample c w v) {p q : Side × List ℕ} {n m : Node}
    (hn : cell p.1 (duoOf c w) p.2 = some n) (hm : cell q.1 (duoOf c w) q.2 = some m)
    (he : slot c w p = slot c w q) : p = q := by
  obtain ⟨s, σ⟩ := p
  obtain ⟨s', τ⟩ := q
  have hs : s = s' := by
    have h := congrArg (fun a => ofSide7 a.2) he
    simpa only [slot, ofSide7_side7] using h
  subst s'
  have ht : foundAt (nestLens s (duoOf c w)) σ = foundAt (nestLens s (duoOf c w)) τ := by
    have h := congrArg (fun a : ℝ≥0 × S07.Side => (a.1 : ℝ)) he
    rw [S.slot_coe hn, S.slot_coe hm] at h
    exact mul_left_cancel₀ clockFactor_pos.ne' h
  obtain ⟨p, hp⟩ := cell_nest_some hn
  obtain ⟨q, hq⟩ := cell_nest_some hm
  have e : σ = τ := foundAt_injective (S.nest s).1 (S.nest s).2.2 (cell_nonempty_address hn)
    (cell_nonempty_address hm) hp hq ht
  rw [e]

/-- **The birth data of a sample.** -/
theorem Sample.birthData (S : Sample c w v) : BirthData c w v := by
  have K := S.clock
  have hlife := (S.life .left).1
  have hmono := K.bank_mono S.geo.tour.clock.2.1
  have hex : ∀ j raw, S05.rawCut 2 w.1 (sampleGeometry c w) j = some raw →
      ∃ p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j := by
    intro j raw hj
    refine (S.kids j ?_).exists
    change ((S05.rawCut 2 w.1 (sampleGeometry c w) j).map _).isSome
    rw [hj]; rfl
  let q : ℕ → ℝ≥0 × S07.Side := fun j =>
    if h : ∃ p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j
    then slot c w h.choose else (0, .left)
  have hq : ∀ j (p : Side × List ℕ),
      IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j → q j = slot c w p := by
    intro j p hp
    have h : ∃ p : Side × List ℕ,
        IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j := ⟨p, hp⟩
    have hs : ((branchInField w.1 c w.2).exploration.offspring j).isSome := by
      obtain ⟨-, ch, -, hch, -⟩ := hp
      simp [hch]
    change (if h : _ then _ else _) = _
    rw [dite_eq_left h, (S.kids j hs).unique h.choose_spec hp]
  have hdata : ∀ j raw, S05.rawCut 2 w.1 (sampleGeometry c w) j = some raw →
      S07.IsJump v (q j) ∧ raw.perimeter = |S07.sideJump v (q j).2 (q j).1| ∧
      (raw.positive = true ↔ 0 < S07.sideJump v (q j).2 (q j).1) ∧
      bankParameter (duoOf c w) (sampleGeometry c w) raw.time = (q j).1 := by
    intro j raw hj
    obtain ⟨⟨s, σ⟩, hp⟩ := hex j raw hj
    obtain ⟨raw', hj', h1, h2, h3⟩ := S.birth hp
    obtain rfl : raw = raw' := Option.some.inj (hj.symm.trans hj')
    rw [hq j (s, σ) hp]
    obtain ⟨n, -, hn, -⟩ := hp
    obtain ⟨g1, g2, g3⟩ := S.jump hn
    exact ⟨g1, h2.trans g2.symm, h3.trans g3.symm, h1⟩
  refine ⟨⟨fun r => hlife ▸ K.bank_lt _ r, q, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j raw hj
    obtain ⟨h1, h2, h3, h4⟩ := hdata j raw hj
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, h1, h2, h3⟩
    rw [h0, K.bank_zero S.geo.tour.clock.2.2.1] at h4
    exact h1.1.ne h4
  · intro j k raw raw' hj hk he
    obtain ⟨p, hp⟩ := hex j raw hj
    obtain ⟨p', hp'⟩ := hex k raw' hk
    rw [hq j p hp, hq k p' hp'] at he
    have hpc := hp
    have hpc' := hp'
    obtain ⟨n, -, hn, -⟩ := hpc
    obtain ⟨m, -, hm, -⟩ := hpc'
    obtain rfl := slot_injective S hn hm he
    exact (S.cells p.1 p.2 (by simp [hn])).unique hp hp'
  · rintro ⟨t, a⟩ ht
    have hs : side7 (ofSide7 a) = a := by cases a <;> rfl
    have h0 : nestLens (ofSide7 a) (duoOf c w) [] = some (0,
        ((len 2 (ofSide7 a) (duoOf c w).1).toReal, (trunkLen (ofSide7 a) (duoOf c w)).toReal)) := by
      simp only [nestLens, ite_true]
    obtain ⟨hF, hS, hT⟩ := S.nest (ofSide7 a)
    obtain ⟨σ, p, hσ, hp, hf⟩ := corner_jump_is_discovery h0 hF hS hT (S.life _).1 (hs.symm ▸ ht)
    obtain ⟨j, hj, -⟩ := S.cells _ σ (cell_some_of_goodNode hσ hp (S.nodes _ σ))
    obtain ⟨raw, hraw, -⟩ := S.birth hj
    refine ⟨j, raw, hraw, ?_⟩
    rw [hq j (ofSide7 a, σ) hj]
    refine Prod.ext ?_ hs
    change (2 / Real.pi * foundAt _ σ).toNNReal = t
    rw [hf, Real.toNNReal_coe]
  · intro r j raw hj
    obtain ⟨-, -, -, h4⟩ := hdata j raw hj
    rw [← h4]
    exact ⟨fun h => le_of_not_gt fun hlt => h.not_ge (hmono hlt.le), fun h => hmono h⟩
  · exact (K.bank_sup S.geo.tour.clock.2.2.2).trans hlife.symm
  · intro s σ j ch hj hch
    obtain ⟨raw, hraw, h1, h2, -⟩ := S.birth hj
    obtain ⟨n, -, hn, -⟩ := hj
    refine ⟨raw, hraw, ?_, ?_⟩
    · rw [← S.slot_coe hn]
      exact congrArg NNReal.toReal h1
    · change (S05.rawCut 2 w.1 (sampleGeometry c w) j).map _ = some ch at hch
      rw [hraw, Option.map_some] at hch
      rw [← Option.some.inj hch]
      exact h2

end CriticalFK.P764
#print axioms CriticalFK.P764.Sample.birthData
