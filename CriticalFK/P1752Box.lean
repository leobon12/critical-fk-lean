import CriticalFK.P1752Move

/-! P1752: the mark cell of one key is a union of boxes, one for each realized pair (ranks, spots), and the
mass of a box is a product over the neutral marks. No limit and no geometry of maps here. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01

/-- The neutral marks which a chart uses. -/
def MarkOf (c : FiniteChartCode) (k : ℕ) : Prop :=
  ∃ z : ℕ × MosaicRequest × Bool × ℚ × ℚ, (reqs c)[z.1]? = some z.2.1 ∧
    timeAt z.2.1 z.2.2.1 = some (.mark z.2.2.2.1 z.2.2.2.2 k)

abbrev Mark (c : FiniteChartCode) := {k // MarkOf c k}

variable {c : FiniteChartCode}

/-- One chosen use of each mark. -/
def useI (κ : Mark c) : ℕ := κ.2.choose.1
def useA (κ : Mark c) : MosaicRequest := κ.2.choose.2.1
def useB (κ : Mark c) : Bool := κ.2.choose.2.2.1
def low (κ : Mark c) : ℚ := κ.2.choose.2.2.2.1
def high (κ : Mark c) : ℚ := κ.2.choose.2.2.2.2

theorem use_spec (κ : Mark c) : (reqs c)[useI κ]? = some (useA κ) ∧
    timeAt (useA κ) (useB κ) = some (.mark (low κ) (high κ) κ.1) := κ.2.choose_spec

instance : Finite (Mark c) := by
  refine Finite.of_injective (β := Fin (reqs c).length × Bool)
    (fun κ => (⟨useI κ, (List.getElem?_eq_some_iff.1 (use_spec κ).1).1⟩, useB κ)) fun κ κ' h => ?_
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  have h1 := use_spec κ
  have h2 := use_spec κ'
  have e : useA κ = useA κ' := Option.some.inj (h1.1.symm.trans ((congrArg _ h.1).trans h2.1))
  have h3 := h1.2
  rw [e, h.2] at h3
  have h4 := h3.symm.trans h2.2
  simp only [Option.some.injEq, MosaicTime.mark.injEq] at h4
  exact Subtype.ext h4.2.2

instance : Fintype (Mark c) := Fintype.ofFinite _

def spots (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (κ : Mark c) : Spot :=
  spotAt (pieceOf c x P m (useI κ) (useA κ)) (useB κ)

/-- One side of a box. -/
def side (P : ℝ) (lo hi : ℚ) (s : Spot) : Set ℝ :=
  {t | (0 < t ∧ t < 1) ∧ ((s.1:ℝ) ≤ spotLen P s * (lo + ((hi:ℝ)-lo)*t) ∧
    spotLen P s * (lo + ((hi:ℝ)-lo)*t) < s.1 + 1) ∧ (s.2.isSome = true → lo + ((hi:ℝ)-lo)*t ≤ 1)}

theorem side_measurable (P : ℝ) (lo hi : ℚ) (s : Spot) : MeasurableSet (side P lo hi s) := by
  have h : Measurable fun t : ℝ => (lo:ℝ) + ((hi:ℝ)-lo)*t := by fun_prop
  exact ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const)).inter
    (((measurableSet_le measurable_const (h.const_mul _)).inter (measurableSet_lt (h.const_mul _) measurable_const)).inter
      ((MeasurableSet.const _).imp (measurableSet_le h measurable_const)))

def box (c : FiniteChartCode) (P : ℝ) (v : Mark c → Spot) : Set Seeds :=
  {u | ∀ κ : Mark c, u (4,[],κ.1) ∈ side P (low κ) (high κ) (v κ)}

variable {x : PalmSample} {P : ℝ} {r : List ℕ} {u u' : Seeds}

theorem spotLen_nonneg {P : ℝ} (hP : 1 < P) (s : Spot) : 0 ≤ spotLen P s := by
  unfold spotLen
  cases s.2 with
  | none => exact (P1302.peelingTime_pos hP).le
  | some l => exact Nat.cast_nonneg l

theorem self_box (hP : 1 < P) (hx : c.Realized x P (u,r)) : u ∈ box c P (spots c x P (u,r)) := by
  intro κ
  obtain ⟨h1, h2⟩ := use_spec κ
  obtain ⟨hI, hf, hl⟩ := spot_floor hx h1 h2
  have hd : (0:ℝ) < (high κ:ℝ) - low κ := sub_pos.2 (by exact_mod_cast hI.2.1)
  have ht : mosaicTime (u,r) (.mark (low κ) (high κ) κ.1) = low κ + ((high κ:ℝ) - low κ) * u (4,[],κ.1) := rfl
  have h3 := hI.2.2.1
  have h4 := hI.2.2.2
  rw [ht] at h3 h4 hf hl
  have h0 : 0 ≤ spotLen P (spots c x P (u,r) κ) * (low κ + ((high κ:ℝ) - low κ) * u (4,[],κ.1)) :=
    mul_nonneg (spotLen_nonneg hP _) (hI.1.trans h3.le)
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, fun h => ?_⟩
  · have := (Nat.floor_eq_iff h0).1 hf.symm
    exact this
  · obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 h
    exact (hl l hl').2.2

theorem respects_of_box (hP : 1 < P) (hx : c.Realized x P (u,r)) (hu : u' ∈ box c P (spots c x P (u,r))) :
    Respects c x P r u u' := by
  intro i a b lo hi k ha hb
  obtain ⟨κ, hk⟩ : ∃ κ : Mark c, κ.1 = k := ⟨⟨k, (i,a,b,lo,hi), ha, hb⟩, rfl⟩
  subst hk
  obtain ⟨h1, h2⟩ := use_spec κ
  obtain ⟨rfl, rfl, hs⟩ := spot_same hx ha h1 hb h2
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hu κ
  have hI := (spot_floor hx ha hb).1
  have hd : (0:ℝ) < (high κ:ℝ) - low κ := sub_pos.2 (by exact_mod_cast hI.2.1)
  have a1' : 0 < u' (4,[],κ.1) := a1
  have a2' : u' (4,[],κ.1) < 1 := a2
  have ht : mosaicTime (u',r) (.mark (low κ) (high κ) κ.1) = low κ + ((high κ:ℝ) - low κ) * u' (4,[],κ.1) := rfl
  have k1 : (low κ:ℝ) < low κ + ((high κ:ℝ) - low κ) * u' (4,[],κ.1) := by nlinarith
  have k2 : low κ + ((high κ:ℝ) - low κ) * u' (4,[],κ.1) < high κ := by nlinarith
  rw [hs, ht]
  refine ⟨⟨hI.1, hI.2.1, by rw [ht]; exact k1, by rw [ht]; exact k2⟩, ?_, fun l hl => ?_⟩
  · exact ((Nat.floor_eq_iff (mul_nonneg (spotLen_nonneg hP _) (hI.1.trans k1.le))).2 ⟨a3, a4⟩).symm
  · exact a5 (by change (spots c x P (u,r) κ).2.isSome = true; unfold spots; rw [hl]; rfl)

/-- Realized pairs (ranks, spots) of one key. -/
def types (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set (List ℕ × (Mark c → Spot)) :=
  {z | ∃ u, boundedChartMarks c bound (u,z.1) ∧
    pairLaw P {x | x ∈ P1300.mapsAt P1300.At.now c P k (u,z.1) ∧ spots c x P (u,z.1) = z.2} ≠ 0}

/-- THE CELL IS A UNION OF BOXES. -/
theorem cell_eq (hP : 1 < P) (bound : ℕ) (k : RawChartKey c) :
    P1300.markCell P1300.At.now c bound P k = ⋃ z ∈ types c bound P k, box c P z.2 ×ˢ {z.1} := by
  ext ⟨u, r⟩
  simp only [mem_iUnion, mem_prod, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨hb, hm⟩
    have : ∃ v, pairLaw P {x | x ∈ P1300.mapsAt P1300.At.now c P k (u,r) ∧ spots c x P (u,r) = v} ≠ 0 := by
      by_contra h
      push Not at h
      refine hm (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h))
      exact mem_iUnion.2 ⟨_, hx, rfl⟩
    obtain ⟨v, hv⟩ := this
    obtain ⟨x, hx, rfl⟩ := nonempty_of_measure_ne_zero hv
    exact ⟨(r, _), ⟨u, hb, hv⟩, self_box hP hx.1.1, rfl⟩
  · rintro ⟨⟨r', v⟩, ⟨u₀, hb, hv⟩, hu, rfl⟩
    refine ⟨hb, fun h => hv (measure_mono_null ?_ h)⟩
    rintro x ⟨⟨⟨h1, h2⟩, h3⟩, h0⟩
    have h0 : spots c x P (u₀, r) = v := h0
    subst h0
    have hR := respects_of_box hP h1 hu
    obtain ⟨h4, h5⟩ := key_same h1 hR
    exact ⟨⟨realized_same h1 hR, h5 h2⟩, h4.trans h3⟩

theorem box_measurable (P : ℝ) (v : Mark c → Spot) : MeasurableSet (box c P v) := by
  have : box c P v = ⋂ κ : Mark c, (fun u : Seeds => u (4,[],κ.1)) ⁻¹' side P (low κ) (high κ) (v κ) := by
    ext u; simp [box]
  rw [this]
  exact .iInter fun κ => (side_measurable _ _ _ _).preimage (measurable_pi_apply _)

theorem box_mass (P : ℝ) (v : Mark c → Spot) :
    seedsLaw (box c P v) = ∏ κ : Mark c, seedLaw (side P (low κ) (high κ) (v κ)) :=
  P1302.seeds_box (fun κ : Mark c => ((4,[],κ.1) : SeedKey))
    (fun a b h => Subtype.ext (by simpa using h)) _ fun κ => side_measurable _ _ _ _

theorem slab_mass (B : Set Seeds) (r : List ℕ) : mosaicMarkLaw (B ×ˢ {r}) = seedsLaw B := by
  have := P1300.seeds_probability
  rw [mosaicMarkLaw, Measure.prod_prod, Measure.count_singleton, mul_one]

theorem side_le {lo hi : ℚ} (h : lo < hi) {s : Spot} (hL : 0 < spotLen P s) :
    seedLaw (side P lo hi s) ≤ ENNReal.ofReal (1 / (spotLen P s * ((hi:ℝ)-lo))) :=
  (measure_mono fun _ ht => ht.2.1).trans
    (P1302.floor_cell hL (by exact_mod_cast h) s.1)

theorem side_null {lo hi : ℚ} (h : lo < hi) {s : Spot} {l : ℕ} (hs : s.2 = some l) (h0 : 0 < l) (hl : l ≤ s.1) :
    seedLaw (side P lo hi s) = 0 := by
  have hd : (0:ℝ) < (hi:ℝ) - lo := sub_pos.2 (by exact_mod_cast h)
  refine measure_mono_null (t := {(1 - lo) / ((hi:ℝ)-lo)}) ?_ ?_
  · rintro t ⟨-, ⟨h1, -⟩, h2⟩
    have h3 := h2 (by rw [hs]; rfl)
    have h4 : spotLen P s = l := by unfold spotLen; rw [hs]
    have h5 : (0:ℝ) < l := by exact_mod_cast h0
    have h6 : (l:ℝ) ≤ s.1 := by exact_mod_cast hl
    rw [h4] at h1
    rw [mem_singleton_iff, eq_div_iff hd.ne']
    nlinarith
  · exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le

theorem side_eq {lo hi : ℚ} (h : lo < hi) {s : Spot} (hL : 0 < spotLen P s) (h1 : spotLen P s * lo ≤ s.1)
    (h2 : (s.1:ℝ) + 1 ≤ spotLen P s * hi) (h3 : ∀ l, s.2 = some l → s.1 < l) :
    seedLaw (side P lo hi s) = ENNReal.ofReal (1 / (spotLen P s * ((hi:ℝ)-lo))) := by
  refine le_antisymm (side_le h hL) ?_
  have hd : (0:ℝ) < (hi:ℝ) - lo := sub_pos.2 (by exact_mod_cast h)
  set L := spotLen P s with hLdef
  have hA : 0 ≤ ((s.1:ℝ)/L-lo)/((hi:ℝ)-lo) :=
    div_nonneg (sub_nonneg.2 ((le_div_iff₀ hL).2 (by linarith))) hd.le
  have hB : (((s.1:ℝ)+1)/L-lo)/((hi:ℝ)-lo) ≤ 1 := by
    rw [div_le_one hd]; exact sub_le_sub_right ((div_le_iff₀ hL).2 (by linarith)) _
  have hsub : Ioo (((s.1:ℝ)/L-lo)/((hi:ℝ)-lo)) ((((s.1:ℝ)+1)/L-lo)/((hi:ℝ)-lo)) ⊆ side P lo hi s := by
    rintro t ⟨a1, a2⟩
    have b1 : (s.1:ℝ) < L * (lo + ((hi:ℝ)-lo)*t) := by
      rw [div_lt_iff₀ hd, sub_lt_iff_lt_add, div_lt_iff₀ hL] at a1; linarith
    have b2 : L * (lo + ((hi:ℝ)-lo)*t) < s.1+1 := by
      rw [lt_div_iff₀ hd, lt_sub_iff_add_lt, lt_div_iff₀ hL] at a2; linarith
    refine ⟨⟨hA.trans_lt a1, a2.trans_le hB⟩, ⟨b1.le, b2⟩, fun hs => ?_⟩
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
    have h4 : L = l := by rw [hLdef]; unfold spotLen; rw [hl]
    have h5 : ((s.1:ℝ)+1) ≤ L := by rw [h4]; exact_mod_cast h3 l hl
    nlinarith
  have hS : seedLaw (Ioo (((s.1:ℝ)/L-lo)/((hi:ℝ)-lo)) ((((s.1:ℝ)+1)/L-lo)/((hi:ℝ)-lo))) =
      ENNReal.ofReal (1 / (L * ((hi:ℝ)-lo))) := by
    rw [seedLaw, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 fun t ht => ?_, Real.volume_Ioo]
    swap
    · exact ⟨(hA.trans_lt ht.1).le, ht.2.trans_le hB⟩
    congr 1
    field_simp
    ring
  rw [← hS]
  exact measure_mono hsub

end CriticalFK.P1752
