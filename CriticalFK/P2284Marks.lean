import CriticalFK.P2284Shape
import CriticalFK.P2030Defs

/-! P2284, part 2: the new marks. `seedsTo q N c w`: the marks on the clocks of q, times c, read in the band (0,N); the other seeds stay. They are images under affine maps with slope ≠ 0 in finitely many coordinates, so they
keep a density (`seeds_keep`). N is read from the new list (`topOf`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2284
open I01 P1995 P2067
open P2030 (Keeps)
open P2068 (onMarks glue cubeLaw glue_measurable glue_law affine_null)

theorem keeps_affine (K : Finset ℕ) (α β : ℕ → ℝ) (hα : ∀ k, α k ≠ 0) :
    Keeps fun w key => if key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K then α key.2.2 * w key + β key.2.2 else w key := by
  set f : Seeds → Seeds := fun w key => if key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K then α key.2.2 * w key + β key.2.2 else w key with hf
  have mf : Measurable f := measurable_pi_iff.2 fun key => by
    simp only [hf]; split_ifs <;> fun_prop
  refine ⟨mf,fun N hN h0 => ?_⟩
  have e : ∀ v w, f (glue K v w) = glue K (fun k => α k * v k + β k) w := fun v w => by
    funext ⟨n,l,k⟩
    simp only [hf, glue]
    split_ifs with h <;> rfl
  have cube : MeasurableSet {w | ∀ key, f w key ∈ Ioo (0 : ℝ) 1} := by
    have : {w | ∀ key, f w key ∈ Ioo (0 : ℝ) 1} = ⋂ key, (fun w => f w key) ⁻¹' Ioo 0 1 := by ext w; simp
    rw [this]; exact .iInter fun key => ((measurable_pi_apply key).comp mf) measurableSet_Ioo
  have mB : MeasurableSet {w | (∀ key, f w key ∈ Ioo (0 : ℝ) 1) ∧ f w ∈ N} := cube.inter (mf hN)
  have mG : Measurable fun p : Seeds × (K → ℝ) => glue K p.2 p.1 := (glue_measurable K).comp measurable_swap
  have law : (seedsLaw.prod (cubeLaw K)).map (fun p => glue K p.2 p.1) = seedsLaw := by
    have h := glue_law K
    rw [← Measure.prod_swap (μ := seedsLaw) (ν := cubeLaw K), Measure.map_map (glue_measurable K) measurable_swap] at h
    exact h
  have h1 : ∀ᵐ p ∂seedsLaw.prod (cubeLaw K), glue K p.2 p.1 ∉ N :=
    ae_of_ae_map (p := fun s => s ∉ N) mG.aemeasurable (by rw [law]; exact measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 : ∀ᵐ p ∂seedsLaw.prod (cubeLaw K), glue K p.2 p.1 ∉ {w | (∀ key, f w key ∈ Ioo (0 : ℝ) 1) ∧ f w ∈ N} := by
    refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null (mG mB)).2 ?_)
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with w hw
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [affine_null K (measure_eq_zero_iff_ae_notMem.2 hw) (fun k => α k) (fun k => β k) fun k => hα k] with v hv
    rintro ⟨g1,g2⟩
    rw [e] at g1 g2
    refine hv (fun k => ?_) g2
    have := g1 (4,[],k)
    simpa [glue] using this
  have h3 : seedsLaw {w | (∀ key, f w key ∈ Ioo (0 : ℝ) 1) ∧ f w ∈ N} = 0 := by
    have := measure_eq_zero_iff_ae_notMem.2 h2
    rw [← law, Measure.map_apply mG mB]; exact this
  exact (measure_eq_zero_iff_ae_notMem.1 h3).mono fun w hw h g => hw ⟨h,g⟩

/-- The mark number k cuts a clock of q in the band p. -/
def BandAt (q : MosaicRequests) (k : ℕ) (p : ℚ × ℚ) : Prop := p.1 < p.2 ∧ ∃ r ∈ q, onClock r = true ∧ MosaicTime.mark p.1 p.2 k ∈ r.times

theorem bands_finite (q : MosaicRequests) : {k | ∃ p, BandAt q k p}.Finite := by
  have h : ∀ t : MosaicTime, {k | ∃ lo hi, MosaicTime.mark lo hi k = t}.Finite := fun t => by
    refine Set.Subsingleton.finite ?_
    rintro k ⟨lo,hi,h⟩ k' ⟨lo',hi',h'⟩
    have := h.trans h'.symm
    injection this
  refine (q.finite_toSet.biUnion fun r _ => r.times.finite_toSet.biUnion fun t _ => h t).subset ?_
  rintro k ⟨p,-,r,hr,-,hk⟩
  exact mem_iUnion₂.2 ⟨r,hr,mem_iUnion₂.2 ⟨_,hk,_,_,rfl⟩⟩

def bandOf (q : MosaicRequests) (k : ℕ) : ℚ × ℚ := if h : ∃ p, BandAt q k p then h.choose else (0,1)

theorem bandOf_lt (q : MosaicRequests) (k : ℕ) : (bandOf q k).1 < (bandOf q k).2 := by
  unfold bandOf; split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

def seedsTo (q : MosaicRequests) (N : ℕ) (c : ℝ) : Seeds → Seeds := fun w key =>
  if key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ (bands_finite q).toFinset then
    c * ((bandOf q key.2.2).2 - (bandOf q key.2.2).1) / N * w key + c * (bandOf q key.2.2).1 / N else w key

theorem seeds_keep (q : MosaicRequests) {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) : Keeps (seedsTo q N c) :=
  keeps_affine _ (fun k => c * ((bandOf q k).2 - (bandOf q k).1) / N) (fun k => c * (bandOf q k).1 / N) fun k => by
    have h1 : ((bandOf q k).1 : ℝ) < (bandOf q k).2 := by exact_mod_cast bandOf_lt q k
    have h2 : (0 : ℝ) < N := by exact_mod_cast hN
    exact (div_pos (mul_pos hc (sub_pos.2 h1)) h2).ne'

/-- The top of the new bands, read from the code of the new list. -/
def topOf (q : MosaicRequests) (h' : ℕ) : ℕ := if h : ∃ N, h' = Encodable.encode (listTo (N + 1) q) then h.choose + 1 else 1

theorem topOf_pos (q : MosaicRequests) (h' : ℕ) : 0 < topOf q h' := by unfold topOf; split_ifs <;> omega

theorem topOf_list (q : MosaicRequests) (N : ℕ) : listTo (topOf q (Encodable.encode (listTo (N + 1) q))) q = listTo (N + 1) q := by
  have h : ∃ M, Encodable.encode (listTo (N + 1) q) = Encodable.encode (listTo (M + 1) q) := ⟨N,rfl⟩
  unfold topOf
  rw [dite_eq_left h]
  exact (Encodable.encode_injective h.choose_spec).symm

/-- A mark on a clock shows the top. -/
theorem top_eq {q : MosaicRequests} {M N : ℕ} (h : listTo M q = listTo N q) {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = true) {lo hi k} (hm : MosaicTime.mark lo hi k ∈ r.times) : M = N := by
  have e : requestTo M r = requestTo N r := List.map_inj_left.1 h r hr
  have h1 : MosaicTime.mark 0 M k ∈ (requestTo N r).times := by
    rw [← e, to_times, ite_eq_left hc]; exact List.mem_map.2 ⟨_,hm,rfl⟩
  rw [to_times, ite_eq_left hc] at h1
  obtain ⟨t,-,ht⟩ := List.mem_map.1 h1
  have := (mark_to ht).2.1
  exact_mod_cast this

section Marks
variable {q : MosaicRequests} {u : MosaicMarks} {N : ℕ} {c : ℝ}

theorem band_unique (hs : marksHaveShape q u) {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = true) {lo hi : ℚ} {k : ℕ} (hm : MosaicTime.mark lo hi k ∈ r.times) (hlt : lo < hi) :
    k ∈ (bands_finite q).toFinset ∧ bandOf q k = (lo,hi) := by
  have h : ∃ p, BandAt q k p := ⟨(lo,hi),hlt,r,hr,hc,hm⟩
  refine ⟨(bands_finite q).mem_toFinset.2 h,?_⟩
  unfold bandOf
  rw [dite_eq_left h]
  obtain ⟨-,s,hs',-,hm'⟩ := h.choose_spec
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hs'
  obtain ⟨e1,e2,-⟩ := hs.2.2 i j r s hi hj _ _ _ _ k hm hm'
  exact (Prod.ext e1 e2).symm

/-- The new time of a mark on a clock. -/
theorem clock_time (hs : marksHaveShape q u) (hN : 0 < N) {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = true) {lo hi : ℚ} {k : ℕ} (hm : MosaicTime.mark lo hi k ∈ r.times) (hlt : lo < hi) (l : List ℕ) :
    mosaicTime (seedsTo q N c u.1,l) (.mark 0 N k) = c * mosaicTime u (.mark lo hi k) := by
  obtain ⟨h1,h2⟩ := band_unique hs hr hc hm hlt
  have h3 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [mosaicTime, seedsTo, h1, and_self, ite_true, h2]
  push_cast
  field_simp
  ring

/-- A mark on a ring stays. -/
theorem ring_seed (hs : marksHaveShape q u) {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = false) {lo hi : ℚ} {k : ℕ} (hm : MosaicTime.mark lo hi k ∈ r.times) :
    seedsTo q N c u.1 (4,[],k) = u.1 (4,[],k) := by
  have h : k ∉ (bands_finite q).toFinset := fun h => by
    obtain ⟨p,-,s,hs',hc',hm'⟩ := (bands_finite q).mem_toFinset.1 h
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hs'
    have e := congrArg Prod.fst (hs.2.2 i j r s hi hj _ _ _ _ k hm hm').2.2
    cases r <;> cases s <;> simp_all [onClock, markAxis, MosaicRequest.times]
  simp only [seedsTo, h, and_false, ite_false]

/-- The new marks stay in the cube. -/
theorem seeds_cube (hs : marksHaveShape q u) (hN : 0 < N) (hu : ∀ key, u.1 key ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ q, onClock r = true → ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → 0 < c * mosaicTime u (.mark lo hi k) ∧ c * mosaicTime u (.mark lo hi k) < N) (key : SeedKey) :
    seedsTo q N c u.1 key ∈ Ioo (0 : ℝ) 1 := by
  by_cases h : key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ (bands_finite q).toFinset
  · obtain ⟨n,l,k⟩ := key
    obtain ⟨rfl,rfl,hk⟩ := h
    obtain ⟨p,h1,r,hr,hc,hm⟩ := (bands_finite q).mem_toFinset.1 hk
    obtain ⟨h2,h3⟩ := hpos r hr hc _ _ _ hm
    have e := clock_time (c := c) hs hN hr hc hm h1 []
    rw [← e] at h2 h3
    have h4 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [mosaicTime] at h2 h3
    push_cast at h2 h3
    rw [zero_add, sub_zero] at h2 h3
    exact ⟨pos_of_mul_pos_right h2 h4.le,by nlinarith⟩
  · unfold seedsTo; rw [ite_eq_right h]; exact hu key

end Marks

/-- Almost all marks lie inside of the cube. -/
theorem cube_ae : ∀ᵐ u ∂mosaicMarkLaw, ∀ key, u.1 key ∈ Ioo (0 : ℝ) 1 := by
  refine P2068.marks_ae.2 fun l => ae_all_iff.2 fun key => ?_
  have h0 : ∀ᵐ s ∂seedLaw, s ∈ Ioo (0 : ℝ) 1 := by
    unfold seedLaw
    rw [← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have mp : seedsLaw.map (fun s : Seeds => s key) = seedLaw := Measure.infinitePi_map_eval _ _
  rw [← mp] at h0
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h0

end CriticalFK.P2284
#print axioms CriticalFK.P2284.seeds_keep
