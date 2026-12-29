import CriticalFK.P1921Rings
import CriticalFK.P1598Prod

/-! P1921: the weights of all steps, sorted: words of the sweeps, children of the jumps, slices of the rings. And the last
disks, sorted by the terminals. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Weight of the runs of a slice. -/
def gj (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (j : Fin c.key.schema.chunks) : ℝ≥0∞ :=
  geo (actualChunkRuns x P c.key.requests m j)

/-- What an entered step pays besides its ring. -/
def entW (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (t : ℕ) : ℝ≥0∞ :=
  if t ∈ entered c x a then ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (stepAt c x a t).1.child) else 1

/-- Weight of one step in the code. -/
def stW (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (t : ℕ) : ℝ≥0∞ :=
  mark (stepAt c x a t) * if t ∈ entered c x a then 1 else atom (stepAt c x a t)

theorem half_eq : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

namespace St
variable (G : St c P m x)
include G

/-- An entered step: its child and its slices. -/
theorem jump_weight {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (h : t ∈ entered c x a) :
    stW c x a t = entW c x a t * ∏ j ∈ ringAt c x P m a t, gj c x P m j := by
  unfold stW entW
  rw [ite_eq_left h, ite_eq_left h, mul_one]
  obtain ⟨i, r, hi, hj, rfl, rfl⟩ := (G.entered_iff ha).1 h
  obtain ⟨e, -, he, -⟩ := G.jump_data hi hj
  rw [stepAt_eq he, codeItem]
  unfold mark
  dsimp only
  by_cases hc : r.isChunk = true
  · obtain ⟨j, hj1, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hc
    have hmem : j ∈ ringAt c x P m r.address (pc c x P m i r).first :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj2]; exact hj, by rw [hj2], by rw [hj1]⟩
    obtain ⟨f, s, runs, h3, h4, T⟩ := G.face_tiles hmem
    rw [he] at h3; cases h3
    have h5 := T.prod G.real S13.geometricRunMass
    unfold gj geo
    rw [h5, geom_prod, h4]
    obtain ⟨z, -, -, hz, -⟩ := P872.step_data (P1118.caller_of_trace he).choose_spec he
    have h6 : 0 < runs.length := by
      obtain ⟨d, hd⟩ := P1118.caller_of_trace he
      obtain ⟨z, -, hv, -⟩ := step_data hd he
      have h1 := hv.2.2.2.1
      rw [h4] at h1
      exact (Option.ite_none_right_eq_some.mp h1).1.1
    have hc := P75.cStar_pos
    have hf := (P1598.f_pos runs.sum).le
    simp only [S08.markedWeight, ite_eq_left h6, F14.Step.child]
    rw [half_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk]
    obtain ⟨f, s, j, h3, h4, -, h5⟩ := bridge_kind (G.adm.valid i _ hi)
    change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = _ at h5
    change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = _ at he
    rw [he] at h5; cases h5
    rw [Finset.prod_eq_one, mul_one, h4]
    · rfl
    · intro j' hj'
      obtain ⟨f, s', runs, h3', h4', -⟩ := G.face_tiles hj'
      change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = _ at h3'
      rw [he] at h3'; cases h3'
      rw [h4] at h4'; cases h4'

theorem sweep_prod (i : Fin c.key.schema.sweeps) :
    ∏ p ∈ Pl c x P m, (if InSweep c x P m p.1 p.2 i then P1598.mk (stepAt c x p.1 p.2) else 1) = ((sweepItems c x P m i).map P1598.mk).prod := by
  obtain ⟨h1, h2, h3, h4⟩ := G.sweep_data i
  set l := (sw c x P m i).first
  set r := (sw c x P m i).last
  set a := (sR c i).address with ha
  have e2 : (sweepItems c x P m i).map P1598.mk = (List.range (r - l)).map fun u => P1598.mk (stepAt c x a (l + u)) := by
    refine List.ext_getElem? fun u => ?_
    by_cases hu : u < r - l
    · have hin : InSweep c x P m a (l + u) i := ⟨rfl, Nat.le_add_right _ _, by omega⟩
      have h5 := G.sweep_item hin
      rw [show l + u - (sw c x P m i).first = u from by omega] at h5
      rw [List.getElem?_map, h5, List.getElem?_map, List.getElem?_range hu]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [e2, range_prod, ← Finset.prod_filter]
  refine (Finset.prod_nbij' (fun u => (⟨a, l + u⟩ : Σ _ : S12.Address, ℕ)) (fun p => p.2 - l) ?_ ?_ ?_ ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_range] at hu
    exact Finset.mem_filter.2 ⟨mem_Pl.2 ⟨h4, by change l + u < stopStep c x P m a; omega⟩, rfl, Nat.le_add_right _ _, by change l + u < r; omega⟩
  · rintro ⟨b, t⟩ hp
    obtain ⟨-, -, h5, h6⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_range]
    change l ≤ t at h5; change t < r at h6
    change t - l < _; omega
  · intro u _; exact Nat.add_sub_cancel_left _ _
  · rintro ⟨b, t⟩ hp
    obtain ⟨-, h7, h5, h6⟩ := Finset.mem_filter.1 hp
    change l ≤ t at h5; change (sR c i).address = b at h7
    simp only [Nat.add_sub_cancel' h5, ha, h7]
  · intro u _; rfl

theorem jump_slices (F : Fin c.key.schema.chunks → ℝ≥0∞) :
    ∏ p ∈ (Pl c x P m).filter (Ent c x), ∏ j ∈ ringAt c x P m p.1 p.2, F j =
      ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), F j := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := (Pl c x P m).filter (Ent c x))
    (g := fun j => (⟨(cR c j).address, (sl c x P m j).first⟩ : Σ _ : S12.Address, ℕ))]
  · refine Finset.prod_congr rfl fun p _ => Finset.prod_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    obtain ⟨a, t⟩ := p
    simp only [ringAt, Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.injEq, heq_eq_eq]
  · intro j hj
    have hj := (Finset.mem_filter.1 hj).2
    obtain ⟨e, -, -, h1, h2, h3⟩ := G.jump_data (c_spec j).1 hj
    refine Finset.mem_filter.2 ⟨mem_Pl.2 ⟨h3, ?_⟩, G.jump_entered ⟨cI c j, cR c j, (c_spec j).1, hj, rfl, rfl⟩⟩
    change (pc c x P m (cI c j) (cR c j)).first < stopStep c x P m (cR c j).address
    omega

/-- **All steps.** -/
theorem all_steps : ∏ a ∈ (callers c).toFinset, ∏ t ∈ Finset.range (stopStep c x P m a), stW c x a t =
    (∏ a ∈ (callers c).toFinset, ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t) *
      (∏ i : Fin c.key.schema.sweeps, ((sweepItems c x P m i).map P1598.mk).prod) *
      ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), gj c x P m j := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  change ∏ p ∈ Pl c x P m, stW c x p.1 p.2 = (∏ p ∈ Pl c x P m, entW c x p.1 p.2) * _ * _
  rw [← G.jump_slices, Finset.prod_filter, ← Finset.prod_congr rfl fun i _ => G.sweep_prod i, Finset.prod_comm,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨a, t⟩ hp => ?_
  obtain ⟨ha, ht⟩ := mem_Pl.1 hp
  dsimp only at ha ht ⊢
  rcases G.covered ha ht with ⟨i, hi⟩ | h
  · have hn := G.not_entered hi
    have hn' : ¬ Ent c x ⟨a, t⟩ := hn
    rw [ite_eq_right hn', mul_one, entW, ite_eq_right hn, one_mul,
      Finset.prod_eq_single i (fun j _ hj => ite_eq_right fun h => hj (G.sweep_unique h hi)) (by simp), ite_eq_left hi, stW,
      ite_eq_right hn]
    rfl
  · have h' : Ent c x ⟨a, t⟩ := h
    rw [ite_eq_left h', Finset.prod_eq_one (fun i _ => ite_eq_right fun hi => G.not_entered hi h), mul_one]
    exact G.jump_weight ha h

/-- Every caller has one terminal. -/
theorem all_disks : ∏ a ∈ (callers c).toFinset, diskMass (restOf c x P m a) =
    ∏ q ∈ Finset.range (rq c).length, if retainedTerminal c.key.requests q = true then diskMass (termDisk c x P m q) else 1 := by
  have hT : ∀ {q : ℕ}, retainedTerminal c.key.requests q = true → ∃ a t, (rq c)[q]? = some (.terminal a t) := by
    intro q h1
    unfold retainedTerminal at h1
    split at h1
    · rename_i a t h2; exact ⟨a, t, h2⟩
    · cases h1
  rw [← Finset.prod_filter]
  refine (Finset.prod_bij (fun q _ => (((rq c)[q]?).map (·.address)).getD []) ?_ ?_ ?_ ?_).symm
  · intro q hq
    obtain ⟨a, t, h⟩ := hT (Finset.mem_filter.1 hq).2
    rw [h]
    exact List.mem_toFinset.2 (G.rest_terminal h).1
  · intro q hq q' hq' he
    obtain ⟨a, t, h⟩ := hT (Finset.mem_filter.1 hq).2
    obtain ⟨a', t', h'⟩ := hT (Finset.mem_filter.1 hq').2
    rw [h, h'] at he
    have he : a = a' := he
    subst he
    by_contra hne
    have := G.adm.separate _ _ _ _ h h' hne
    unfold MosaicPiece.Separate at this
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
    exact this rfl
  · intro a ha
    obtain ⟨j, t, hj⟩ := G.term (List.mem_toFinset.1 ha)
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1, by unfold retainedTerminal; rw [hj]⟩, by rw [hj]; rfl⟩
  · intro q hq
    obtain ⟨a, t, h⟩ := hT (Finset.mem_filter.1 hq).2
    rw [h]
    exact congrArg diskMass (G.rest_terminal h).2.1.symm

/-- The code of one caller, as a product. -/
theorem caller_mass {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (p q : Bool) :
    callerMass (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q) * ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t =
      P1751.frameMass (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q) *
        (∏ t ∈ Finset.range (stopStep c x P m a), stW c x a t) * diskMass (restOf c x P m a) := by
  have h1 : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q).steps = (List.range (stopStep c x P m a)).map (stepAt c x a) := by
    refine List.ext_getElem? fun l => ?_
    rw [code_steps hd]
    split_ifs with hl
    · obtain ⟨e, h2⟩ := G.step_get ha hl
      rw [List.getElem?_map, List.getElem?_range hl, Option.map_some, stepAt_eq h2, h2]; rfl
    · rw [List.getElem?_eq_none]; simp; omega
  have h2 : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q).rest = restOf c x P m a := by
    unfold restOf; rw [hd]; rfl
  have h3 : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q).entered = entered c x a := rfl
  have key : ∀ (g : Item × ℕ → ℝ≥0∞) (n : ℕ), ((((List.range n).map (stepAt c x a)).zipIdx).map g).prod =
      ∏ t ∈ Finset.range n, g (stepAt c x a t, t) := by
    intro g n
    rw [← range_prod]
    congr 1
    refine List.ext_getElem? fun l => ?_
    by_cases hl : l < n
    · simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hl, Option.map_some, Nat.zero_add]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  unfold callerMass P1751.frameMass
  rw [h1, h2, h3, key, key]
  have e1 : ∏ t ∈ Finset.range (stopStep c x P m a), (if (stepAt c x a t, t).2 ∈ entered c x a then
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (stepAt c x a t, t).1.1.child) else 1) =
      ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t := rfl
  have e2 : ∏ t ∈ Finset.range (stopStep c x P m a), (ENNReal.ofReal (S08.markedWeight (stepAt c x a t, t).1.1) *
      if (stepAt c x a t, t).2 ∈ entered c x a then 1 else S13.terminalAtomMass (some (stepAt c x a t, t).1.1.child) (stepAt c x a t, t).1.2) =
      ∏ t ∈ Finset.range (stopStep c x P m a), stW c x a t := rfl
  rw [e1, e2]
  unfold diskMass
  ring

end St
end CriticalFK.P1921
