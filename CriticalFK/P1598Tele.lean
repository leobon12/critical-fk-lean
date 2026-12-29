import CriticalFK.P1598Slice

/-! P1598: the ratio of the partition functions along one caller: bounded over each recorded piece, a bounded growth
at every forgotten step. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

theorem telescope {ι : Type*} [Fintype ι] (σ r : ℕ → ℝ) (lo hi : ι → ℕ) {C : ℝ} (hC : 1 ≤ C) (hσ : ∀ t, 0 < σ t) (hr : ∀ t, 0 ≤ r t)
    (hlt : ∀ i, lo i < hi i) (hj : ∀ i, σ (hi i) ≤ C * σ (lo i)) (hsep : ∀ i j, ¬ (lo j < lo i ∧ lo i < hi j))
    (hone : ∀ i t, lo i ≤ t → t < hi i → r t = 1) (L : ℕ)
    (hfree : ∀ t < L, (∀ i, ¬ (lo i ≤ t ∧ t < hi i)) → σ (t+1) ≤ r t * σ t) :
    ∀ T ≤ L, (∀ i, ¬ (lo i < T ∧ T < hi i)) →
      σ T ≤ C ^ (Finset.univ.filter fun i => hi i ≤ T).card * (∏ t ∈ Finset.range T, r t) * σ 0 := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro hT hin
    rcases Nat.eq_zero_or_pos T with rfl | h0
    · simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      exact le_mul_of_one_le_left (hσ 0).le (one_le_pow₀ hC)
    · by_cases hcov : ∃ i, lo i ≤ T-1 ∧ T-1 < hi i
      · obtain ⟨i, h1, h2⟩ := hcov
        have hiT : hi i = T := by have := hin i; omega
        have h3 := ih (lo i) (by omega) (by omega) (fun j => hsep i j)
        have h4 : (∏ t ∈ Finset.range T, r t) = ∏ t ∈ Finset.range (lo i), r t := by
          rw [← Finset.prod_range_mul_prod_Ico r (show lo i ≤ T by omega)]
          rw [Finset.prod_eq_one (s := Finset.Ico (lo i) T), mul_one]
          intro t ht
          have := Finset.mem_Ico.1 ht
          exact hone i t this.1 (by omega)
        have h5 : (Finset.univ.filter fun j => hi j ≤ lo i).card + 1 ≤ (Finset.univ.filter fun j => hi j ≤ T).card := by
          rw [← Finset.card_insert_of_notMem (a := i) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := hlt i; omega)]
          refine Finset.card_le_card fun j hj => ?_
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with rfl | hj <;> omega
        have h6 : 0 ≤ ∏ t ∈ Finset.range (lo i), r t := Finset.prod_nonneg fun t _ => hr t
        have h7 := (hσ 0).le
        rw [h4]
        calc σ T = σ (hi i) := by rw [hiT]
          _ ≤ C * σ (lo i) := hj i
          _ ≤ C * (C ^ (Finset.univ.filter fun j => hi j ≤ lo i).card * (∏ t ∈ Finset.range (lo i), r t) * σ 0) := by gcongr
          _ = C ^ ((Finset.univ.filter fun j => hi j ≤ lo i).card + 1) * (∏ t ∈ Finset.range (lo i), r t) * σ 0 := by ring
          _ ≤ _ := by gcongr
      · have h1 := hfree (T-1) (by omega) (fun i h => hcov ⟨i, h⟩)
        have h2 := ih (T-1) (by omega) (by omega) (fun i h => hcov ⟨i, by omega, h.2⟩)
        rw [Nat.sub_add_cancel h0] at h1
        have h4 : (∏ t ∈ Finset.range T, r t) = (∏ t ∈ Finset.range (T-1), r t) * r (T-1) := by
          rw [← Finset.prod_range_succ, Nat.sub_add_cancel h0]
        have h5 : (Finset.univ.filter fun j => hi j ≤ T-1).card ≤ (Finset.univ.filter fun j => hi j ≤ T).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have h6 : 0 ≤ ∏ t ∈ Finset.range (T-1), r t := Finset.prod_nonneg fun t _ => hr t
        have h7 := (hσ 0).le
        have h8 := hr (T-1)
        rw [h4]
        calc σ T ≤ r (T-1) * σ (T-1) := h1
          _ ≤ r (T-1) * (C ^ (Finset.univ.filter fun j => hi j ≤ T-1).card * (∏ t ∈ Finset.range (T-1), r t) * σ 0) := by gcongr
          _ = C ^ (Finset.univ.filter fun j => hi j ≤ T-1).card * ((∏ t ∈ Finset.range (T-1), r t) * r (T-1)) * σ 0 := by ring
          _ ≤ _ := by gcongr

variable {c : FiniteChartCode} {x : PalmSample} {K P : ℝ} {m : MosaicMarks}

/-- A piece which takes steps. -/
def Runs (r : MosaicRequest) : Prop := r.isSweep = true ∨ r.isJump = true

namespace Good
variable (G : Good c K P m x)
include G

theorem states {i r} (hi : (rq c)[i]? = some r) (hr : Runs r) :
    (pc c x P m i r).before = mosaicState x r.address (pc c x P m i r).first ∧
    (pc c x P m i r).after = mosaicState x r.address (pc c x P m i r).last := by
  by_cases hj : r.isJump = true
  · obtain ⟨e, h1, h2, h3, -⟩ := G.jump_data hi hj
    have hne : (pc c x P m i r).events ≠ [] := by rw [h1]; simp
    refine ⟨jump_before hj hne, ?_⟩
    obtain ⟨d, hd⟩ := P1118.caller_of_trace h2
    obtain ⟨z, -, -, -, -, hz⟩ := P872.step_data hd h2
    rw [h3, hz]
    have key : ∀ e, (pc c x P m i r).events = [e] → (pc c x P m i r).after = some e.after := by
      cases r <;> simp [MosaicRequest.isJump] at hj <;> simp only [pc, readMosaicPiece, MosaicRequest.address] <;> intro e he <;>
        split at he <;> simp_all
    exact key e h1
  · have hs : r.isSweep = true := hr.resolve_right hj
    cases r <;> simp [MosaicRequest.isSweep] at hs
    exact ⟨rfl, rfl⟩

theorem run_lt {i r} (hi : (rq c)[i]? = some r) (hr : Runs r) : (pc c x P m i r).first < (pc c x P m i r).last ∧
    (pc c x P m i r).last ≤ stopStep c x P m r.address := by
  have h2 := last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  rw [pc_request] at h2
  refine ⟨?_, h2⟩
  rcases hr with h | h
  · exact (sweep_facts G.real.1 (pc_mem hi) (by rw [pc_request]; exact h)).1
  · obtain ⟨e, -, -, h3, -⟩ := G.jump_data hi h; omega

theorem run_tube {i r} (hi : (rq c)[i]? = some r) (hr : Runs r) :
    (P / K ≤ (perim x r.address (pc c x P m i r).first : ℝ) ∧ (perim x r.address (pc c x P m i r).first : ℝ) ≤ K * P) ∧
    (P / K ≤ (perim x r.address (pc c x P m i r).last : ℝ) ∧ (perim x r.address (pc c x P m i r).last : ℝ) ≤ K * P) := by
  obtain ⟨h1, h2⟩ := G.states hi hr
  obtain ⟨-, h3, h4, -⟩ := G.real.1.2.1 _ (pc_mem hi)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h3
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h4
  rw [perim_eq (h1.symm.trans hz), perim_eq (h2.symm.trans hw)]
  have key : ∀ n ∈ pieceSizes (pc c x P m i r), P / K ≤ (n:ℝ) ∧ (n:ℝ) ≤ K * P := fun n hn =>
    G.tube.1 n (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, pc_mem hi, hn⟩)))
  unfold pieceSizes at key
  constructor
  · exact key _ (List.mem_append_left _ (by rw [hz, hw]; simp))
  · exact key _ (List.mem_append_left _ (by rw [hz, hw]; simp))

theorem run_sep {i j r r'} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some r') (hr : Runs r) (hr' : Runs r')
    (ha : r.address = r'.address) :
    (pc c x P m i r).last ≤ (pc c x P m j r').first ∨ (pc c x P m j r').last ≤ (pc c x P m i r).first ∨
      (pc c x P m i r).first = (pc c x P m j r').first := by
  by_cases hij : i = j
  · subst hij
    rw [hi] at hj; cases hj
    exact .inr (.inr rfl)
  have h : (pc c x P m i r).Separate (pc c x P m j r') := G.adm.separate _ _ _ _ hi hj hij
  unfold MosaicPiece.Separate at h
  rw [pc_request, pc_request] at h
  unfold Runs at hr hr'
  cases r <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hr <;>
  cases r' <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hr' <;>
  · have h1 := h ha
    rcases h1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1.2.2.1)

/-- Growth of the potential at the step t. -/
def grow (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h : ℕ → ℝ) (a : S12.Address) (t : ℕ) : ℝ :=
  if (∃ i, InSweep c x P m a t i) ∨ AtJump c x P m a t then 1 else
    if t ∈ entered c x a then h (nx (perim x a t) (stepAt c x a t)) / h (perim x a t) else
      (6/5) ^ ((stepAt c x a t).1.child + 2)

end Good

theorem run_iff (G : Good c K P m x) {a : S12.Address} {t : ℕ} : ((∃ i, InSweep c x P m a t i) ∨ AtJump c x P m a t) ↔
    ∃ i r, (rq c)[i]? = some r ∧ Runs r ∧ r.address = a ∧ (pc c x P m i r).first ≤ t ∧ t < (pc c x P m i r).last := by
  constructor
  · rintro (⟨i, h1, h2, h3⟩ | ⟨i, r, h1, h2, h3, h4⟩)
    · exact ⟨_, _, (s_spec i).1, .inl (s_spec i).2.1, h1, h2, h3⟩
    · obtain ⟨e, -, -, h5, -⟩ := G.jump_data h1 h2
      exact ⟨i, r, h1, .inr h2, h3, h4.le, by omega⟩
  · rintro ⟨i, r, h1, h2 | h2, h3, h4, h5⟩
    · left
      have e1 := P865.sweep_value (x := x) (P := P) (m := m) h1 h2
      have hj : sweepRank (rq c) i < c.key.schema.sweeps := by
        rw [← sweep_number c x P m]
        exact (List.getElem?_eq_some_iff.1 e1).1
      have e3 : sw c x P m ⟨_, hj⟩ = pc c x P m i r := Option.some.inj ((sw_get (x := x) (P := P) (m := m) ⟨_, hj⟩).symm.trans e1)
      refine ⟨⟨_, hj⟩, ?_, by rw [e3]; exact ⟨h4, h5⟩⟩
      rw [← sw_request (x := x) (P := P) (m := m), e3, pc_request]; exact h3
    · right
      obtain ⟨e, -, -, h6, -⟩ := G.jump_data h1 h2
      exact ⟨i, r, h1, h2, h3, by omega⟩

/-- **The ratio of the potentials along a caller.** -/
theorem potential_growth {h : ℕ → ℝ} {C₃ : ℝ} (hC : 1 ≤ C₃) (h0 : ∀ p, 0 < h p) (hstep : ∀ p n, h p ≤ (6/5 : ℝ) ^ n * h (p + n))
    (htube : ∀ p q : ℕ, P / K ≤ (p:ℝ) → (p:ℝ) ≤ K * P → P / K ≤ (q:ℝ) → (q:ℝ) ≤ K * P → h q ≤ C₃ * h p)
    (G : Good c K P m x) {a : S12.Address} (ha : a ∈ callers c) :
    h (perim x a (stopStep c x P m a)) ≤ C₃ ^ (rq c).length * (∏ t ∈ Finset.range (stopStep c x P m a), Good.grow c x P m h a t) *
      h (perim x a 0) := by
  let ι := {i : Fin (rq c).length // Runs (rq c)[i] ∧ (rq c)[i].address = a}
  have hg : ∀ i : ι, (rq c)[i.1.val]? = some (rq c)[i.1] := fun i => List.getElem?_eq_getElem i.1.isLt
  have hgrow : ∀ t, 0 ≤ Good.grow c x P m h a t := by
    intro t
    unfold Good.grow
    split_ifs
    · exact zero_le_one
    · exact (div_pos (h0 _) (h0 _)).le
    · positivity
  have key := telescope (ι := ι) (fun t => h (perim x a t)) (Good.grow c x P m h a)
    (fun i => (pc c x P m i.1 (rq c)[i.1]).first) (fun i => (pc c x P m i.1 (rq c)[i.1]).last) hC (fun t => h0 _) hgrow
    (fun i => (G.run_lt (hg i) i.2.1).1)
    (fun i => by
      have h1 := G.run_tube (hg i) i.2.1
      rw [i.2.2] at h1
      exact htube _ _ h1.1.1 h1.1.2 h1.2.1 h1.2.2)
    (fun i j => by
      have h1 := G.run_sep (hg i) (hg j) i.2.1 j.2.1 (i.2.2.trans j.2.2.symm)
      have h2 := (G.run_lt (hg i) i.2.1).1
      omega)
    (fun i t h1 h2 => by
      unfold Good.grow
      rw [ite_eq_left ((run_iff G).2 ⟨_, _, hg i, i.2.1, i.2.2, h1, h2⟩)])
    (stopStep c x P m a)
    (fun t ht hno => by
      have hn : ¬ ((∃ i, InSweep c x P m a t i) ∨ AtJump c x P m a t) := by
        intro h
        obtain ⟨i, r, h1, h2, h3, h4⟩ := (run_iff G).1 h
        have hi := (List.getElem?_eq_some_iff.1 h1).1
        have hr : (rq c)[i] = r := (List.getElem?_eq_some_iff.1 h1).2
        exact hno ⟨⟨i, hi⟩, by simp only [Fin.getElem_fin, hr]; exact ⟨h2, h3⟩⟩ (by simp only [Fin.getElem_fin, hr]; exact h4)
      have hl := lt_of_lt_of_le ht (G.stop_le a)
      have he := List.getElem?_eq_getElem hl
      unfold Good.grow
      rw [ite_eq_right hn]
      split_ifs with hE
      · rw [stepAt_eq he, div_mul_cancel₀ _ (h0 _).ne']
        exact le_of_eq (congrArg h (trace_step he _).2.1)
      · have hb := (G.forgotten ha ht (fun i hi => hn (.inl ⟨i, hi⟩)) (fun h => hn (.inr h)) hE).1
        rw [stepAt_eq he] at hb ⊢
        obtain ⟨sd, j, hs⟩ := hb
        have h1 := trace_step he (codeItem (entered c x a) t (mosaicTrace x a)[t]).2
        have hs' : ((mosaicTrace x a)[t]).step = .bridge sd j := hs
        rw [h1.2.1]
        have h2 : j + 4 ≤ perim x a t := by have := h1.1; unfold Fit at this; rw [hs'] at this; exact this
        simp only [nx, hs', codeItem, F14.Step.child]
        have h3 := hstep (perim x a t - (j+2)) (j+2)
        rwa [Nat.sub_add_cancel (by omega)] at h3)
    (stopStep c x P m a) le_rfl (fun i => by
      have h1 := (G.run_lt (hg i) i.2.1).2
      rw [i.2.2] at h1
      omega)
  refine key.trans ?_
  have hp : 0 ≤ ∏ t ∈ Finset.range (stopStep c x P m a), Good.grow c x P m h a t := Finset.prod_nonneg fun t _ => hgrow t
  have h1 := (h0 (perim x a 0)).le
  have hcard : (Finset.univ.filter fun i : ι => (pc c x P m i.1 (rq c)[i.1]).last ≤ stopStep c x P m a).card ≤ (rq c).length := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le _).trans (by simp)
  gcongr

end CriticalFK.P1598
