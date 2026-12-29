import CriticalFK.P956Global
import CriticalFK.P909Data

/-! P1228: the rich record as a function of the trace and of the root numbers, and one uniform number
written as a slot with a jitter. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1228
open I01 S48 P657 P842 P656 P956 P909

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window)

/-- One entry of the board: the target `o` with the number `x`. -/
def boardT (tr : List (Ev J)) (o : Option ℕ) (x : ℝ) : ℕ × ℝ :=
  let e := sInf {i | ∃ i' ev t, i = i' + 1 ∧ tr[i']? = some ev ∧ o = some t ∧ t ∈ kept J w ev}
  if e = 0 then (0, x) else (e, 0)

def richT (u : Seeds) (tr : List (Ev J)) : Rich × (ℕ → S08.Filling) :=
  (((callerSplit (seeded J u) (startCaller J u w), tr.map (·.step)), sourceSeed u J.interior.key,
    fun j => boardT J w tr ((startCaller J u w).targetAt (seeded J u) j)
      (targetSeed u J.interior.key j)), fillT J tr)

theorem detached_kept_iff (u : Seeds) (ev : Ev J) (t : ℕ) :
    ((detachedCaller (seeded J u) (startCaller J u w) ev).fresh = false ∧
      t ∈ (detachedCaller (seeded J u) (startCaller J u w) ev).eligible) ↔ t ∈ kept J w ev := by
  obtain ⟨h1, h2⟩ := detached_kept J w u ev
  constructor
  · rintro ⟨hf, ht⟩
    rwa [(h2 (h1.1 hf)).1] at ht
  · intro ht
    have hk := List.ne_nil_of_mem ht
    exact ⟨h1.2 hk, by rwa [(h2 hk).1]⟩

def richFill (x : FanInput) : Rich × (ℕ → S08.Filling) := (rich w x, fillings w x)

theorem rich_eq (hJ : joinedDisk D.2 = some J) (u : Seeds) :
    richFill w (D,u) = richT J w u (trace J w u) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp only [richFill, rich, rootRecord, hJ]; rfl
  · simp only [richFill, rich, rootNumbers, hJ]; rfl
  · funext j
    simp only [richFill, rich, board, hJ, richT, boardT, detached_kept_iff]
    rfl
  · exact (congrArg Prod.snd (rec_eq J w hJ u) : fillings w (D,u) = fillT J (trace J w u))

variable {u v : Seeds}

theorem richT_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key)
    (ht : targetSeed u J.interior.key = targetSeed v J.interior.key) (tr : List (Ev J)) :
    richT J w u tr = richT J w v tr := by
  simp only [richT, targetAt_congr J w hs ht, hs, ht, callerSplit, target_congr J w hs ht]
  rw [start_congr J w hs]

theorem board_eq (tr : List (Ev J)) (o : Option ℕ) (x : ℝ) : boardT J w tr o x =
    ((boardT J w tr o 0).1, if (boardT J w tr o 0).1 = 0 then x else 0) := by
  unfold boardT
  dsimp only
  split_ifs <;> simp_all

theorem richT_measurable (hJ : joinedDisk D.2 = some J) (hr : Measurable (rootRecord w))
    (tr : List (Ev J)) : Measurable fun u : Seeds => richT J w u tr := by
  have h1 : Measurable fun u : Seeds => callerSplit (seeded J u) (startCaller J u w) := by
    have : (fun u : Seeds => callerSplit (seeded J u) (startCaller J u w)) =
        fun u => (rootRecord w (D,u)).1 := by funext u; simp only [rootRecord, hJ]
    rw [this]
    exact measurable_fst.comp (hr.comp measurable_prodMk_left)
  refine Measurable.prodMk ((h1.prodMk measurable_const).prodMk (Measurable.prodMk
    (measurable_pi_apply _) (measurable_pi_iff.2 fun j => ?_))) measurable_const
  have h2 : Measurable fun u : Seeds =>
      (boardT J w tr ((startCaller J u w).targetAt (seeded J u) j) 0).1 :=
    targetAt_measurable J w (fun o => (boardT J w tr o 0).1) j
  have h3 : Measurable fun u : Seeds => targetSeed u J.interior.key j := measurable_pi_apply _
  have e : (fun u : Seeds => boardT J w tr ((startCaller J u w).targetAt (seeded J u) j)
      (targetSeed u J.interior.key j)) = fun u =>
      ((boardT J w tr ((startCaller J u w).targetAt (seeded J u) j) 0).1,
        if (boardT J w tr ((startCaller J u w).targetAt (seeded J u) j) 0).1 = 0 then
          targetSeed u J.interior.key j else 0) := funext fun u => board_eq J w tr _ _
  rw [e]
  exact h2.prodMk (Measurable.ite (h2 (measurableSet_singleton 0)) h3 measurable_const)

/-! One uniform number: slot and jitter. -/

def cell (n : ℕ) (a : ℕ) (r : ℝ) : ℝ := ((a : ℝ) + Int.fract r) / ((n+1 : ℕ) : ℝ)

theorem slot_of_cell {n a : ℕ} (ha : a < n + 1) (r : ℝ) : slot (n+1) (cell n a r) = a :=
  slot_cell ha ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩

theorem cell_measurable (n : ℕ) : Measurable fun p : Fin (n+1) × ℝ => cell n p.1 p.2 := by
  unfold cell
  exact (((measurable_of_countable (fun a : Fin (n+1) => ((a : ℕ) : ℝ))).comp measurable_fst).add
    (measurable_fract.comp measurable_snd)).div_const _

theorem cell_law (n : ℕ) :
    ((slotLaw n).prod seedLaw).map (fun p => cell n p.1 p.2) = seedLaw := by
  have := slotLaw_prob n
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (cell_measurable n),
    lintegral_prod (fun p : Fin (n+1) × ℝ => g (cell n p.1 p.2)) (hg.comp (cell_measurable n)).aemeasurable,
    lintegral_fintype, seed_cells n.succ_pos g hg, Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slotLaw_singleton, mul_comm]
  congr 1
  refine lintegral_congr_ae (ae_seed.mono fun x hx => ?_)
  simp only [cell, Int.fract_eq_self.2 hx]

/-- A list from its slots and its jitters. -/
def lst (n : ℕ) (v : ℕ → Fin (n+1)) (r : ℕ → ℝ) (j : ℕ) : ℝ := cell n (v j) (r j)

theorem slots_lst (n : ℕ) (v : ℕ → Fin (n+1)) (r : ℕ → ℝ) : slotsOf n (lst n v r) = v := by
  funext j; exact Fin.ext (slot_of_cell (v j).2 (r j))

theorem lst_measurable (n : ℕ) : Measurable fun p : (ℕ → Fin (n+1)) × (ℕ → ℝ) => lst n p.1 p.2 :=
  measurable_pi_iff.2 fun j => by
    have h : Measurable fun p : (ℕ → Fin (n+1)) × (ℕ → ℝ) => (p.1 j, p.2 j) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact Measurable.comp (g := fun q : Fin (n+1) × ℝ => cell n q.1 q.2) (cell_measurable n) h

theorem lst_law (n : ℕ) : ((Measure.infinitePi fun _ : ℕ => slotLaw n).prod listLaw).map
    (fun p => lst n p.1 p.2) = listLaw := by
  have := slotLaw_prob n
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  have hz : Measurable fun (p : (ℕ → Fin (n+1)) × (ℕ → ℝ)) (i : ℕ) => (p.1 i, p.2 i) :=
    measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd)
  have hc : Measurable fun (z : ℕ → Fin (n+1) × ℝ) (i : ℕ) => cell n (z i).1 (z i).2 :=
    measurable_pi_iff.2 fun i => (cell_measurable n).comp (measurable_pi_apply i)
  have h2 := congrArg (Measure.map (fun (z : ℕ → Fin (n+1) × ℝ) (i : ℕ) => cell n (z i).1 (z i).2))
    (P223.infinitePi_zip (fun _ : ℕ => slotLaw n) (fun _ : ℕ => seedLaw))
  rw [Measure.map_map hc hz, Measure.infinitePi_map_pi _ (fun _ => cell_measurable n)] at h2
  refine Eq.trans h2 (congrArg _ (funext fun _ => cell_law n))

/-- Integrate the jitters last. -/
theorem list_split (n : ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    listLaw S = ∫⁻ r, (Measure.infinitePi fun _ : ℕ => slotLaw n) {v | lst n v r ∈ S} ∂listLaw := by
  have := slotLaw_prob n
  conv_lhs => rw [← lst_law n]
  rw [Measure.map_apply (lst_measurable n) hS, Measure.prod_apply_symm (lst_measurable n hS)]
  rfl

end CriticalFK.P1228

#print axioms CriticalFK.P1228.list_split
#print axioms CriticalFK.P1228.rich_eq
#print axioms CriticalFK.P1228.richT_measurable
