import CriticalFK.P580Budget
import CriticalFK.P580Component

/-! P580: U10.5-transfer (pp. 195--196) for the true exponent. A certificate which is present in all
completions, with odd sides and without omitted visits, is a good-time witness in all of them. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

theorem head_early (f : ℕ → Bool) (t : ℕ) :
    ((List.range (t+1)).map f).head? = some (f 0) ∧
      ((List.range (t+1)).map f).getLast? = some (f t) := by
  constructor
  · rw [List.range_succ_eq_map]; rfl
  · rw [List.range_succ, List.map_append]; simp

theorem head_late (f : ℕ → Bool) {t L : ℕ} (h : t ≤ L) :
    (((List.range (L+1)).drop t).map f).head? = some (f t) ∧
      (((List.range (L+1)).drop t).map f).getLast? = some (f L) := by
  constructor
  · rw [List.head?_map, List.head?_drop, List.getElem?_range (by omega)]; rfl
  · rw [List.getLast?_map, List.getLast?_drop, List.length_range, ite_eq_right (by omega),
      List.range_succ]; simp

section Completion
variable {red : Bool} {d : ℕ} (a : Fin d) (C : S20.SeparatorCertificate) (m : BalancedCompletion red d) (e : PassageCase) (r : ℝ)

theorem geometry_joined : ∃ J : JoinedDisk m.1.1.main.1 m.1.1.main.disk.1,
    finiteBalancedGeometry red m.1.1.main = Coloured.geometryOf J red 1 m.1.1.main.disk.2 ∧
    range (Coloured.curveAt red J m.1.1.main.disk.2) ⊆ J.place '' (Coloured.interiorAt red J).cell := by
  obtain ⟨J, hJ, -, -, -, -, h⟩ := m.2
  refine ⟨J, ?_, h⟩
  unfold finiteBalancedGeometry Coloured.drawing
  rw [hJ]

theorem lifetime_eq : (finiteBalancedGeometry red m.1.1.main).lifetime = m.1.1.main.word.length := by
  obtain ⟨J, h, -⟩ := geometry_joined m
  rw [h]; rfl

theorem in_physical (v : ℝ) : (finiteBalancedGeometry red m.1.1.main).trajectory v ∈
    (finiteBalancedGeometry red m.1.1.main).physical := by
  obtain ⟨J, h, hr⟩ := geometry_joined m
  rw [h]; exact hr ⟨v, rfl⟩

theorem not_valid_default : ¬ S19.ValidSeparator (finiteBalancedGeometry red m.1.1.main)
    ((finiteBalancedGeometry red m.1.1.main).candidates (Encodable.encode
      (([],[],(0,(0,0)),true,(false,0),(false,0)) : SeparatorCode))) := by
  obtain ⟨J, h, -⟩ := geometry_joined m
  rw [h]
  intro hv
  have h1 := hv.1
  have : ((Coloured.geometryOf J red 1 m.1.1.main.disk.2).candidates (Encodable.encode
      (([],[],(0,(0,0)),true,(false,0),(false,0)) : SeparatorCode))).vertices = [] := by
    show (separatorCode _).1 = []
    rw [separatorCode, Encodable.encodek]; rfl
  rw [this] at h1; simp at h1

/-- A valid certificate is a matching one, so its side contains the tested tip. -/
theorem base_mem (hv : S19.ValidSeparator (finiteBalancedGeometry red m.1.1.main)
    ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r))) :
    (finiteBalancedGeometry red m.1.1.main).trajectory (completionBase a m) ∈
      ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r)).side := by
  unfold certificateIndex at hv ⊢
  split_ifs at hv ⊢ with h
  · exact (Nat.find_spec h).2.2.1
  · exact absurd hv (not_valid_default m)

theorem cast_list (l : List ℕ) (f : ℝ → Bool) :
    ((do let u ← l; pure (u : ℝ)) : List ℝ).map f = l.map fun u : ℕ => f u := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all

theorem sides_early : certificateSides a C m e r false = ((List.range (completionBase a m + 1)).map
    fun u : ℕ => decide ((finiteBalancedGeometry red m.1.1.main).trajectory u ∈
      ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r)).side)).destutter
        (· ≠ ·) := by
  simp only [certificateSides, candidateSides, Bool.false_eq_true, ↓reduceIte]
  exact congrArg _ (cast_list _ fun u : ℝ => decide ((finiteBalancedGeometry red m.1.1.main).trajectory u ∈
    ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r)).side))

theorem sides_late : certificateSides a C m e r true =
    (((List.range (m.1.1.main.word.length + 1)).drop (completionBase a m)).map
    fun u : ℕ => decide ((finiteBalancedGeometry red m.1.1.main).trajectory u ∈
      ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r)).side)).destutter
        (· ≠ ·) := by
  simp only [certificateSides, candidateSides, Bool.false_eq_true, ↓reduceIte]
  exact congrArg _ (cast_list _ fun u : ℝ => decide ((finiteBalancedGeometry red m.1.1.main).trajectory u ∈
    ((finiteBalancedGeometry red m.1.1.main).candidates (certificateIndex a C m e r)).side))

end Completion

theorem steps_le (c : F14.DiskCode) :
    (balancedTrace c).steps.length ≤ (S19.balancedSegment c).word.length := by
  simp [balancedTrace]

theorem regime_nonneg {c : S20.RecordRegime} (h : c.Valid) :
    (0:ℝ) ≤ c.exterior ∧ (0:ℝ) ≤ c.inset ∧ (0:ℝ) < c.eta ∧ (0:ℝ) < c.outerBefore ∧
      (0:ℝ) < c.outerAfter := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨h2, h2'⟩ := lt_min_iff.1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;> linarith

/-- What the buffers say about the position of the tested time. -/
theorem base_position {e : PassageCase} (he : e.regime.Valid) {r P : ℝ} {grid : ℕ} {w : PassageView}
    {h t : Bool} (hb : S20.Buffered e.regime r P (buffersOf e r P grid w) h t false) :
    0 < r ∧ 0 < P ∧ w.Fits e ∧ grid ≤ innerCut e r ∧ outerCut e r false < w.base ∧
      w.base + outerCut e r true < w.trace.steps.length ∧
      (buffersOf e r P grid w).center = w.base := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := regime_nonneg he
  by_cases hf : w.Fits e
  · unfold buffersOf at hb ⊢
    rw [ite_eq_right (not_not.2 hf)] at hb ⊢
    obtain ⟨hr, hP, -, -, -, -, hg, hs, hl⟩ := hb
    dsimp only at hg hs hl
    push_cast at hs hl
    have c1 : (outerCut e r false : ℝ) ≤ e.regime.outerBefore * r := by
      simpa [outerCut] using Nat.floor_le (by positivity : (0:ℝ) ≤ e.regime.outerBefore * r)
    have c2 : (outerCut e r true : ℝ) ≤ e.regime.outerAfter * r := by
      simpa [outerCut] using Nat.floor_le (by positivity : (0:ℝ) ≤ e.regime.outerAfter * r)
    refine ⟨hr, hP, hf, Nat.le_floor hg.le, ?_, ?_, rfl⟩
    · exact_mod_cast (by linarith : (outerCut e r false : ℝ) < w.base)
    · exact_mod_cast (by push_cast; linarith :
        ((w.base + outerCut e r true : ℕ) : ℝ) < w.trace.steps.length)
  · have hP := hb.2.1
    unfold buffersOf at hb
    rw [ite_eq_left hf] at hb
    exact absurd hb (failedBuffers_fail _ (by exact_mod_cast h1) (by exact_mod_cast h2) r P hP _ _ _)

/-- U10.5-transfer, pp. 195--196, for the true exponent. -/
theorem U10_5_transfer_actual_of (hg : I01.E9_13_actual) : U10_5_transfer_actual := by
  intro N c buffers s interval e a level hbuf hs hx he hl K _
  filter_upwards [budget hg hs hx K, time_small hs e.regime.outerBefore,
    time_small hs e.regime.outerAfter, hl] with n hB h1 h2 hln R C _ _ hodd hcost hall m hm
  obtain ⟨⟨-, hval, hsep⟩, hsf, hst, hvis⟩ := hall m hm
  replace hB := hB _ hln
  replace h1 := h1 _ hln
  replace h2 := h2 _ hln
  obtain ⟨-, -, hbuff⟩ := hm
  dsimp only [passageModel] at hval hsep hsf hst hvis hcost hbuff ⊢
  set r := levelTime c (s n) (level n) with hr
  set P := levelPerimeter c (s n) (level n) with hP
  obtain ⟨he0, hei, he1, he2, he3⟩ := regime_nonneg he.1
  by_cases hp : m.1.1.main.1 = (s n).p
  swap
  · rw [ite_eq_right hp] at hbuff
    exact absurd hbuff (failedBuffers_fail _ (by exact_mod_cast he0) (by exact_mod_cast hei) r P
      hbuff.2.1 _ _ _)
  rw [ite_eq_left hp] at hbuff ⊢
  obtain ⟨hr0, hP0, -, hgrid, hpos1, hpos2, hcen⟩ := base_position he.1 hbuff
  rw [hcen]
  have hW : (actualView e r a m.1).trace.steps.length ≤ m.1.1.main.word.length := steps_le _
  have hbase : (actualView e r a m.1).base = completionBase a m := rfl
  rw [hbase] at hpos1 hpos2 ⊢
  set t := completionBase a m with ht
  set L := m.1.1.main.word.length with hL
  have htL : t + outerCut e r true < L := hpos2.trans_le hW
  have hin := base_mem a C m _ _ hval
  have hodd1 := hodd.1
  have hodd2 := hodd.2
  rw [← hsf, sides_early] at hodd1
  rw [← hst, sides_late] at hodd2
  replace hodd1 := ends_ne hodd1
  replace hodd2 := ends_ne hodd2
  rw [(head_early _ _).1, (head_early _ _).2] at hodd1
  rw [(head_late _ (by omega)).1, (head_late _ (by omega)).2] at hodd2
  have h0 : (finiteBalancedGeometry buffers.red m.1.1.main).trajectory 0 ∉
      ((finiteBalancedGeometry buffers.red m.1.1.main).candidates (certificateIndex a C m e r)).side := by
    intro h; apply hodd1; simp only [Nat.cast_zero]; rw [decide_eq_true h, decide_eq_true hin]
  have hLs : (finiteBalancedGeometry buffers.red m.1.1.main).trajectory L ∉
      ((finiteBalancedGeometry buffers.red m.1.1.main).candidates (certificateIndex a C m e r)).side := by
    intro h; apply hodd2; rw [decide_eq_true h, decide_eq_true hin]
  obtain ⟨g1, g2, l, u, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
    excursion (finiteBalancedGeometry buffers.red m.1.1.main) _ hval (in_physical m) t L (innerCut e r)
      (outerCut e r false) (outerCut e r true) (lifetime_eq m) hpos1 htL hin h0 hLs (by
        intro u hu hn v hv hb
        have : u ∈ certificateVisits a C m e r :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, hn, v, hv, hb⟩
        rw [hvis] at this; simp at this)
  have hgr : (S19.gridSpacing (s n).T c.exponents.b (s n).N : ℝ) ≤ innerCut e r := by
    exact_mod_cast hgrid
  have c1 : (outerCut e r false : ℝ) ≤ e.regime.outerBefore * r := by
    simpa [outerCut] using Nat.floor_le (by positivity : (0:ℝ) ≤ e.regime.outerBefore * r)
  have c2 : (outerCut e r true : ℝ) ≤ e.regime.outerAfter * r := by
    simpa [outerCut] using Nat.floor_le (by positivity : (0:ℝ) ≤ e.regime.outerAfter * r)
  have hw : 0 ≤ S19.timeWidth (s n).T (c.exponents.a * (s n).N) :=
    mul_nonneg (T_nonneg _) (Real.exp_pos _).le
  have hw' := le_mul_of_one_le_left hw hbuf.2.1
  refine ⟨hval, ?_, g1, g2, l, u, g3, ?_, ?_, g6, ?_, ?_, ?_, ?_, ?_, g12, g13⟩
  · rw [hsep]
    calc C.cost ≤ K * S18.scale A P := hcost
      _ ≤ S20.goodBudget c (S18.scale A) (s n) := hB
      _ ≤ buffers.cost * S20.goodBudget c (S18.scale A) (s n) :=
        le_mul_of_one_le_left (goodBudget_pos _ _).le hbuf.1
      _ = _ := by unfold S20.goodBudget; ring
  · exact_mod_cast g4
  · exact_mod_cast g5
  · exact_mod_cast g7
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end CriticalFK.P580
