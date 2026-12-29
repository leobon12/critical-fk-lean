import CriticalFK.P1302RawUp
import CriticalFK.P1302CosetLow
import CriticalFK.P1302BlockRows
import CriticalFK.P1298Blocks
import CriticalFK.P878Tips

/-! P1302: one block of the reference from above. A retained row is one integer coordinate, so a
completion which agrees with the first coordinates Y prescribes endpoints and outer counts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

variable {c : FiniteChartCode}

theorem firstValue_at (hn : c.key.schema.first.Nodup) (Y : F07.IntVec c.firsts) (k : Fin c.firsts) :
    firstValue c Y c.key.schema.first[k] = Y k := by
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = c.key.schema.first[k] := ⟨k, rfl⟩
  unfold firstValue
  rw [dite_eq_left h]
  congr 1
  exact Fin.ext (hn.getElem_inj_iff.1 h.choose_spec)

/-- A retained row reads its coordinate, for ALL integers. -/
theorem retained_eval (hc : c.Separable) (hn : c.key.schema.first.Nodup) (b : Fin c.blocks)
    (j : Fin (c.dim b)) (hr : c.rows[b][j].isRetainedCoordinate = true) (Y : F07.IntVec c.firsts)
    (e : F07.IntVec c.key.schema.chunks) :
    (compiledProgram c).eval Y e b j = firstValue c Y (P553.retainedKey c.rows[b][j]) := by
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem
    (P553.retained_key_mem c hc.1 b c.rows[b][j] (List.getElem_mem _) hr)
  have h := P553.retained_compiled c hc.1 b j hr ⟨k,hk⟩ hkey
  change (compiledRow c c.rows[b][j]).eval Y e = _
  rw [← S12.compile_eval, h, S12.compile_eval, ← hkey]
  exact (firstValue_at hn Y ⟨k,hk⟩).symm

/-- Endpoint of the sweep number i, read from the first coordinates. -/
def sweepEnd (c : FiniteChartCode) (Y : F07.IntVec c.firsts) (i : ℕ) : S12.IntegerEndpoint :=
  (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))

theorem find_index {A : Type} {l : List A} (hl : l.Nodup) (p : Fin l.length → Prop) [DecidablePred p]
    (i : Fin l.length) (hp : ∀ j, p j ↔ l[j] = l[i]) :
    (List.finRange l.length).find? (fun j => decide (p j)) = some i := by
  have h0 : ((List.finRange l.length).find? (fun j => decide (p j))).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_finRange _, decide_eq_true ((hp i).2 rfl)⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h0
  have h1 : p j := of_decide_eq_true (List.find?_some (p := fun j => decide (p j)) hj)
  rw [hj, Fin.ext (hl.getElem_inj_iff.1 ((hp j).1 h1))]

/-- The completion of the coordinates Y lies in the fibre of the first stage a only if a has the
endpoints and outer counts which Y prescribes. -/
theorem meets_of_fiber (hc : c.Separable) (b : Fin c.blocks)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    (Y : F07.IntVec c.firsts) (e : F07.IntVec c.key.schema.chunks)
    (h : (compiledProgram c).eval Y e b ∈
      localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a) :
    Meets a (fun i => sweepEnd c Y (compiledLayout c b).sweeps[i])
      (fun j => firstValue c Y (.outer (compiledLayout c b).chunks[j].val)) := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
  have hn := P878.keys_nodup hx
  obtain ⟨J, hJ⟩ := positions hx b
  have hs : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  have ht : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  have key : ∀ (i : RetainedItem c b) (z : ℤ),
      localRetainedRow (compiledLayout c b) a (itemRow c b i).kind = some z →
      firstValue c Y (P553.retainedKey (itemRow c b i)) = z := by
    intro i z hz
    have h1 := h.2 (J i) z (by
      have hk : (compiledProgram c).compile.rowKind b (J i) = (itemRow c b i).kind :=
        congrArg SlotRowQuery.kind (hJ i)
      rw [hk]; exact hz)
    rw [retained_eval hc hn b (J i) (by rw [hJ]; exact itemRow_retained c b i), hJ] at h1
    exact h1
  constructor
  · intro i
    have h1 := key (.inl (.inl i)) (rawEndpoint a i).1 (Option.map_eq_some_iff.2 ⟨i,
      find_index hs _ i fun j => Iff.rfl, rfl⟩)
    have h2 := key (.inl (.inr i)) (rawEndpoint a i).2 (Option.map_eq_some_iff.2 ⟨i,
      find_index hs _ i fun j => Iff.rfl, rfl⟩)
    exact (Prod.ext h1 h2).symm
  · intro j
    exact (key (.inr j) (a.2.1 j : ℤ) (Option.map_eq_some_iff.2 ⟨j,
      find_index ht _ j fun j' => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩, rfl⟩)).symm

/-- One value of the completion stage. -/
theorem completion_point (hc : c.Separable) (b : Fin c.blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ a v,
      S13.completionLaw (chartReferenceRecipe c b) P a {v} ≤
        if v ∈ localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a then
          ENNReal.ofReal C * (ENNReal.ofReal (P ^ (blockRank c b -
            (2 * blockSweeps c b + (compiledLayout c b).chunks.length))))⁻¹ else 0 := by
  obtain ⟨x, P₀, m, hx⟩ := P552.compilable_realized c hc.1
  obtain ⟨J, hJ⟩ := positions hx b
  obtain ⟨C, hC, h⟩ := coset_point_le ((compiledProgram c).compile.lattice b) J
  refine ⟨C, hC, fun P hP a v => ?_⟩
  have hP0 : 0 < P := by linarith
  set F := localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a with hF
  set Z := S13.atomicLaw (S13.fiberMass F P 1 0) univ with hZ
  have hcard : Fintype.card (RetainedItem c b) =
      2 * blockSweeps c b + (compiledLayout c b).chunks.length := by
    simp only [RetainedItem, Fintype.card_sum, Fintype.card_fin]; ring
  have hmain := h P hP.le F (by
    rintro o ⟨h1, h2⟩ w hw hw0
    refine ⟨by rw [add_sub_right_comm]; exact Submodule.add_mem _ h1 hw, fun i z hz => ?_⟩
    have hr : c.rows[b][i].isRetainedCoordinate = true :=
      P1298.local_row_retained _ a c.rows[b][i] z hz
    obtain ⟨k, hk⟩ : ∃ k, itemRow c b k = c.rows[b][i] := by
      obtain ⟨q, hq⟩ : ∃ q, c.rows[b][i] = q := ⟨_, rfl⟩
      have hz' : localRetainedRow (compiledLayout c b) a c.rows[b][i].kind = some z := hz
      rw [hq] at hz' ⊢
      cases q with
      | left n =>
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hz'
        have : (compiledLayout c b).sweeps[k] = n := by simpa using List.find?_some hk
        exact ⟨.inl (.inl k), congrArg SlotRowQuery.left this⟩
      | right n =>
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hz'
        have : (compiledLayout c b).sweeps[k] = n := by simpa using List.find?_some hk
        exact ⟨.inl (.inr k), congrArg SlotRowQuery.right this⟩
      | outer n =>
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hz'
        have : (compiledLayout c b).chunks[k].val = n := by simpa using List.find?_some hk
        exact ⟨.inr k, congrArg SlotRowQuery.outer this⟩
      | _ => simp [SlotRowQuery.kind, localRetainedRow] at hz'
    have hi : J k = i := Fin.ext
      ((P553.rows_nodup c hc.1 b).getElem_inj_iff.1 ((hJ k).trans hk))
    rw [Pi.add_apply, h2 i z hz, ← hi, hw0 k, add_zero])
  have he : S13.atomicLaw (S13.fiberMass F P 1 0) {v} = S13.fiberMass F P 1 0 v :=
    Measure.sum_smul_dirac_singleton
  obtain ⟨o, ho⟩ := P1298.local_fibre_nonempty c hc b a
  have hpow : 0 < P ^ (Module.finrank ℤ ((compiledProgram c).compile.lattice b) -
      Fintype.card (RetainedItem c b)) := by positivity
  have hgo : S13.gaussianWeight P 1 0 o ≠ 0 := by
    unfold S13.gaussianWeight; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hZ0 : Z ≠ 0 := by
    intro h0
    have := hmain o ho
    rw [← hZ, h0, mul_zero] at this
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hpow).ne' hgo (le_antisymm this zero_le)
  have hZt : Z ≠ ∞ := (P309.fiberMass_total_lt_top _ P 1 hP0 (by norm_num) 0).ne
  have hlaw : S13.completionLaw (chartReferenceRecipe c b) P a {v} =
      Z⁻¹ * S13.fiberMass F P 1 0 v := by
    change S13.normalizeOr 0 (S13.atomicLaw (S13.fiberMass F P 1 0)) {v} = _
    rw [S13.normalizeOr, ite_eq_right (not_or.mpr ⟨hZ0, hZt⟩), Measure.smul_apply, smul_eq_mul, he]
  rw [hlaw]
  split_ifs with hv
  · have h1 := hmain v hv
    rw [hcard] at h1
    have h2 : S13.fiberMass F P 1 0 v = S13.gaussianWeight P 1 0 v := ite_eq_left hv
    rw [h2]
    have hp : 0 < P ^ (blockRank c b - (2 * blockSweeps c b + (compiledLayout c b).chunks.length)) := by
      positivity
    have hq0 := (ENNReal.ofReal_pos.2 hp).ne'
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hq0) (.inl ENNReal.ofReal_ne_top),
      mul_assoc, mul_comm (S13.gaussianWeight P 1 0 v)]
    calc _ ≤ Z⁻¹ * (ENNReal.ofReal C * Z) := mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal C * (Z * Z⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hZ0 hZt, mul_one]
  · rw [show S13.fiberMass F P 1 0 v = 0 from ite_eq_right hv, mul_zero]

end CriticalFK.P1302
