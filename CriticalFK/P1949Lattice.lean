import CriticalFK.P1334Close
import CriticalFK.P1336
import CriticalFK.P1337
import CriticalFK.P1540
import CriticalFK.P867Plan
import CriticalFK.P881Plan
import CriticalFK.P1587Local

/-! P1949: a block which is one terminal has the full lattice, on every chart which occurs. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1949
open I01 P881

variable {c : FiniteChartCode}

theorem val_single {k : S12.CoordinateKey} (hk : k ∈ c.key.schema.first) (k' : S12.CoordinateKey) (n : ℤ) :
    val c (Pi.single ⟨c.key.schema.first.idxOf k,List.idxOf_lt_length_iff.mpr hk⟩ n) k' = if k' = k then n else 0 := by
  unfold val
  by_cases h : k' ∈ c.key.schema.first
  · rw [dite_eq_left h, Pi.single_apply]
    refine if_congr ⟨fun e => (List.idxOf_inj h).1 (congrArg Fin.val e),fun e => by subst e; rfl⟩ rfl rfl
  · rw [dite_eq_right h, ite_eq_right (fun e => h (by rw [e]; exact hk))]

theorem disc_zero (r : ℕ) : disc c 0 r = 0 := by unfold disc; split <;> rfl

/-- The sum of the lengths grows by an amount which does not depend on the lengths at birth. -/
theorem run_shift (R : ℕ → Finset ℕ) (Y : IntVec c.key.schema.first.length) (ops : List Op) (v : ℤ × ℤ) (m : ℕ) :
    (run c R Y ops v m).1 + (run c R Y ops v m).2 = v.1 + v.2 + ((run c R Y ops (0,0) m).1 + (run c R Y ops (0,0) m).2) := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    simp only [run]
    cases ops[m]? with
    | none => exact ih
    | some o =>
      cases o with
      | sweep i => simp only [Op.step]; omega
      | bridge i s => cases s <;> simp only [Op.step, shift] <;> omega
      | ring i s => cases s <;> simp only [Op.step, shift] <;> omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks}

/-- A disk without explored history: one size has the coefficient 1. -/
theorem size_free {k : Source} (hk : k.Valid c) :
    ∃ u, ∀ n : ℤ, k.size c (ringOf p c z) (Pi.single u n) 0 = n := by
  have ring : ∀ {i r}, (P881.reqs c)[i]? = some r → r.isChunk = true →
      ∃ u, ∀ n : ℤ, outerTotal c (ringOf p c z) (Pi.single u n) i = n := by
    intro i r h hr
    have hm : S12.CoordinateKey.outer (chunkRank (P881.reqs c) i) ∈ c.key.schema.first :=
      key_mem h (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)
    refine ⟨⟨_,List.idxOf_lt_length_iff.mpr hm⟩,fun n => ?_⟩
    unfold outerTotal
    have hv : ∀ i' ∈ ringOf p c z i, val c (Pi.single ⟨_,List.idxOf_lt_length_iff.mpr hm⟩ n) (.outer (chunkRank (P881.reqs c) i')) =
        if i' = i then n else 0 := fun i' hi' => by
      rw [val_single hm]
      refine if_congr ⟨fun e => ?_,fun e => by rw [e]⟩ rfl rfl
      obtain ⟨r',h',hr'⟩ := ring_chunk hi'
      exact rank_inj _ _ h' hr' h hr (S12.CoordinateKey.outer.inj e)
    rw [Finset.sum_congr rfl hv, Finset.sum_ite_eq' _ _ _, ite_eq_left (ring_self h hr)]
  cases k with
  | bridge i =>
    obtain ⟨a,ε,h⟩ := hk
    have hm : S12.CoordinateKey.bridge i ∈ c.key.schema.first := key_mem h (by simp [requestCoordinates]) (by simp)
    exact ⟨⟨_,List.idxOf_lt_length_iff.mpr hm⟩,fun n => (val_single hm _ n).trans (ite_eq_left rfl)⟩
  | outer i => obtain ⟨r,h,hr⟩ := hk; exact ring h hr
  | inner i =>
    obtain ⟨r,h,hr⟩ := hk
    obtain ⟨u,hu⟩ := ring h hr
    refine ⟨u,fun n => ?_⟩
    simp only [Source.size, innerTotal, disc_zero, add_zero]
    exact hu n

/-- With a history: the left change of the first sweep has the coefficient 1. -/
theorem run_free {a : S12.Address} {ops : List Op} (hw : Walk p c z a ops) (hne : ops ≠ []) (k : Source) :
    ∃ u, ∃ C : ℤ, ∀ n : ℤ, k.size c (ringOf p c z) (Pi.single u n) 0 +
      ((run c (ringOf p c z) (Pi.single u n) ops (0,0) ops.length).1 + (run c (ringOf p c z) (Pi.single u n) ops (0,0) ops.length).2) = n + C := by
  obtain ⟨o,ho⟩ : ∃ o, ops[0]? = some o := ⟨_,List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)⟩
  obtain ⟨i,rfl⟩ : ∃ i, o = .sweep i := by
    cases o with
    | sweep i => exact ⟨i,rfl⟩
    | bridge i s => obtain ⟨m,-,h,-⟩ := hw.spaced 0 _ ho trivial; omega
    | ring i s => obtain ⟨m,-,h,-⟩ := hw.spaced 0 _ ho trivial; omega
  obtain ⟨t,u',hi⟩ := hw.belongs _ (List.mem_of_getElem? ho)
  have hm : S12.CoordinateKey.sweepLeft (sweepRank (P881.reqs c) i) ∈ c.key.schema.first :=
    key_mem hi (by simp [requestCoordinates]) (by simp)
  set u : Fin c.key.schema.first.length := ⟨_,List.idxOf_lt_length_iff.mpr hm⟩ with hu
  have ho' : ∀ n i', outerTotal c (ringOf p c z) (Pi.single u n) i' = 0 := fun n i' =>
    Finset.sum_eq_zero fun j _ => (val_single hm _ n).trans (ite_eq_right (by simp))
  have hb : ∀ n i', val c (Pi.single u n) (.bridge i') = 0 := fun n i' => (val_single hm _ n).trans (ite_eq_right (by simp))
  have hr : ∀ n i', val c (Pi.single u n) (.sweepRight i') = 0 := fun n i' => (val_single hm _ n).trans (ite_eq_right (by simp))
  have hs : ∀ n, k.size c (ringOf p c z) (Pi.single u n) 0 = 0 := fun n => by
    cases k with
    | bridge i' => exact hb n i'
    | outer i' => exact ho' n i'
    | inner i' => simp only [Source.size, innerTotal, disc_zero, add_zero]; exact ho' n i'
  have key : ∀ m, m + 1 ≤ ops.length → ∃ C : ℤ, ∀ n : ℤ, (run c (ringOf p c z) (Pi.single u n) ops (0,0) (m+1)).1 +
      (run c (ringOf p c z) (Pi.single u n) ops (0,0) (m+1)).2 = n + C := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨0,fun n => ?_⟩
      have : val c (Pi.single u n) (.sweepLeft (sweepRank (P881.reqs c) i)) = n := (val_single hm _ n).trans (ite_eq_left rfl)
      simp only [run, ho, Op.step, hr, this]; ring
    | succ m ih =>
      intro hl
      obtain ⟨C,hC⟩ := ih (by omega)
      obtain ⟨o,h⟩ : ∃ o, ops[m+1]? = some o := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have e : ∀ n, run c (ringOf p c z) (Pi.single u n) ops (0,0) (m+1+1) =
          o.step c (ringOf p c z) (Pi.single u n) (run c (ringOf p c z) (Pi.single u n) ops (0,0) (m+1)) := fun n => by
        rw [run, h]
      cases o with
      | sweep i' =>
        refine ⟨C,fun n => ?_⟩
        obtain ⟨t',u'',hi'⟩ := hw.belongs _ (List.mem_of_getElem? h)
        have hv : val c (Pi.single u n) (.sweepLeft (sweepRank (P881.reqs c) i')) = 0 := by
          refine (val_single hm _ n).trans (ite_eq_right fun e => ?_)
          have := rank_inj _ _ hi' rfl hi rfl (S12.CoordinateKey.sweepLeft.inj e)
          subst this
          have := hw.once _ _ _ _ i' h ho (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
          omega
        have := hC n
        rw [e]; simp only [Op.step, hv, hr]; omega
      | bridge i' s =>
        refine ⟨C - 2,fun n => ?_⟩
        have := hC n
        rw [e]; cases s <;> simp only [Op.step, shift, hb] <;> omega
      | ring i' s =>
        refine ⟨C - 2,fun n => ?_⟩
        have := hC n
        rw [e]; cases s <;> simp only [Op.step, shift, ho'] <;> omega
  have hl := List.length_pos_of_ne_nil hne
  obtain ⟨C,hC⟩ := key (ops.length - 1) (by omega)
  rw [show ops.length - 1 + 1 = ops.length by omega] at hC
  exact ⟨u,C,fun n => by rw [hs, zero_add, hC]⟩

/-- The size of a terminal, with a coefficient 1. -/
theorem terminal_free (hW : Walks p c z) (hB : Births p c z) {i : ℕ} {a : S12.Address} {t : MosaicTime}
    (hi : (P881.reqs c)[i]? = some (.terminal a t)) :
    ∃ e, Reads p c z (terminalSize c i) e ∧ ∃ u, ∃ C : ℤ, ∀ n : ℤ, e.eval (Pi.single u n) 0 = n + C := by
  obtain ⟨t',-,-,hbirth,hterm⟩ := hB
  by_cases ht : t = .start
  · subst ht
    obtain ⟨k,hk,hs⟩ := hterm i a hi
    obtain ⟨e,he⟩ := Aff.size (c := c) (ringOf p c z) k
    obtain ⟨u,hu⟩ := size_free (p := p) (z := z) hk
    exact ⟨e,hs.mono fun j hj => hj.trans (he _ _).symm,u,0,fun n => (he _ _).trans ((hu n).trans (add_zero n).symm)⟩
  · have ha : Active c a := active_of hi (explores_terminal ht)
    obtain ⟨ops,hw⟩ := hW a ha
    obtain ⟨s,g,k,_,hk,_,hb⟩ := hbirth a ha
    have hz := Aff.run (c := c) (ringOf p c z) ops (Aff.const 0) (Aff.const 0) ops.length
    obtain ⟨e,he⟩ := (Aff.size (c := c) (ringOf p c z) k).add (hz.1.add hz.2)
    refine ⟨e,?_,?_⟩
    · filter_upwards [hw.terminal i t hi ht, hb] with j h1 h2
      refine h1.2.2.trans (Eq.trans ?_ (he _ _).symm)
      have h3 := run_shift (c := c) (ringOf p c z) (coordY p c z j) ops (birth a (p.finite j z.1) (p.scale j) z.2) ops.length
      have h4 := h2.2
      dsimp only at h3 h4 ⊢
      omega
    · by_cases hne : ops = []
      · subst hne
        obtain ⟨u,hu⟩ := size_free (p := p) (z := z) hk
        exact ⟨u,0,fun n => (he _ _).trans (by change k.size c (ringOf p c z) (Pi.single u n) 0 + (0 + 0) = n + 0; rw [hu]; rfl)⟩
      · obtain ⟨u,C,hu⟩ := run_free hw hne k
        exact ⟨u,C,fun n => (he _ _).trans (hu n)⟩

/-- **The lattice is full** as soon as the chart occurs. -/
theorem lattice_full (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist)
    (hp : IsMarkedPrimaryExtraction p) (hc : c.Compilable) {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i]) {bound : ℕ}
    (h0 : limitChartMeasure p c bound ≠ 0) : blockLattice c b = ⊤ := by
  have g1 := P1334.Gap1_of hT hF Ω p hp c hc bound
  have g2 := P867.discrepancy_link (P1540.Gap3_of hT hF hE hM) Ω p hp c hc bound
  have g3 := P1336.Gap3_of hT hF Ω p hp c hc bound
  have g4 := P1337.Gap4_of hT hF Ω p hp c hc bound
  obtain ⟨z,hz,k1,k2,k3,k4⟩ : ∃ z ∈ stableChartEvent p c bound, _ ∧ _ ∧ _ ∧ _ := by
    by_contra hn
    refine h0 (Measure.restrict_eq_zero.2 (measure_mono_null (fun z hz => ?_) ((g1.and (g2.and (g3.and g4))))))
    intro hg
    exact hn ⟨z,hz,hg.1 hz,hg.2.1 hz,hg.2.2.1 hz,hg.2.2.2 hz⟩
  obtain ⟨a,t,hi⟩ := terminal_request hc b (by rw [h]; exact List.mem_singleton_self _)
  obtain ⟨e,he,u,C,hu⟩ := terminal_free k3 (k4 k3) hi
  have hq : ∀ k : Fin (c.dim b), c.rows[b][k] = .terminal i := fun k => by
    have : c.rows[b][k] ∈ c.rows[b] := List.getElem_mem _
    generalize c.rows[b][k] = q at this
    rw [h] at this
    exact List.mem_singleton.1 this
  have hd : c.dim b = 1 := P1587.dim_one h
  have hf : ∀ n : ℤ, (compiledRow c (.terminal i)).compile.first (Pi.single u n) = n := by
    have h1 := compiled_reads hc hz b ⟨0,by omega⟩
    rw [hq] at h1
    have h2 : ∀ n : ℤ, (compiledRow c (.terminal i)).compile.eval (Pi.single u n) 0 = n + C := fun n => by
      rw [S12.compile_eval, reads_unique k1 k2 h1 he, hu]
    intro n
    have a1 := h2 n
    have a2 := h2 0
    simp only [S12.IntegerRow.eval, map_zero, add_zero, Pi.single_zero] at a1 a2
    omega
  refine eq_top_iff.2 fun o _ => ⟨Pi.single u (o ⟨0,by omega⟩),?_⟩
  funext k
  change (compiledRow c c.rows[b][k]).compile.first _ = _
  have : k = ⟨0,by omega⟩ := Fin.ext (by have := k.2; omega)
  rw [hq, hf, this]

end CriticalFK.P1949
