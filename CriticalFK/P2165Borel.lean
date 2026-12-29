import CriticalFK.P2126Defs
import CriticalFK.P536Keys

/-! P2165: whatever reads only finitely many callers and the numbers of their targets is Borel. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2165
open I01 P564 P2126

theorem index_marks {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (w : Tape M) (a : S12.Address) :
    targetPoolIndex (tapeAt M t w) a = targetPoolIndex (tapeAt M t (ST1.cornerMarks _,w.2)) a := by
  unfold targetPoolIndex
  rw [mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl]
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) a <;> rfl

theorem read_measurable {B : Type*} [MeasurableSpace B] [Nonempty B] (Φ : PalmSample → B) (l : List S12.Address)
    (h : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (w w' : Tape M),
      (∀ a ∈ l, mosaicCaller (tapeAt M t w) a = mosaicCaller (tapeAt M t w') a) →
      (∀ a ∈ l, targetPoolIndex (tapeAt M t w) a = targetPoolIndex (tapeAt M t w') a) → Φ (tapeAt M t w) = Φ (tapeAt M t w')) :
    Measurable Φ := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds => Φ (tapeAt q.1 t (ST1.cornerMarks _,q.2)) := by
    refine measurable_from_prod_countable_right fun M => ?_
    let g : Seeds → (Fin l.length → Option (Cl (corner M)) × ℕ) := fun u i =>
      (mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) l[i],Encodable.encode (targetPoolIndex (tapeAt M t (ST1.cornerMarks _,u)) l[i]))
    have hen : @Measurable (Option ℕ) ℕ IGBlueprint.optionSigma _ Encodable.encode := by
      let _ := IGBlueprint.optionSigma (α := ℕ)
      exact measurable_of_countable _
    have hg : Measurable g := measurable_pi_iff.2 fun i =>
      (mosaicCaller_measurable (corner M) t l[i]).prodMk (hen.comp (P536.poolIndex_measurable (M := M) (t := t) l[i]))
    refine measurable_fibres _ hg fun u v huv => h k M t _ _ (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      exact congrArg Prod.fst (congrFun huv ⟨i,hi⟩)
    · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      exact Encodable.encode_injective (congrArg Prod.snd (congrFun huv ⟨i,hi⟩))
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact h k x.1.1 t (x.1.2,x.2) (ST1.cornerMarks _,x.2)
    (fun a _ => mosaicCaller_marks (M := x.1.1) (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl a)
    fun a _ => index_marks (M := x.1.1) (x.1.2,x.2) a

theorem born_measurable (a : S12.Address) : Measurable fun x : PalmSample => P2126.Born x a := by
  refine read_measurable _ [a] fun k M t w w' h _ => ?_
  have := h a (by simp)
  unfold P2126.Born
  rw [this]

theorem key_measurable (a : S12.Address) (k : ℕ) :
    Measurable fun x : PalmSample => ((2,((mosaicCaller x a).map (·.poolKey)).getD [],k) : SeedKey) := by
  refine read_measurable _ [a] fun _ M t w w' h _ => ?_
  have := h a (by simp)
  dsimp only
  rw [this]

theorem free_measurable (c : FiniteChartCode) (a : S12.Address) (k : ℕ) : Measurable fun x : PalmSample => seedLaw (freeSeeds c x a k) := by
  refine read_measurable _ (a :: (mosaicRequests c.key.requests).map (·.address)) fun _ M t w w' h h' => congrArg _ ?_
  have h1 := h a (by simp)
  have hb : ∀ d s, Barred c (tapeAt M t w) d k s ↔ Barred c (tapeAt M t w') d k s := by
    intro d s
    refine exists_congr fun b => exists_congr fun u => and_congr_right fun hu => ?_
    have hm : b ∈ a :: (mosaicRequests c.key.requests).map (·.address) := List.mem_cons_of_mem _ (List.mem_map.2 ⟨_,hu,rfl⟩)
    rw [h b hm, h' b hm]
  unfold freeSeeds
  rw [h1]
  cases mosaicCaller (tapeAt M t w') a with
  | none => rfl
  | some d => ext u; exact forall_congr' fun s => imp_congr_right fun _ => not_congr (hb d s)

end CriticalFK.P2165
