import CriticalFK.P659ReadCode
import ReflectedWalk.CTRW

/-! Independent seed coordinates, including the sign of the marked loop. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01

theorem seed_probability : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

def coin (r : ℝ) : Bool := decide (r < 1/2)

theorem coin_measurable : Measurable coin := by
  classical
  have hm : MeasurableSet {r : ℝ | r < 1/2} := measurableSet_Iio
  have he : coin = (fun r : ℝ => if r < 1/2 then true else false) := by
    funext r
    simp [coin]
  rw [he]
  exact (measurable_const (a := true)).ite hm (measurable_const (a := false))

theorem coin_law : seedLaw.map coin = S48.fairBit := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply coin_measurable .of_discrete,seedLaw,
    Measure.restrict_apply (coin_measurable .of_discrete)]
  cases b
  · have he : coin ⁻¹' {false} ∩ Ico 0 1 = Ico (1/2 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,coin,
        decide_eq_false_iff_not,not_lt,mem_Ico]
      constructor
      · rintro ⟨h1,h0,h2⟩; exact ⟨h1,h2⟩
      · rintro ⟨h1,h2⟩; exact ⟨h1,by linarith,h2⟩
    rw [he]
    norm_num [S48.fairBit,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
      ENNReal.ofReal_div_of_pos]
  · have he : coin ⁻¹' {true} ∩ Ico 0 1 = Ico (0 : ℝ) (1/2) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,coin,
        decide_eq_true_eq,mem_Ico]
      constructor
      · rintro ⟨h1,h0,h2⟩; exact ⟨h0,h1⟩
      · rintro ⟨h0,h1⟩; exact ⟨h1,h0,by linarith⟩
    rw [he]
    norm_num [S48.fairBit,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
      ENNReal.ofReal_div_of_pos]

theorem loopSign_measurable (i : ℕ) : Measurable (fun u => loopSign u i) :=
  coin_measurable.comp (measurable_pi_apply (0,[],i))

theorem loopSign_law (i : ℕ) : seedsLaw.map (fun u => loopSign u i) = S48.fairBit := by
  letI := seed_probability
  calc
    _ = ((seedsLaw.map (fun u => u (0,[],i))).map coin) :=
      (Measure.map_map coin_measurable (measurable_pi_apply _)).symm
    _ = seedLaw.map coin := by rw [seedsLaw,Measure.infinitePi_map_eval]
    _ = _ := coin_law

/-- Reindexing distinct seed coordinates preserves their complete joint law. -/
theorem seeds_reindex {A : Type*} {f : A → SeedKey} (hf : Function.Injective f) :
    seedsLaw.map (fun u => u ∘ f) = Measure.infinitePi (fun _ : A => seedLaw) := by
  letI := seed_probability
  exact ReflectedWalk.CTRW.infinitePi_map_comp_injective seedLaw hf

end CriticalFK.P659

#print axioms CriticalFK.P659.loopSign_law
#print axioms CriticalFK.P659.seeds_reindex
