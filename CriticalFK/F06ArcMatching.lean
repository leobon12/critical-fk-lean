import MoT.Pf.S01_M9

/-! # Parametrized matching of two embedded edges -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore

theorem match_arcs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {A : Set X} {B : Set Y} {a b : X} {c d : Y} (hA : IsArc A a b) (hB : IsArc B c d) :
    ∃ f : X → Y, ContinuousOn f A ∧ BijOn f A B ∧ f a = c ∧ f b = d := by
  obtain ⟨γ, hγ, hiγ, h0γ, h1γ, hRγ⟩ := hA
  obtain ⟨η, hη, hiη, h0η, h1η, hRη⟩ := hB
  let f : X → Y := η ∘ invFun γ
  have hfγ : ∀ t, f (γ t) = η t := fun t => congrArg η (leftInverse_invFun hiγ t)
  have him : f '' A = B := by
    rw [← hRγ, ← hRη, ← range_comp]
    exact congrArg range (funext hfγ)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [← hRγ]
    exact hη.comp_continuousOn (MoT.Pf.S01_M9.continuousOn_invFun hγ hiγ)
  · refine ⟨image_subset_iff.1 him.le, ?_, fun y hy => ?_⟩
    · rw [← hRγ]
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
      rw [hfγ, hfγ] at he
      rw [hiη he]
    · exact him.symm ▸ hy
  · rw [← h0γ, hfγ, h0η]
  · rw [← h1γ, hfγ, h1η]

end CriticalFK.F06
