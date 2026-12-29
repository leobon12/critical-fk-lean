import CriticalFK.P503Isom

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open S03 I01 F14

def runsWord (runs : List ℕ) : List Bool :=
  (runs.map (fun r => true :: List.replicate r false)).flatten

theorem runsWord_cons (r : ℕ) (rs : List ℕ) :
    runsWord (r::rs) = true :: (List.replicate r false ++ runsWord rs) := by
  simp [runsWord]

theorem runsWord_counts (rs : List ℕ) :
    (runsWord rs).length = rs.length + rs.sum ∧
    ((runsWord rs).filter id).length = rs.length := by
  induction rs with
  | nil => simp [runsWord]
  | cons r rs ih =>
    simp only [runsWord_cons,List.length_cons,List.length_append,List.length_replicate,
      List.sum_cons,List.filter_cons,List.filter_append,id_eq,↓reduceIte,
      List.filter_replicate,Bool.false_eq_true,↓reduceIte,List.nil_append]
    omega

theorem runWord_counts (s : Side) (rs : List ℕ) :
    (runWord s rs).length = rs.length + rs.sum ∧
    ((runWord s rs).filter id).length = rs.length := by
  cases s
  · exact runsWord_counts rs
  · simpa only [runWord,runsWord,reduceCtorEq,↓reduceIte,List.length_reverse,List.sum_reverse]
      using runsWord_counts rs.reverse

theorem word_split (w : List Bool) :
    ∃ n rs, w = List.replicate n false ++ runsWord rs := by
  induction w with
  | nil => exact ⟨0,[],rfl⟩
  | cons b w ih =>
    obtain ⟨n,rs,rfl⟩ := ih
    cases b
    · exact ⟨n+1,rs,by simp [List.replicate_succ]⟩
    · exact ⟨0,n::rs,by simp [runsWord_cons]⟩

theorem word_runs (w : List Bool) (hw : w.head? = some true) (s : Side) :
    ∃ rs, 0 < rs.length ∧ runWord s rs = w := by
  cases w with
  | nil => cases hw
  | cons b w =>
    have hb : b = true := Option.some.inj hw
    subst b
    obtain ⟨n,rs,rfl⟩ := word_split w
    cases s
    · exact ⟨n::rs,by simp,by exact runsWord_cons n rs⟩
    · refine ⟨(n::rs).reverse,by simp,?_⟩
      simpa only [runWord,runsWord,reduceCtorEq,↓reduceIte,List.reverse_reverse]
        using runsWord_cons n rs

theorem rank_list (w : List Bool) (n : ℕ) (hn : n ≤ w.length) (b : Bool) :
    P84.rk (fun i : Fin w.length => w[i]) n b =
      ((w.take n).filter (fun x => x == b)).length := by
  induction n with
  | zero => simp [P84.rk_zero]
  | succ n ih =>
    have hlt : n < w.length := by omega
    rw [P84.rk_succ _ ⟨n,hlt⟩ b,ih (by omega),List.take_succ_eq_append_getElem hlt]
    simp only [List.filter_append,List.length_append,List.filter_singleton]
    by_cases h : w[n] = b <;> simp [h]

theorem rank_list_all (w : List Bool) (b : Bool) :
    (Finset.univ.filter (fun i : Fin w.length => w[i] = b)).card =
      (w.filter (fun x => x == b)).length := by
  simpa only [P84.rk_all,List.take_length] using rank_list w w.length le_rfl b

end CriticalFK.P503
