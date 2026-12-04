import Capacity

/-! A predecessor occurrence corresponds to one distinct earlier vertex.
In descending count order a selection of predecessors is a sublist. -/

namespace DagFormal

open scoped List

def Descending (l : List Nat) : Prop := l.Pairwise (fun a b => b ≤ a)

private theorem tail_sorted {l : List Nat} (h : Descending l) : Descending l.tail := by
  cases l with
  | nil => exact List.Pairwise.nil
  | cons _ _ => exact (List.pairwise_cons.mp h).2

private theorem le_head {l : List Nat} (h : Descending l) {u : Nat} (hu : u ∈ l) :
    u ≤ l.headD 0 := by
  cases l with
  | nil => simp at hu
  | cons a l =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp h).1 u hu

private theorem head_tail_le {l : List Nat} (h : Descending l) :
    l.tail.headD 0 ≤ l.headD 0 := by
  cases l with
  | nil => decide
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l => exact le_head h (by simp : b ∈ a :: b :: l)

def top (l : List Nat) : Top :=
  ⟨l.headD 0, l.tail.headD 0, l.tail.tail.headD 0,
   l.tail.tail.tail.headD 0, l.tail.tail.tail.tail.headD 0⟩

theorem top_sorted {l : List Nat} (h : Descending l) : (top l).ordered :=
  ⟨head_tail_le h, head_tail_le (tail_sorted h),
   head_tail_le (tail_sorted (tail_sorted h)),
   head_tail_le (tail_sorted (tail_sorted (tail_sorted h)))⟩

private theorem sum_take_tail (l : List Nat) (h : Descending l) (n : Nat) :
    (l.tail.take n).sum ≤ (l.take n).sum := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l =>
        have h₁ := le_head h (by simp : b ∈ a :: b :: l)
        have h₂ := ih (b :: l) (tail_sorted h)
        simp only [List.tail_cons, List.headD_cons, List.take_succ_cons, List.sum_cons] at h₁ h₂ ⊢
        omega

private theorem picked_sum_le_take {picked l : List Nat} (hs : picked <+ l)
    (h : Descending l) : picked.sum ≤ (l.take picked.length).sum := by
  induction hs with
  | slnil => simp
  | @cons picked l a _ ih =>
    exact Nat.le_trans (ih (tail_sorted h)) (sum_take_tail (a :: l) h picked.length)
  | @cons₂ picked l a _ ih =>
    simpa using Nat.add_le_add_left (ih (tail_sorted h)) a

private theorem sum_take_le (l : List Nat) (bound n : Nat)
    (h : ∀ a ∈ l, a ≤ bound) : (l.take n).sum ≤ n * bound := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have ha := h a (List.mem_cons_self)
      have ht := ih l (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.take_succ_cons, List.sum_cons, Nat.succ_mul]
      omega

private theorem take_le_cap (l : List Nat) (h : Descending l) (n : Nat) :
    (l.take n).sum ≤ (top l).cap n := by
  match n with
  | 0 => simp [Top.cap]
  | 1 => cases l <;> simp [top, Top.cap]
  | 2 =>
    rcases l with _ | ⟨a, l⟩
    · simp [top, Top.cap]
    cases l <;> simp [top, Top.cap, Nat.add_assoc]
  | 3 =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    cases l <;> simp [top, Top.cap, Nat.add_assoc]
  | 4 =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    cases l <;> simp [top, Top.cap, Nat.add_assoc]
  | 5 =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    · simp [top, Top.cap, Nat.add_assoc]
    cases l <;> simp [top, Top.cap, Nat.add_assoc]
  | k + 6 =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    · simp [top, Top.cap]
    · simp [top, Top.cap, Nat.add_assoc]
    have ord : Descending l := tail_sorted (tail_sorted (tail_sorted (tail_sorted h)))
    have hs := sum_take_le l (l.headD 0) (k + 2) (fun _ hu => le_head ord hu)
    simp only [top, Top.cap, List.headD_cons, List.tail_cons, List.take_succ_cons, List.sum_cons]
    omega

theorem ordered_sum_le_cap {l picked : List Nat} (h : Descending l) (hs : picked <+ l) :
    picked.sum ≤ (top l).cap picked.length :=
  Nat.le_trans (picked_sum_le_take hs h) (take_le_cap l h picked.length)

/-- Path-count semantics, newest vertex first. The arity is the length of
the predecessor sublist, so distinct occurrences give distinct edges. -/
inductive OrderedProgram : List Nat → Nat → Prop where
  | init : OrderedProgram [1] 0
  | addStep {l picked : List Nat} {m : Nat}
      (prior : OrderedProgram l m) (choice : picked <+ l)
      (nonempty : picked ≠ []) (ordered : l.headD 0 ≤ picked.sum) :
      OrderedProgram (picked.sum :: l) (m + picked.length)

theorem OrderedProgram.sorted {l : List Nat} {m : Nat} (p : OrderedProgram l m) :
    Descending l := by
  induction p with
  | init => simp [Descending]
  | addStep _ _ _ h ih =>
    exact List.pairwise_cons.mpr ⟨fun _ hu => Nat.le_trans (le_head ih hu) h, ih⟩

private theorem gauge_bound {l : List Nat} {m : Nat} (p : OrderedProgram l m) :
    11 ^ m * (top l).gauge ≤ 14 ^ m * 207875 := by
  induction p with
  | init => decide
  | @addStep l picked m prior choice nonempty _ ih =>
    have hd : 0 < picked.length := by
      cases picked with
      | nil => contradiction
      | cons _ _ => simp
    have hs := ordered_sum_le_cap prior.sorted choice
    have hstep := (top l).step (top_sorted prior.sorted) hd hs
    change 11 ^ (m + picked.length) * ((top l).push picked.sum).gauge ≤
      14 ^ (m + picked.length) * 207875
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
    calc
      _ ≤ 11 ^ m * (14 ^ picked.length * (top l).gauge) :=
        Nat.mul_le_mul_left _ hstep
      _ = 14 ^ picked.length * (11 ^ m * (top l).gauge) := by ac_rfl
      _ ≤ 14 ^ picked.length * (14 ^ m * 207875) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-- The envelope is valid for all budgets and arbitrary indegrees. -/
theorem OrderedProgram.capacity_bound {l : List Nat} {m : Nat} (p : OrderedProgram l m) :
    11 ^ m * l.headD 0 ≤ 14 ^ m := by
  have h := Nat.le_trans (Nat.mul_le_mul_left (11 ^ m) ((top l).A_le)) (gauge_bound p)
  change 11 ^ m * (207875 * l.headD 0) ≤ 14 ^ m * 207875 at h
  have h' : 207875 * (11 ^ m * l.headD 0) ≤ 207875 * 14 ^ m := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  omega

private theorem extend_bound {k m n : Nat} (h : 11 ^ m * k ≤ 14 ^ m)
    (hle : m ≤ n) : 11 ^ n * k ≤ 14 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (11 ^ (m + d) * k) * 11 := by ac_rfl
      _ ≤ (14 ^ (m + d)) * 11 := Nat.mul_le_mul_right _ ih
      _ ≤ (14 ^ (m + d)) * 14 := Nat.mul_le_mul_left _ (by decide)

theorem below_1143_at_29 {l : List Nat} {m : Nat} (p : OrderedProgram l m) (hm : m ≤ 29) :
    l.headD 0 < 1143 := by
  have upper := extend_bound p.capacity_bound hm
  by_cases h : l.headD 0 < 1143
  · exact h
  · have low := Nat.mul_le_mul_left (11 ^ 29) (Nat.le_of_not_gt h)
    exact False.elim ((by decide : ¬ (11 ^ 29 * 1143 ≤ 14 ^ 29)) (Nat.le_trans low upper))

end DagFormal
