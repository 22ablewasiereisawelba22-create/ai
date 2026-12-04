import Lean

/-!
The positional Fibonacci construction. A state lists vertices in reverse
creation order, labeled by their path counts. A predecessor selection uses
distinct occurrences of labels, so equal path counts do not create parallel
edges.
-/

namespace DAGConstruction

inductive Picks : List Nat → List Nat → Prop where
  | empty (state : List Nat) : Picks [] state
  | skip (x : Nat) {p s : List Nat} : Picks p s → Picks p (x :: s)
  | take (x : Nat) {p s : List Nat} : Picks p s → Picks (x :: p) (x :: s)

private theorem Picks.singleton {s : List Nat} {x : Nat} (hx : x ∈ s) : Picks [x] s := by
  induction s with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with heq | hmem
    · subst y
      exact .take x (.empty ys)
    · exact .skip y (ih hmem)

/-- Each step creates a vertex whose incoming edges are exactly the selected occurrences. -/
inductive Builds : List Nat → List Nat → Nat → Prop where
  | done (state : List Nat) : Builds state state 0
  | add {s f p : List Nat} {cost : Nat} :
      Picks p s → p ≠ [] → Builds (p.sum :: s) f cost → Builds s f (p.length + cost)

private theorem Builds.one {s p : List Nat} (hs : Picks p s) (hp : p ≠ []) :
    Builds s (p.sum :: s) p.length :=
  .add hs hp (.done (p.sum :: s))

private theorem Builds.trans {s t f : List Nat} {a b : Nat}
    (h : Builds s t a) (g : Builds t f b) : Builds s f (a + b) := by
  induction h with
  | done => simpa using g
  | add hp hn _ ih => simpa only [Nat.add_assoc] using Builds.add hp hn (ih g)

private theorem Builds.keeps {s f : List Nat} {cost : Nat} (h : Builds s f cost) :
    ∀ x, x ∈ s → x ∈ f := by
  induction h with
  | done => exact fun _ hx => hx
  | add _ _ _ ih => exact fun x hx => ih x (List.mem_cons_of_mem _ hx)

private theorem Builds.suffix {s f : List Nat} {cost : Nat} (h : Builds s f cost) :
    ∃ added : List Nat, f = added ++ s := by
  induction h with
  | done => exact ⟨[], rfl⟩
  | @add _ _ p _ _ _ _ ih =>
    obtain ⟨added, hAdded⟩ := ih
    exact ⟨added ++ [p.sum], by simpa only [List.append_assoc, List.cons_append, List.nil_append]
      using hAdded⟩

def Bounded (s f : List Nat) (cap : Nat) : Prop := ∃ cost, cost ≤ cap ∧ Builds s f cost

private theorem Bounded.trans {s t f : List Nat} {a b : Nat}
    (h : Bounded s t a) (g : Bounded t f b) : Bounded s f (a + b) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, g⟩ := g
  exact ⟨u + v, Nat.add_le_add hu hv, h.trans g⟩

private theorem Bounded.keeps {s f : List Nat} {cap : Nat} (h : Bounded s f cap) :
    ∀ x, x ∈ s → x ∈ f := by
  obtain ⟨_, _, hb⟩ := h
  exact hb.keeps

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacci (n + 1) + fibonacci n

@[simp] theorem fibonacci_zero : fibonacci 0 = 0 := by rw [fibonacci]
@[simp] theorem fibonacci_one : fibonacci 1 = 1 := by rw [fibonacci]
theorem fibonacci_step (n : Nat) :
    fibonacci (n + 2) = fibonacci (n + 1) + fibonacci n := by rw [fibonacci]

private theorem fibonacci_succ_pos (n : Nat) : 0 < fibonacci (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < fibonacci (n + 2)
    rw [fibonacci_step]
    omega

private theorem base_ge (n : Nat) : 2 ≤ fibonacci (n + 4) := by
  have h1 : 1 ≤ fibonacci (n + 3) := fibonacci_succ_pos (n + 2)
  have h2 : 1 ≤ fibonacci (n + 2) := fibonacci_succ_pos (n + 1)
  rw [fibonacci_step (n + 2)]
  exact Nat.add_le_add h1 h2

/-- `digitTable n` has the labels `n+1, n, ..., 1, 1`. The last `1` is the source. -/
private def digitTail : Nat → List Nat
  | 0 => [1]
  | n + 1 => (n + 1) :: digitTail n

private def digitTable (n : Nat) : List Nat := (n + 1) :: digitTail n

private theorem digitTail_one (n : Nat) : 1 ∈ digitTail n := by
  induction n with
  | zero => simp [digitTail]
  | succ n ih => exact List.mem_cons_of_mem _ ih

private theorem digitTable_mem (n d : Nat) (hp : 0 < d) (hd : d ≤ n + 1) :
    d ∈ digitTable n := by
  induction n with
  | zero =>
    have heq : d = 1 := by omega
    simp [heq, digitTable, digitTail]
  | succ n ih =>
    change d ∈ (n + 2) :: digitTable n
    by_cases h : d = n + 2
    · subst d
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem digitTable_build (n : Nat) : Builds [1] (digitTable n) (1 + 2 * n) := by
  induction n with
  | zero =>
    change Builds [1] [1, 1] 1
    exact Builds.one (Picks.take 1 (.empty [])) (by simp)
  | succ n ih =>
    have h : Picks [n + 1, 1] (digitTable n) := .take _ (Picks.singleton (digitTail_one n))
    have hNext : Builds (digitTable n) (digitTable (n + 1)) 2 :=
      Builds.one h (by simp)
    simpa only [Nat.mul_succ, Nat.add_assoc] using ih.trans hNext

private theorem sum_pair {a b : Nat} {s : List Nat} :
    Builds (a :: b :: s) ((a + b) :: a :: b :: s) 2 :=
  Builds.one (.take _ (.take _ (.empty s))) (by simp)

private theorem ladder (n j x : Nat) (s : List Nat) :
    ∃ t : List Nat, (∀ d, d ∈ s → d ∈ t) ∧
      Builds (fibonacci (j + 1) * x :: fibonacci j * x :: s)
        (fibonacci (j + n + 1) * x :: fibonacci (j + n) * x :: t) (2 * n) := by
  induction n generalizing j s with
  | zero => exact ⟨s, (fun _ h => h), .done _⟩
  | succ n ih =>
    have hStep : Builds (fibonacci (j + 1) * x :: fibonacci j * x :: s)
        (fibonacci (j + 2) * x :: fibonacci (j + 1) * x :: fibonacci j * x :: s) 2 := by
      rw [fibonacci_step j, Nat.add_mul]
      exact sum_pair
    obtain ⟨t, hKeeps, hRest⟩ := ih (j + 1) (fibonacci j * x :: s)
    have hLeft : j + 1 + n + 1 = j + (n + 1) + 1 := by omega
    have hRight : j + 1 + n = j + (n + 1) := by omega
    rw [hLeft, hRight] at hRest
    refine ⟨t, fun d h => hKeeps d (List.mem_cons_of_mem _ h), ?_⟩
    simpa [Nat.mul_succ, Nat.add_comm] using hStep.trans hRest

private theorem final_step (a b d : Nat) (s : List Nat) (hd : d = 0 ∨ d ∈ s) :
    Bounded (a :: b :: s) ((a + b + d) :: a :: b :: s) 3 := by
  rcases hd with hZero | hMem
  · subst d
    exact ⟨2, by decide, sum_pair⟩
  · have h : Picks [a, b, d] (a :: b :: s) := .take a (.take b (Picks.singleton hMem))
    refine ⟨3, by decide, ?_⟩
    simpa [List.sum_cons, Nat.add_assoc] using Builds.one h (by simp)

/-- For `r=n+4`, a single positional digit costs at most `2*r-2` edges. -/
theorem fibonacci_block (n x d : Nat) (s : List Nat) (hx : x ∈ s)
    (hd : d = 0 ∨ d ∈ s) :
    ∃ t : List Nat, Bounded s ((fibonacci (n + 4) * x + d) :: t) (2 * n + 6) := by
  have hCopy : Builds s (x :: s) 1 := Builds.one (Picks.singleton hx) (by simp)
  have hDouble : Builds (x :: s) ((x + x) :: x :: s) 2 :=
    Builds.one (.take x (Picks.singleton hx)) (by simp)
  have hInit : Builds s (fibonacci 3 * x :: fibonacci 2 * x :: s) 3 := by
    have hf3 : fibonacci 3 = 2 := by decide
    have hf2 : fibonacci 2 = 1 := by decide
    have hMult : 2 * x = x + x := by rw [show (2 : Nat) = 1 + 1 by rfl, Nat.add_mul, Nat.one_mul]
    simpa only [hf3, hf2, hMult, Nat.one_mul] using hCopy.trans hDouble
  obtain ⟨u, hKeeps, hLadder⟩ := ladder n 2 x s
  have hTop : 2 + n + 1 = n + 3 := by omega
  have hPrev : 2 + n = n + 2 := by omega
  rw [hTop, hPrev] at hLadder
  have hFinal := final_step (fibonacci (n + 3) * x) (fibonacci (n + 2) * x) d u
    (hd.imp id (hKeeps d))
  have hSum : fibonacci (n + 3) * x + fibonacci (n + 2) * x = fibonacci (n + 4) * x := by
    rw [fibonacci_step (n + 2), Nat.add_mul]
  rw [hSum] at hFinal
  refine ⟨fibonacci (n + 3) * x :: fibonacci (n + 2) * x :: u, ?_⟩
  have hFirst : Bounded s (fibonacci (n + 3) * x :: fibonacci (n + 2) * x :: u)
      (3 + 2 * n) := ⟨_, Nat.le_refl _, hInit.trans hLadder⟩
  have hc : 3 + 2 * n + 3 = 2 * n + 6 := by omega
  simpa only [hc] using hFirst.trans hFinal

def evalTail (base : Nat) : Nat → List Nat → Nat
  | x, [] => x
  | x, d :: ds => evalTail base (base * x + d) ds

private theorem evalTail_append (base x : Nat) (ds es : List Nat) :
    evalTail base x (ds ++ es) = evalTail base (evalTail base x ds) es := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (base * x + d)

private theorem evalTail_interval (base x : Nat) (ds : List Nat)
    (hDigits : ∀ d, d ∈ ds → d < base) :
    x * base ^ ds.length ≤ evalTail base x ds ∧
      evalTail base x ds < (x + 1) * base ^ ds.length := by
  induction ds generalizing x with
  | nil => simp [evalTail]
  | cons d ds ih =>
    have hd := hDigits d List.mem_cons_self
    obtain ⟨hLo, hHi⟩ := ih (base * x + d) (fun j hj => hDigits j (List.mem_cons_of_mem _ hj))
    change x * base ^ (ds.length + 1) ≤ evalTail base (base * x + d) ds ∧
      evalTail base (base * x + d) ds < (x + 1) * base ^ (ds.length + 1)
    have hAdvance : base * x + d + 1 ≤ base * (x + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    constructor
    · calc
        x * base ^ (ds.length + 1) = (base * x) * base ^ ds.length := by
          rw [Nat.pow_succ]
          ac_rfl
        _ ≤ (base * x + d) * base ^ ds.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ ≤ evalTail base (base * x + d) ds := hLo
    · calc
        evalTail base (base * x + d) ds < (base * x + d + 1) * base ^ ds.length := hHi
        _ ≤ (base * (x + 1)) * base ^ ds.length := Nat.mul_le_mul_right _ hAdvance
        _ = (x + 1) * base ^ (ds.length + 1) := by
          rw [Nat.pow_succ]
          ac_rfl

/-- Exact base-power bounds when the positional expansion has `ds.length + 1` digits. -/
theorem evalTail_digit_count (base lead : Nat) (ds : List Nat)
    (hLeadPos : 0 < lead) (hLead : lead < base) (hDigits : ∀ d, d ∈ ds → d < base) :
    base ^ ds.length ≤ evalTail base lead ds ∧
      evalTail base lead ds < base ^ (ds.length + 1) := by
  obtain ⟨hLo, hHi⟩ := evalTail_interval base lead ds hDigits
  constructor
  · calc
      base ^ ds.length = 1 * base ^ ds.length := (Nat.one_mul _).symm
      _ ≤ lead * base ^ ds.length := Nat.mul_le_mul_right _ hLeadPos
      _ ≤ evalTail base lead ds := hLo
  · calc
      evalTail base lead ds < (lead + 1) * base ^ ds.length := hHi
      _ ≤ base * base ^ ds.length := Nat.mul_le_mul_right _ hLead
      _ = base ^ (ds.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The digit table remains available throughout the processing of the digit list. -/
private theorem fold_blocks (n : Nat) (ds s : List Nat) (x : Nat) (hx : x ∈ s)
    (hDigits : ∀ d, d ∈ ds → d = 0 ∨ d ∈ s) :
    ∃ f : List Nat, Bounded s f (ds.length * (2 * n + 6)) ∧
      evalTail (fibonacci (n + 4)) x ds ∈ f := by
  induction ds generalizing s x with
  | nil => exact ⟨s, ⟨0, by simp, .done s⟩, hx⟩
  | cons d ds ih =>
    obtain ⟨t, ht⟩ := fibonacci_block n x d s hx (hDigits d List.mem_cons_self)
    have hRest : ∀ j, j ∈ ds → j = 0 ∨ j ∈ ((fibonacci (n + 4) * x + d) :: t) := by
      intro j hj
      exact (hDigits j (List.mem_cons_of_mem _ hj)).imp id (ht.keeps j)
    obtain ⟨f, hf, hfMem⟩ := ih _ _ List.mem_cons_self hRest
    refine ⟨f, ?_, hfMem⟩
    simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using ht.trans hf

/-- Edge budget for `1 + ds.length` base-`F_r` digits, with a nonzero leading digit.
    The target is an occurrence in the constructed graph, and all old vertex
    occurrences are preserved by each step. -/
theorem positional_bound (n lead : Nat) (ds : List Nat)
    (hLeadPos : 0 < lead) (hLead : lead < fibonacci (n + 4))
    (hDigits : ∀ d, d ∈ ds → d < fibonacci (n + 4)) :
    ∃ f : List Nat,
      Bounded [1] f
        (2 * fibonacci (n + 4) - 3 + ds.length * (2 * (n + 4) - 2)) ∧
      evalTail (fibonacci (n + 4)) lead ds ∈ f := by
  let base := fibonacci (n + 4)
  have hb : 2 ≤ base := base_ge n
  let s := digitTable (base - 2)
  have hLeadMem : lead ∈ s := digitTable_mem _ _ hLeadPos (by omega)
  have hTable : Builds [1] s (1 + 2 * (base - 2)) := digitTable_build _
  have hDigitsMem : ∀ d, d ∈ ds → d = 0 ∨ d ∈ s := by
    intro d hd
    have small := hDigits d hd
    by_cases hz : d = 0
    · exact Or.inl hz
    · exact Or.inr (digitTable_mem _ _ (by omega) (by omega))
  obtain ⟨f, hFold, hMem⟩ := fold_blocks n ds s lead hLeadMem hDigitsMem
  have hFull : Bounded [1] f ((1 + 2 * (base - 2)) + ds.length * (2 * n + 6)) :=
    (show Bounded [1] s _ from ⟨_, Nat.le_refl _, hTable⟩).trans hFold
  have hc : 1 + 2 * (base - 2) = 2 * base - 3 := by omega
  have hd : 2 * n + 6 = 2 * (n + 4) - 2 := by omega
  rw [hc, hd] at hFull
  exact ⟨f, hFull, hMem⟩

private theorem base_expansion (base K : Nat) (hb : 2 ≤ base) (hK : 0 < K) :
    ∃ (lead : Nat) (ds : List Nat), 0 < lead ∧ lead < base ∧
      (∀ d, d ∈ ds → d < base) ∧ evalTail base lead ds = K := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases hSmall : K < base
    · exact ⟨K, [], hK, hSmall, (by simp), rfl⟩
    · have hbPos : 0 < base := by omega
      have hRem := Nat.mod_lt K hbPos
      have hDivPos : 0 < K / base := by
        by_cases hZero : K / base = 0
        · have h := Nat.div_add_mod K base
          rw [hZero, Nat.mul_zero, Nat.zero_add] at h
          omega
        · exact Nat.zero_lt_of_ne_zero hZero
      have hDivLt := Nat.div_lt_self hK (show 1 < base by omega)
      obtain ⟨lead, ds, hPos, hLead, hDigits, hVal⟩ := ih (K / base) hDivLt hDivPos
      refine ⟨lead, ds ++ [K % base], hPos, hLead, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with h | h
        · exact hDigits d h
        · have heq : d = K % base := by simpa using h
          simpa only [heq] using hRem
      · rw [evalTail_append, hVal]
        exact Nat.div_add_mod K base

/-- Every positive target has a base-`F_r` representation and an ordered graph
    satisfying the positional budget. For `K > 1`, the target occurrence is
    distinct from the source because the source label is `1`. -/
theorem every_positive_target (r K : Nat) (hr : 4 ≤ r) (hK : 0 < K) :
    ∃ (lead : Nat) (ds f : List Nat), 0 < lead ∧ lead < fibonacci r ∧
      (∀ d, d ∈ ds → d < fibonacci r) ∧ evalTail (fibonacci r) lead ds = K ∧
      Bounded [1] f (2 * fibonacci r - 3 + ds.length * (2 * r - 2)) ∧ K ∈ f := by
  have heq : r - 4 + 4 = r := by omega
  have hb : 2 ≤ fibonacci r := by simpa only [heq] using base_ge (r - 4)
  obtain ⟨lead, ds, hPos, hLead, hDigits, hVal⟩ := base_expansion _ K hb hK
  have hLead' : lead < fibonacci (r - 4 + 4) := by simpa only [heq] using hLead
  have hDigits' : ∀ d, d ∈ ds → d < fibonacci (r - 4 + 4) := by
    simpa only [heq] using hDigits
  obtain ⟨f, hBound, hMem⟩ := positional_bound (r - 4) lead ds hPos hLead' hDigits'
  rw [heq] at hBound hMem
  exact ⟨lead, ds, f, hPos, hLead, hDigits, hVal, hBound, hVal ▸ hMem⟩

/-- The non-source vertex in this one-edge graph has path count `1`. -/
theorem target_one : Builds [1] [1, 1] 1 := digitTable_build 0

/-- Paper-form bound with `q` base-`F_r` digits and an explicitly non-source target.
    In `fresh ++ [1]`, the final singleton is the source and `fresh` consists
    precisely of all subsequently created vertices. -/
theorem every_target_graph (r K : Nat) (hr : 4 ≤ r) (hK : 0 < K) :
    ∃ (q : Nat) (fresh : List Nat),
      0 < q ∧ fibonacci r ^ (q - 1) ≤ K ∧ K < fibonacci r ^ q ∧
      Bounded [1] (fresh ++ [1]) (2 * fibonacci r - 3 + (q - 1) * (2 * r - 2)) ∧
      K ∈ fresh := by
  obtain ⟨lead, ds, f, hPos, hLead, hDigits, hVal, hBound, hMem⟩ :=
    every_positive_target r K hr hK
  obtain ⟨hLo, hHi⟩ := evalTail_digit_count (fibonacci r) lead ds hPos hLead hDigits
  rw [hVal] at hLo hHi
  by_cases hOne : K = 1
  · have hF : 2 ≤ fibonacci r := by
      have hIndex : r - 4 + 4 = r := by omega
      simpa only [hIndex] using base_ge (r - 4)
    refine ⟨ds.length + 1, [1], (by omega), hLo, hHi, ?_, by simp [hOne]⟩
    have hCap : 1 ≤ 2 * fibonacci r - 3 + ds.length * (2 * r - 2) := by omega
    exact ⟨1, hCap, target_one⟩
  · obtain ⟨cost, hCost, hBuild⟩ := hBound
    obtain ⟨fresh, hFresh⟩ := hBuild.suffix
    subst f
    have hx : K ∈ fresh := by
      rcases List.mem_append.mp hMem with yes | no
      · exact yes
      · exact False.elim (hOne (by simpa using no))
    exact ⟨ds.length + 1, fresh, (by omega), hLo, hHi, ⟨cost, hCost, hBuild⟩, hx⟩

#print axioms fibonacci_block
#print axioms evalTail_digit_count
#print axioms positional_bound
#print axioms every_positive_target
#print axioms target_one
#print axioms every_target_graph

end DAGConstruction
