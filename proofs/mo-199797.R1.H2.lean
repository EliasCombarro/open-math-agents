import OMAReductions.R_mo_199797_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Finite-length counting reduction for the NFA growth-rate question mo-199797.

The final theorem consumes a polynomial-time implementation of the
fixed-length counter and rounding. The file proves the structural bounds,
the approximation guarantee and the transfer of success probability.
-/

namespace OMAGrowth

open OMA.S_mo_199797 Filter
open scoped Topology

variable {α σ : Type*}

/-- Turn a list of a specified length into its tuple of letters. -/
def wordTuple {m : ℕ} (x : List α) (h : x.length = m) : Fin m → α :=
  fun i => x.get (Fin.cast h.symm i)

theorem ofFn_wordTuple {m : ℕ} (x : List α) (h : x.length = m) :
    List.ofFn (wordTuple x h) = x := by
  subst m
  change List.ofFn x.get = x
  exact List.ofFn_get x

theorem path_append {A : NFA α σ} {p q r : σ} {x y : List α}
    (P : A.Path p q x) (Q : A.Path q r y) :
    Nonempty (A.Path p r (x ++ y)) := by
  induction P with
  | nil => simpa using Nonempty.intro Q
  | cons t s u a z h T ih =>
    obtain ⟨U⟩ := ih Q
    exact ⟨NFA.Path.cons t s r a (z ++ y) h U⟩

/-- A state is useful when it is reachable from an initial state and can reach a final state. -/
def useful {A : NFA α σ} (p : σ) : Prop :=
  (∃ i ∈ A.start, ∃ u, Nonempty (A.Path i p u)) ∧
  (∃ f ∈ A.accept, ∃ v, Nonempty (A.Path p f v))

theorem path_flatten_of_loops {A : NFA α σ} {p : σ} (xs : List (List α))
    (h : ∀ x ∈ xs, Nonempty (A.Path p p x)) :
    Nonempty (A.Path p p xs.flatten) := by
  induction xs with
  | nil => exact ⟨NFA.Path.nil p⟩
  | cons x xs ih =>
    obtain ⟨P⟩ := h x (by simp)
    obtain ⟨Q⟩ := ih (fun y hy => h y (by simp [hy]))
    exact path_append P Q

theorem length_flatten_eq (xs : List (List α)) (m : ℕ)
    (h : ∀ x ∈ xs, List.length x = m) :
    xs.flatten.length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

theorem flatten_injective_of_lengths (xs ys : List (List α)) (m : ℕ)
    (hx : ∀ x ∈ xs, List.length x = m) (hy : ∀ y ∈ ys, List.length y = m)
    (hlen : xs.length = ys.length) (hflat : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x.length = y.length := (hx x (by simp)).trans (hy y (by simp)).symm
      have hsplit : x = y ∧ xs.flatten = ys.flatten :=
        List.append_inj (by simpa only [List.flatten_cons] using hflat) hxy
      exact congrArg₂ List.cons hsplit.1
        (ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb]))
          (by simpa using hlen) hsplit.2)

/-- Fixed-length loop labels at a useful state can be concatenated with a fixed
prefix and suffix to yield distinct accepted words. -/
theorem loop_code_count (A : InputNFA) (p : Fin A.stateCount)
    {β : Type*} [Fintype β] (m : ℕ) (code : β → List (Fin A.alphabetSize))
    (hlen : ∀ b, (code b).length = m) (hinj : Function.Injective code)
    (hloop : ∀ b, Nonempty (A.toNFA.Path p p (code b))) (hp : useful (A := A.toNFA) p) :
    ∃ c : ℕ, ∀ t : ℕ, Fintype.card β ^ t ≤ wordCount A (c + t * m) := by
  classical
  obtain ⟨⟨i, hi, u, ⟨P⟩⟩, ⟨f, hf, v, ⟨Q⟩⟩⟩ := hp
  refine ⟨u.length + v.length, fun t => ?_⟩
  let words (w : Fin t → β) := List.ofFn (code ∘ w)
  have each (w : Fin t → β) (x : List (Fin A.alphabetSize)) (hx : x ∈ words w) :
      ∃ j : Fin t, x = code (w j) := by
    simpa [words, List.mem_ofFn, eq_comm] using hx
  have lens (w : Fin t → β) : ∀ x ∈ words w, List.length x = m := by
    intro x hx
    obtain ⟨j, rfl⟩ := each w x hx
    exact hlen _
  let longWord (w : Fin t → β) := u ++ (words w).flatten ++ v
  have longLen (w : Fin t → β) : (longWord w).length = u.length + v.length + t * m := by
    simp only [longWord, List.length_append,
      length_flatten_eq (words w) m (lens w), words, List.length_ofFn]
    omega
  have accepts (w : Fin t → β) : longWord w ∈ A.toNFA.accepts := by
    obtain ⟨R⟩ := path_flatten_of_loops (words w) (by
      intro x hx
      obtain ⟨j, rfl⟩ := each w x hx
      exact hloop _)
    obtain ⟨S⟩ := path_append P R
    exact NFA.accepts_iff_exists_path.2 ⟨i, hi, f, hf, path_append S Q⟩
  let encode (w : Fin t → β) :
      {x : Fin (u.length + v.length + t * m) → Fin A.alphabetSize //
        List.ofFn x ∈ A.toNFA.accepts} :=
    ⟨wordTuple (longWord w) (longLen w), by
      rw [ofFn_wordTuple]
      exact accepts w⟩
  have injective : Function.Injective encode := by
    intro a b hab
    have h : longWord a = longWord b := by
      simpa [encode, ofFn_wordTuple] using congrArg (fun w => List.ofFn w.val) hab
    have hflat : (words a).flatten = (words b).flatten := by
      simpa [longWord] using h
    have hwords := flatten_injective_of_lengths (words a) (words b) m (lens a) (lens b)
      (by simp [words]) hflat
    have hcodes : code ∘ a = code ∘ b := List.ofFn_injective hwords
    funext j
    exact hinj (congrFun hcodes j)
  simpa [wordCount, Fintype.card_fun] using Fintype.card_le_of_injective encode injective

theorem wordCount_le_alphabet_pow (A : InputNFA) (N : ℕ) :
    wordCount A N ≤ A.alphabetSize ^ N := by
  classical
  simpa [wordCount, Fintype.card_fun] using
    (Fintype.card_le_of_injective
      (fun w : {w : Fin N → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts} => w.val)
      Subtype.val_injective)


/-- The positive-length sequence whose limsup defines the growth rate. -/
noncomputable def rootCount (A : InputNFA) (n : ℕ) : ℝ :=
  (wordCount A (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))

theorem rootCount_nonneg (A : InputNFA) (n : ℕ) : 0 ≤ rootCount A n :=
  Real.rpow_nonneg (by positivity) _

theorem rpow_root_pow (a : ℝ) (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    (a ^ n) ^ (1 / (n : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem rootCount_le_alphabet (A : InputNFA) (n : ℕ) :
    rootCount A n ≤ (A.alphabetSize : ℝ) := by
  have hc : (wordCount A (n + 1) : ℝ) ≤ (A.alphabetSize : ℝ) ^ (n + 1) := by
    exact_mod_cast wordCount_le_alphabet_pow A (n + 1)
  have hr := Real.rpow_le_rpow (by positivity) hc
    (show 0 ≤ (1 / ((n : ℝ) + 1)) by positivity)
  change (wordCount A (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ _
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp] at hr ⊢
  rw [rpow_root_pow _ (by positivity) (Nat.succ_pos n)] at hr
  exact hr

theorem rootCount_bdd (A : InputNFA) : IsBoundedUnder (· ≤ ·) atTop (rootCount A) :=
  ⟨(A.alphabetSize : ℝ), eventually_map.mpr (Eventually.of_forall (rootCount_le_alphabet A))⟩

theorem growthRate_nonneg (A : InputNFA) : 0 ≤ growthRate A := by
  change 0 ≤ limsup (rootCount A) atTop
  refine le_limsup_of_le (rootCount_bdd A) (fun b hb => ?_)
  obtain ⟨n, hn⟩ := hb.exists
  exact (rootCount_nonneg A n).trans hn

theorem growthRate_le_alphabet (A : InputNFA) : growthRate A ≤ (A.alphabetSize : ℝ) := by
  change limsup (rootCount A) atTop ≤ (A.alphabetSize : ℝ)
  apply limsup_le_of_le
  · exact IsCoboundedUnder.of_frequently_ge (Frequently.of_forall (rootCount_nonneg A))
  · exact Eventually.of_forall (rootCount_le_alphabet A)

theorem growth_ge_of_repeated_blocks (A : InputNFA) {b c m : ℕ} (hm : 0 < m)
    (h : ∀ t : ℕ, b ^ t ≤ wordCount A (c + t * m)) :
    (b : ℝ) ^ (1 / (m : ℝ)) ≤ growthRate A := by
  by_cases hb : b = 0
  · have he : (1 / (m : ℝ)) ≠ 0 := by positivity
    rw [hb, Nat.cast_zero, Real.zero_rpow he]
    exact growthRate_nonneg A
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hm' : (m : ℝ) ≠ 0 := by positivity
  let index (n : ℕ) := c + (n + 1) * m - 1
  have hindex (n : ℕ) : index n + 1 = c + (n + 1) * m := by
    dsimp [index]
    have hpos : 0 < (n + 1) * m := Nat.mul_pos (by omega) hm
    omega
  have htop : Tendsto index atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    change n ≤ index n
    have hmul : n + 1 ≤ (n + 1) * m := Nat.le_mul_of_pos_right _ hm
    have := hindex n
    omega
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr :
      Tendsto (fun n : ℕ => 1 / ((c : ℝ) / ((n : ℝ) + 1) + (m : ℝ)))
        atTop (𝓝 (1 / (m : ℝ))) := by
    have hsum : Tendsto (fun n : ℕ => (c : ℝ) * (1 / ((n : ℝ) + 1)) + (m : ℝ))
      atTop (𝓝 (m : ℝ)) := by
      simpa using (tendsto_const_nhds.mul hinv).add
        (tendsto_const_nhds (x := (m : ℝ)))
    have hquot := (tendsto_const_nhds (x := (1 : ℝ))).div hsum hm'
    change Tendsto (fun n : ℕ => 1 / ((c : ℝ) * (1 / ((n : ℝ) + 1)) + (m : ℝ)))
      atTop (𝓝 (1 / (m : ℝ))) at hquot
    simpa only [mul_one_div] using hquot
  let g (n : ℕ) := (b : ℝ) ^ (1 / ((c : ℝ) / ((n : ℝ) + 1) + (m : ℝ)))
  have hlim : Tendsto g atTop (𝓝 ((b : ℝ) ^ (1 / (m : ℝ)))) :=
    (Real.continuousAt_const_rpow hb').tendsto.comp hr
  have hcompare (n : ℕ) : g n ≤ rootCount A (index n) := by
    have hx := h (n + 1)
    rw [← hindex] at hx
    have hx' : (b : ℝ) ^ (n + 1) ≤ (wordCount A (index n + 1) : ℝ) := by
      exact_mod_cast hx
    have hh := Real.rpow_le_rpow (by positivity) hx'
      (show 0 ≤ 1 / ((index n : ℝ) + 1) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ (b : ℝ) by positivity)] at hh
    have hi : ((index n : ℝ) + 1) = (c : ℝ) + ((n : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast hindex n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hs : (c : ℝ) / ((n : ℝ) + 1) + (m : ℝ) ≠ 0 := by positivity
    have ht : (c : ℝ) + ((n : ℝ) + 1) * (m : ℝ) ≠ 0 := by positivity
    have he : ((n + 1 : ℕ) : ℝ) * (1 / ((index n : ℝ) + 1)) =
        1 / ((c : ℝ) / ((n : ℝ) + 1) + (m : ℝ)) := by
      rw [hi, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [he] at hh
    exact hh
  change _ ≤ limsup (rootCount A) atTop
  refine le_limsup_of_le (rootCount_bdd A) (fun a ha => ?_)
  exact le_of_tendsto hlim ((htop.eventually ha).mono fun n hn => (hcompare n).trans hn)

/-- The size of any codebook of length-m loop labels at a useful state is at
most the growth rate raised to the m-th power. -/
theorem loop_code_le_growth_pow (A : InputNFA) (p : Fin A.stateCount)
    {β : Type*} [Fintype β] {m : ℕ} (hm : 0 < m)
    (code : β → List (Fin A.alphabetSize))
    (hlen : ∀ b, (code b).length = m) (hinj : Function.Injective code)
    (hloop : ∀ b, Nonempty (A.toNFA.Path p p (code b))) (hp : useful (A := A.toNFA) p) :
    (Fintype.card β : ℝ) ≤ growthRate A ^ m := by
  obtain ⟨c, h⟩ := loop_code_count A p m code hlen hinj hloop hp
  have hr := growth_ge_of_repeated_blocks A hm h
  have hp := pow_le_pow_left₀ (by positivity) hr m
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / (m : ℝ)) * (m : ℝ) = 1 by field_simp, Real.rpow_one] at hp
  exact hp


theorem path_suffix_of_mem_supp {A : NFA α σ} [DecidableEq σ] {p q : σ} {x : List α}
    (P : A.Path p q x) {r : σ} (hr : r ∈ P.supp) :
    ∃ y, y.length ≤ x.length ∧ Nonempty (A.Path r q y) := by
  induction P with
  | nil p =>
    have he : r = p := by simpa using hr
    subst r
    exact ⟨[], Nat.le_refl _, ⟨NFA.Path.nil _⟩⟩
  | cons t p q a x hp P ih =>
    have he : r = p ∨ r ∈ P.supp := by simpa using hr
    rcases he with rfl | h
    · exact ⟨a :: x, Nat.le_refl _, ⟨NFA.Path.cons t r q a x hp P⟩⟩
    · obtain ⟨y, hy, Q⟩ := ih h
      exact ⟨y, hy.trans (Nat.le_succ _), Q⟩

theorem path_shorter_or_length_le_card_supp {A : NFA α σ} [DecidableEq σ]
    {p q : σ} {x : List α} (P : A.Path p q x) :
    x.length + 1 ≤ P.supp.card ∨
      ∃ y, y.length < x.length ∧ Nonempty (A.Path p q y) := by
  induction P with
  | nil => simp
  | cons t p q a x hp P ih =>
    by_cases h : p ∈ P.supp
    · right
      obtain ⟨y, hy, Q⟩ := path_suffix_of_mem_supp P h
      exact ⟨y, Nat.lt_succ_of_le hy, Q⟩
    rcases ih with hbound | ⟨y, hy, ⟨Q⟩⟩
    · left
      simp only [List.length_cons, NFA.Path.supp, Finset.singleton_union,
        Finset.card_insert_of_notMem h]
      omega
    · right
      exact ⟨a :: y, Nat.succ_lt_succ hy, ⟨NFA.Path.cons t p q a y hp Q⟩⟩

/-- Every reachable state can be reached along a path of length at most
the number of states minus one. -/
theorem bounded_return_word {A : NFA α σ} [Fintype σ] {p q : σ}
    (h : ∃ x, Nonempty (A.Path p q x)) :
    ∃ x, x.length ≤ Fintype.card σ - 1 ∧ Nonempty (A.Path p q x) := by
  classical
  have hex : ∃ n : ℕ, ∃ x, x.length = n ∧ Nonempty (A.Path p q x) := by
    obtain ⟨x, h⟩ := h
    exact ⟨x.length, x, rfl, h⟩
  obtain ⟨x, hx, ⟨P⟩⟩ := Nat.find_spec hex
  rcases path_shorter_or_length_le_card_supp P with hp | ⟨y, hy, Q⟩
  · have hs : P.supp.card ≤ Fintype.card σ := Finset.card_le_univ _
    exact ⟨x, by omega, ⟨P⟩⟩
  · exact False.elim ((Nat.find_min hex (show y.length < Nat.find hex by omega)) ⟨y, rfl, Q⟩)

/-- The predicate that a word labels a path within a useful strongly connected component. -/
def internalAt (A : InputNFA) (p q : Fin A.stateCount) (x : List (Fin A.alphabetSize)) : Prop :=
  useful (A := A.toNFA) p ∧
    (∃ y, Nonempty (A.toNFA.Path q p y)) ∧ Nonempty (A.toNFA.Path p q x)

/-- Distinct length-m word labels of paths within useful strongly connected components. -/
noncomputable def internalCount (A : InputNFA) (m : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Fin m → Fin A.alphabetSize // ∃ p q, internalAt A p q (List.ofFn w)}

theorem internalAt_card_le (A : InputNFA) (p q : Fin A.stateCount) (m : ℕ) (hm : 0 < m)
    (hA : 1 ≤ growthRate A) (fin : Fintype
      {w : Fin m → Fin A.alphabetSize // internalAt A p q (List.ofFn w)}) :
    (Fintype.card {w : Fin m → Fin A.alphabetSize // internalAt A p q (List.ofFn w)} : ℝ) ≤
      growthRate A ^ (m + (A.stateCount - 1)) := by
  classical
  let β := {w : Fin m → Fin A.alphabetSize // internalAt A p q (List.ofFn w)}
  change (Fintype.card β : ℝ) ≤ _
  by_cases hn : Nonempty β
  · obtain ⟨w⟩ := hn
    have hp := w.property.1
    obtain ⟨y, hy, ⟨Q⟩⟩ := bounded_return_word w.property.2.1
    have hy' : y.length ≤ A.stateCount - 1 := by simpa using hy
    let code (w : β) := List.ofFn w.val ++ y
    have hlen (w : β) : (code w).length = m + y.length := by simp [code]
    have hinj : Function.Injective code := by
      intro x z h
      apply Subtype.ext
      exact List.ofFn_injective (List.append_cancel_right h)
    have hloop (w : β) : Nonempty (A.toNFA.Path p p (code w)) := by
      obtain ⟨P⟩ := w.property.2.2
      exact path_append P Q
    exact (loop_code_le_growth_pow A p (by omega) code hlen hinj hloop hp).trans
      (pow_le_pow_right₀ hA (by omega))
  · have : IsEmpty β := not_nonempty_iff.mp hn
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    positivity

/-- The upper finite-length bound for the number of internal word labels. -/
theorem internalCount_le (A : InputNFA) {m : ℕ} (hm : 0 < m) (hA : 1 ≤ growthRate A) :
    (internalCount A m : ℝ) ≤ (A.stateCount : ℝ) ^ 2 *
      growthRate A ^ (m + (A.stateCount - 1)) := by
  classical
  let Q := Fin A.stateCount
  let W := Fin m → Fin A.alphabetSize
  let Part (pq : Q × Q) := {w : W // internalAt A pq.1 pq.2 (List.ofFn w)}
  let All := {w : W // ∃ p q, internalAt A p q (List.ofFn w)}
  let choosePair (w : All) : Σ pq, Part pq := by
    let p := w.property.choose
    let q := w.property.choose_spec.choose
    exact ⟨(p, q), ⟨w.val, w.property.choose_spec.choose_spec⟩⟩
  have hinj : Function.Injective choosePair := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun u : Σ pq, Part pq => u.2.val) h
  have hn := Fintype.card_le_of_injective choosePair hinj
  have hcast : (internalCount A m : ℝ) ≤ (Fintype.card (Σ pq, Part pq) : ℝ) := by
    exact_mod_cast hn
  rw [Fintype.card_sigma, Nat.cast_sum] at hcast
  refine hcast.trans ?_
  calc
    (∑ pq : Q × Q, (Fintype.card (Part pq) : ℝ)) ≤
        ∑ _ : Q × Q, growthRate A ^ (m + (A.stateCount - 1)) := by
      apply Finset.sum_le_sum
      intro pq _
      exact internalAt_card_le A pq.1 pq.2 m hm hA _
    _ = (A.stateCount : ℝ) ^ 2 * growthRate A ^ (m + (A.stateCount - 1)) := by
      simp [Q, pow_two, nsmul_eq_mul]


/-- A path supplies its intermediate states in input order. -/
theorem states_of_path {A : NFA α σ} {p q : σ} {x : List α} (P : A.Path p q x) :
    ∃ state : ℕ → σ, state 0 = p ∧ state x.length = q ∧
      ∀ i : ℕ, ∀ hi : i < x.length, state (i + 1) ∈ A.step (state i) x[i] := by
  induction P with
  | nil p =>
    exact ⟨fun _ => p, rfl, rfl, fun i hi => False.elim (by simp at hi)⟩
  | cons t p q a x hp P ih =>
    obtain ⟨next, hn, hq, hs⟩ := ih
    let state : ℕ → σ
      | 0 => p
      | n + 1 => next n
    refine ⟨state, rfl, hq, ?_⟩
    intro i hi
    cases i with
    | zero => simpa only [state, hn, List.getElem_cons_zero] using hp
    | succ j =>
      have hj : j < x.length := Nat.lt_of_succ_lt_succ hi
      simpa only [state, List.getElem_cons_succ] using hs j hj

/-- The word read on a specified interval of a list of letters. -/
def intervalWord (w : List α) (i length : ℕ) (h : i + length ≤ w.length) : List α :=
  List.ofFn fun j : Fin length => w[i + j.val]'(by have := j.isLt; omega)

theorem path_interval {A : NFA α σ} (w : List α) (state : ℕ → σ)
    (hs : ∀ i : ℕ, ∀ hi : i < w.length, state (i + 1) ∈ A.step (state i) w[i])
    (i length : ℕ) (h : i + length ≤ w.length) :
    Nonempty (A.Path (state i) (state (i + length)) (intervalWord w i length h)) := by
  induction length generalizing i with
  | zero =>
    simpa [intervalWord] using Nonempty.intro (NFA.Path.nil (M := A) (state i))
  | succ n ih =>
    have hi : i < w.length := by omega
    have he : i + 1 + n = i + (n + 1) := by omega
    have h' : i + 1 + n ≤ w.length := he.le.trans h
    obtain ⟨P⟩ := ih (i + 1) h'
    have hw : intervalWord w i (n + 1) h = w[i] :: intervalWord w (i + 1) n h' := by
      simp only [intervalWord, List.ofFn_succ, Fin.val_zero, Nat.add_zero]
      congr 1
      apply List.ofFn_inj.mpr
      funext j
      apply congrArg (fun k : Fin w.length => w.get k)
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [hw, ← he]
    exact ⟨NFA.Path.cons _ _ _ _ _ (hs i hi) P⟩

/-- Block i among the full length-m blocks of a length-N word. -/
def blockTuple {N : ℕ} (m : ℕ) (w : Fin N → α) (i : Fin (N / m)) : Fin m → α :=
  fun j => w ⟨i.val * m + j.val, by
    calc
      i.val * m + j.val < (i.val + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ (N / m) * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
      _ ≤ N := Nat.div_mul_le_self _ _⟩

/-- The final incomplete block of a length-N word. -/
def tailTuple {N : ℕ} (m : ℕ) (w : Fin N → α) : Fin (N % m) → α :=
  fun j => w ⟨(N / m) * m + j.val, by
    have ht : (N / m) * m + N % m = N := by
      rw [Nat.mul_comm (N / m), Nat.div_add_mod]
    exact (Nat.add_lt_add_left j.isLt _).trans_le ht.le⟩

/-- Equal full blocks and equal tails determine a word. -/
theorem eq_of_blocks_tail {N m : ℕ} (hm : 0 < m) {w z : Fin N → α}
    (hb : blockTuple m w = blockTuple m z) (ht : tailTuple m w = tailTuple m z) : w = z := by
  funext j
  by_cases hf : j.val / m < N / m
  · have he : j.val / m * m + j.val % m = j.val := by
      rw [Nat.mul_comm (j.val / m), Nat.div_add_mod]
    let i : Fin (N / m) := ⟨j.val / m, hf⟩
    let k : Fin m := ⟨j.val % m, Nat.mod_lt _ hm⟩
    have h := congrFun (congrFun hb i) k
    have hidx : (⟨i.val * m + k.val, by rw [he]; exact j.isLt⟩ : Fin N) = j := Fin.ext he
    simpa only [blockTuple, hidx] using h
  · have hbase : (N / m) * m ≤ j.val := by
      have h := Nat.mul_le_mul_right m (Nat.le_of_not_gt hf)
      have hj := Nat.div_mul_le_self j.val m
      exact h.trans hj
    have hN : (N / m) * m + N % m = N := by
      rw [Nat.mul_comm (N / m), Nat.div_add_mod]
    let k : Fin (N % m) := ⟨j.val - (N / m) * m, by have := j.isLt; omega⟩
    have he : (N / m) * m + k.val = j.val := by dsimp [k]; omega
    have h := congrFun ht k
    have hidx : (⟨(N / m) * m + k.val, by rw [he]; exact j.isLt⟩ : Fin N) = j := Fin.ext he
    simpa only [tailTuple, hidx] using h

/-- A full block is good exactly when it labels an internal path. -/
def goodBlock (A : InputNFA) {m : ℕ} (w : Fin m → Fin A.alphabetSize) : Prop :=
  ∃ p q, internalAt A p q (List.ofFn w)

theorem bad_block_card_le (A : InputNFA) {N : ℕ} (m : ℕ)
    (w : Fin N → Fin A.alphabetSize) (hw : List.ofFn w ∈ A.toNFA.accepts)
    (fintype : Fintype {i : Fin (N / m) // ¬goodBlock A (blockTuple m w i)}) :
    Fintype.card {i : Fin (N / m) // ¬goodBlock A (blockTuple m w i)} ≤ A.stateCount := by
  classical
  obtain ⟨p, hp, q, hq, ⟨P⟩⟩ := NFA.accepts_iff_exists_path.1 hw
  obtain ⟨state, hs0, hsend, hstep⟩ := states_of_path P
  rw [List.length_ofFn] at hsend
  have seg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
      ∃ x, Nonempty (A.toNFA.Path (state i) (state j) x) := by
    have h : i + (j - i) ≤ (List.ofFn w).length := by
      simp only [List.length_ofFn]
      omega
    have he : i + (j - i) = j := by omega
    refine ⟨intervalWord (List.ofFn w) i (j - i) h, ?_⟩
    simpa only [he] using path_interval (List.ofFn w) state hstep i (j - i) h
  have hboundary (i : Fin (N / m)) : (i.val + 1) * m ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)).trans (Nat.div_mul_le_self _ _)
  have stepBlock (i : Fin (N / m)) : Nonempty
      (A.toNFA.Path (state (i.val * m)) (state ((i.val + 1) * m))
        (List.ofFn (blockTuple m w i))) := by
    have he : i.val * m + m = (i.val + 1) * m := by simp [Nat.add_mul]
    have h : i.val * m + m ≤ (List.ofFn w).length := by
      rw [he, List.length_ofFn]
      exact hboundary i
    unfold blockTuple
    simpa only [intervalWord, List.getElem_ofFn, he] using
      path_interval (List.ofFn w) state hstep (i.val * m) m h
  have huse (i : Fin (N / m)) : useful (A := A.toNFA) (state (i.val * m)) := by
    have hle : i.val * m ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.le_succ i.val)).trans (hboundary i)
    obtain ⟨x, hx⟩ := seg 0 (i.val * m) (Nat.zero_le _) hle
    obtain ⟨y, hy⟩ := seg (i.val * m) N hle le_rfl
    rw [hs0] at hx
    rw [hsend] at hy
    exact ⟨⟨p, hp, x, hx⟩, ⟨q, hq, y, hy⟩⟩
  let map (i : {i : Fin (N / m) // ¬goodBlock A (blockTuple m w i)}) :=
    state (i.val.val * m)
  have hconflict (i j : Fin (N / m)) (hij : i < j)
      (hstate : state (i.val * m) = state (j.val * m)) : goodBlock A (blockTuple m w i) := by
    have hle : (i.val + 1) * m ≤ j.val * m :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij)
    have hj : j.val * m ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.le_succ j.val)).trans (hboundary j)
    obtain ⟨x, hx⟩ := seg ((i.val + 1) * m) (j.val * m) hle hj
    rw [← hstate] at hx
    exact ⟨_, _, huse i, ⟨x, hx⟩, stepBlock i⟩
  have hinj : Function.Injective map := by
    intro i j he
    change state (i.val.val * m) = state (j.val.val * m) at he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (i.property (hconflict i.val j.val h he))
    · exact Subtype.ext h
    · exact False.elim (j.property (hconflict j.val i.val h he.symm))
  simpa using Fintype.card_le_of_injective map hinj


/-- A word split into blocks with at most d exceptions can be encoded by its
good blocks, a padded list of exception positions and labels, and its tail. -/
theorem card_le_of_bounded_exceptions {V Γ T : Type*}
    [Fintype V] [Fintype Γ] [Fintype T] (good : Γ → Prop) [DecidablePred good]
    {t d : ℕ} (blocks : V → Fin t → Γ) (tail : V → T) (default : {a : Γ // good a})
    (bounded : ∀ w : V, Fintype.card {i : Fin t // ¬ good (blocks w i)} ≤ d)
    (determined : ∀ x y : V, blocks x = blocks y → tail x = tail y → x = y) :
    Fintype.card V ≤ Fintype.card {a : Γ // good a} ^ t *
      (Fintype.card (Fin t) * Fintype.card Γ + 1) ^ d * Fintype.card T := by
  classical
  let Bad (w : V) := {i : Fin t // ¬good (blocks w i)}
  let slot (w : V) (i : Bad w) : Fin d :=
    Fin.castLE (bounded w) (Fintype.equivFin (Bad w) i)
  have slotInj (w : V) : Function.Injective (slot w) := by
    intro i j e
    apply (Fintype.equivFin (Bad w)).injective
    apply Fin.ext
    exact congrArg (fun k : Fin d => k.val) e
  let exceptional (w : V) (j : Fin d) : Option (Fin t × Γ) :=
    if h : ∃ i, slot w i = j then
      some (h.choose.val, blocks w h.choose.val)
    else none
  have exceptional_at (w : V) (i : Bad w) :
      exceptional w (slot w i) = some (i.val, blocks w i.val) := by
    have h : ∃ j, slot w j = slot w i := ⟨i, rfl⟩
    have he : h.choose = i := slotInj w h.choose_spec
    simp [exceptional, dif_pos h, he]
  have exceptional_recovers (w : V) (j : Fin d) (i : Fin t) (a : Γ)
      (h : exceptional w j = some (i, a)) : blocks w i = a := by
    by_cases ht : ∃ k, slot w k = j
    · simp only [exceptional, dif_pos ht] at h
      have hpair : (ht.choose.val, blocks w ht.choose.val) = (i, a) := Option.some.inj h
      have hi := congrArg Prod.fst hpair
      have ha := congrArg Prod.snd hpair
      change ht.choose.val = i at hi
      rw [← hi]
      exact ha
    · simp [exceptional, dif_neg ht] at h
  let goodLabels (w : V) (i : Fin t) : {a : Γ // good a} :=
    if h : good (blocks w i) then ⟨blocks w i, h⟩ else default
  let encode (w : V) :
      (Fin t → {a : Γ // good a}) × (Fin d → Option (Fin t × Γ)) × T :=
    (goodLabels w, exceptional w, tail w)
  have hinj : Function.Injective encode := by
    intro x y h
    apply determined x y
    · funext i
      have hgood : goodLabels x i = goodLabels y i :=
        congrFun (congrArg Prod.fst h) i
      have hbad : exceptional x = exceptional y := congrArg (fun w => w.2.1) h
      by_cases hx : good (blocks x i)
      · by_cases hy : good (blocks y i)
        · simpa only [goodLabels, dif_pos hx, dif_pos hy, Subtype.mk.injEq] using hgood
        · have hr := exceptional_at y ⟨i, hy⟩
          rw [← hbad] at hr
          exact exceptional_recovers x _ i _ hr
      · have hr := exceptional_at x ⟨i, hx⟩
        rw [hbad] at hr
        exact (exceptional_recovers y _ i _ hr).symm
    · exact congrArg (fun w => w.2.2) h
  simpa [Fintype.card_fun, add_comm, mul_assoc] using Fintype.card_le_of_injective encode hinj

theorem wordCount_le_blocks (A : InputNFA) (N m : ℕ) (hm : 0 < m)
    (hgood : 0 < internalCount A m) :
    wordCount A N ≤ internalCount A m ^ (N / m) *
      ((N / m) * A.alphabetSize ^ m + 1) ^ A.stateCount * A.alphabetSize ^ (N % m) := by
  classical
  let V := {w : Fin N → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts}
  let Γ := Fin m → Fin A.alphabetSize
  have hcard : Fintype.card {a : Γ // goodBlock A a} = internalCount A m := by
    unfold internalCount
    exact Fintype.card_congr (Equiv.refl {a : Γ // goodBlock A a})
  have hc : 0 < Fintype.card {a : Γ // goodBlock A a} := hcard ▸ hgood
  let default : {a : Γ // goodBlock A a} := Classical.choice (Fintype.card_pos_iff.mp hc)
  let blocks (w : V) := blockTuple m w.val
  let tail (w : V) := tailTuple m w.val
  have hbound : ∀ w : V, Fintype.card {i : Fin (N / m) // ¬ goodBlock A (blocks w i)} ≤
      A.stateCount := fun w => bad_block_card_le A m w.val w.property _
  have hdet (x y : V) (hb : blocks x = blocks y) (ht : tail x = tail y) : x = y :=
    Subtype.ext (eq_of_blocks_tail hm hb ht)
  simpa [Fintype.card_fun, Γ, V, wordCount, hcard] using
    card_le_of_bounded_exceptions (goodBlock A) blocks tail default hbound hdet


theorem rootCount_cobdd (A : InputNFA) : IsCoboundedUnder (· ≤ ·) atTop (rootCount A) :=
  IsCoboundedUnder.of_frequently_ge (Frequently.of_forall (rootCount_nonneg A))

theorem growthRate_zero_of_eventually_zero (A : InputNFA)
    (h : ∀ᶠ n : ℕ in atTop, wordCount A (n + 1) = 0) : growthRate A = 0 := by
  have hbound : growthRate A ≤ 0 := by
    change limsup (rootCount A) atTop ≤ 0
    apply limsup_le_of_le (rootCount_cobdd A)
    filter_upwards [h] with n hn
    have he : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    simp only [rootCount, hn, Nat.cast_zero, Real.zero_rpow he, le_refl]
  exact le_antisymm hbound (growthRate_nonneg A)

theorem growthRate_zero_of_internalCount_zero (A : InputNFA) {m : ℕ} (hm : 0 < m)
    (hzero : internalCount A m = 0) : growthRate A = 0 := by
  classical
  have hbad (x : Fin m → Fin A.alphabetSize) : ¬goodBlock A x := by
    intro hx
    have hp : 0 < internalCount A m := by
      unfold internalCount
      exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
    omega
  have hempty (N : ℕ) (hN : A.stateCount + 1 ≤ N / m) : wordCount A N = 0 := by
    unfold wordCount
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    let embed (i : Fin (N / m)) : {i : Fin (N / m) // ¬goodBlock A (blockTuple m w i)} :=
      ⟨i, hbad _⟩
    have hc := Fintype.card_le_of_injective embed
      (show Function.Injective embed from fun i j h => congrArg Subtype.val h)
    have hb := bad_block_card_le A m w hw (by infer_instance)
    simp only [Fintype.card_fin] at hc
    omega
  apply growthRate_zero_of_eventually_zero
  filter_upwards [eventually_ge_atTop ((A.stateCount + 1) * m)] with n hn
  apply hempty
  exact (Nat.le_div_iff_mul_le hm).2 (by omega)

theorem rpow_root_mul_pow (a : ℝ) (ha : 0 ≤ a) (d : ℕ) (x : ℝ) :
    (a ^ d) ^ x = (a ^ x) ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha,
    Real.rpow_natCast]

theorem tendsto_polynomial_factor_root (C : ℝ) (hC : 0 < C) (d : ℕ) :
    Tendsto (fun n : ℕ => (C * ((n : ℝ) + 1) ^ d) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have hone : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hC' : Tendsto (fun n : ℕ => C ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hC.ne').tendsto.comp hone
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    change (n : ℝ) ≤ (n : ℝ) + 1
    linarith
  have hX : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp htop
  have hlim := hC'.mul (hX.pow d)
  have hfun (n : ℕ) : (C * ((n : ℝ) + 1) ^ d) ^ (1 / ((n : ℝ) + 1)) =
      C ^ (1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1))) ^ d := by
    rw [Real.mul_rpow hC.le (by positivity), rpow_root_mul_pow _ (by positivity)]
  simpa only [hfun, one_pow, mul_one] using hlim

theorem growthRate_le_of_polynomial_bound (A : InputNFA) {C b : ℝ} (hC : 0 < C)
    (hb : 0 ≤ b) (d : ℕ)
    (hc : ∀ n : ℕ, (wordCount A (n + 1) : ℝ) ≤
      C * ((n : ℝ) + 1) ^ d * b ^ (n + 1)) : growthRate A ≤ b := by
  have hroot (n : ℕ) : rootCount A n ≤
      (C * ((n : ℝ) + 1) ^ d) ^ (1 / ((n : ℝ) + 1)) * b := by
    unfold rootCount
    have h := Real.rpow_le_rpow (by positivity) (hc n)
      (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp,
      rpow_root_pow b hb (Nat.succ_pos n)] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hlim :
      Tendsto (fun n : ℕ => (C * ((n : ℝ) + 1) ^ d) ^ (1 / ((n : ℝ) + 1)) * b)
        atTop (𝓝 b) := by
    simpa using (tendsto_polynomial_factor_root C hC d).mul
      (tendsto_const_nhds (x := b))
  change limsup (rootCount A) atTop ≤ b
  apply (limsup_le_iff' (rootCount_cobdd A) (rootCount_bdd A)).2
  intro q hq
  exact (hlim.eventually (Iio_mem_nhds hq)).mono fun n hn => (hroot n).trans (le_of_lt hn)

theorem growthRate_le_internalCount_root (A : InputNFA) {m : ℕ} (hm : 0 < m) :
    growthRate A ≤ (internalCount A m : ℝ) ^ (1 / (m : ℝ)) := by
  by_cases hk : A.alphabetSize = 0
  · have hz : growthRate A ≤ 0 := by simpa [hk] using growthRate_le_alphabet A
    exact hz.trans (Real.rpow_nonneg (by positivity) _)
  by_cases hz : internalCount A m = 0
  · rw [growthRate_zero_of_internalCount_zero A hm hz]
    positivity
  let K : ℝ := A.alphabetSize
  let B : ℝ := internalCount A m
  let b : ℝ := B ^ (1 / (m : ℝ))
  let C : ℝ := (K ^ m + 1) ^ A.stateCount * K ^ m
  have hK : 1 ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hC : 0 < C := by
    have hk' : 0 < K := zero_lt_one.trans_le hK
    dsimp [C]
    positivity
  apply growthRate_le_of_polynomial_bound A hC (Real.rpow_nonneg (zero_le_one.trans hB) _)
    A.stateCount
  intro n
  let N := n + 1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hm').2
    exact_mod_cast Nat.div_mul_le_self N m
  have hbnd : B ^ (N / m) ≤ b ^ N := by
    change B ^ (N / m) ≤ (B ^ (1 / (m : ℝ))) ^ N
    rw [← Real.rpow_natCast B (N / m), ← Real.rpow_natCast (B ^ (1 / (m : ℝ))) N,
      ← Real.rpow_mul (zero_le_one.trans hB)]
    apply Real.rpow_le_rpow_of_exponent_le hB
    convert hdiv using 1
    ring
  have hpoly : (↑(N / m) : ℝ) * K ^ m + 1 ≤ (K ^ m + 1) * ((n : ℝ) + 1) := by
    have hNm : (↑(N / m) : ℝ) ≤ (n : ℝ) + 1 := by
      rw [show (n : ℝ) + 1 = (N : ℝ) by simp [N]]
      exact_mod_cast Nat.div_le_self N m
    have he : 0 ≤ K ^ m := pow_nonneg (zero_le_one.trans hK) _
    calc
      (↑(N / m) : ℝ) * K ^ m + 1 ≤ ((n : ℝ) + 1) * K ^ m + 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hNm he) _
      _ ≤ (K ^ m + 1) * ((n : ℝ) + 1) := by nlinarith
  have htail : K ^ (N % m) ≤ K ^ m :=
    pow_le_pow_right₀ hK (Nat.le_of_lt (Nat.mod_lt _ hm))
  have hcounts := wordCount_le_blocks A N m hm (Nat.pos_of_ne_zero hz)
  have hcast : (wordCount A N : ℝ) ≤
      B ^ (N / m) * ((↑(N / m) : ℝ) * K ^ m + 1) ^ A.stateCount * K ^ (N % m) := by
    dsimp [B, K]
    exact_mod_cast hcounts
  refine hcast.trans ?_
  calc
    B ^ (N / m) * ((↑(N / m) : ℝ) * K ^ m + 1) ^ A.stateCount * K ^ (N % m)
      ≤ b ^ N * (((K ^ m + 1) * ((n : ℝ) + 1)) ^ A.stateCount) * K ^ m := by
        have hK' := zero_le_one.trans hK
        have hB' := zero_le_one.trans hB
        have hb' : 0 ≤ b := Real.rpow_nonneg hB' _
        gcongr
    _ = C * ((n : ℝ) + 1) ^ A.stateCount * b ^ (n + 1) := by
        dsimp [C, N]
        rw [mul_pow]
        ring

/-- The finite-length sandwich in the growth-rate reduction. -/
theorem finite_length_sandwich (A : InputNFA) {m : ℕ} (hm : 0 < m)
    (hA : 1 ≤ growthRate A) :
    growthRate A ^ m ≤ (internalCount A m : ℝ) ∧
    (internalCount A m : ℝ) ≤ (A.stateCount : ℝ) ^ 2 *
      growthRate A ^ (m + (A.stateCount - 1)) := by
  refine ⟨?_, internalCount_le A hm hA⟩
  have h := pow_le_pow_left₀ (growthRate_nonneg A) (growthRate_le_internalCount_root A hm) m
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast ((internalCount A m : ℝ) ^ (1 / (m : ℝ))) m,
    ← Real.rpow_mul (by positivity),
    show (1 / (m : ℝ)) * (m : ℝ) = 1 by field_simp, Real.rpow_one] at h
  exact h


/-- The NFA formed by retaining edges inside strongly connected components and
marking every useful state initial and final. -/
noncomputable def internalAutomaton (A : InputNFA) : InputNFA := by
  classical
  exact
    { stateCount := A.stateCount
      alphabetSize := A.alphabetSize
      initial := fun p => decide (useful (A := A.toNFA) p)
      final := fun p => decide (useful (A := A.toNFA) p)
      transition := fun p a q => decide (A.transition p a q = true ∧
        ∃ x, Nonempty (A.toNFA.Path q p x)) }

theorem mem_internal_step (A : InputNFA) (p q : Fin A.stateCount)
    (a : Fin A.alphabetSize) :
    q ∈ (internalAutomaton A).toNFA.step p a ↔
      A.transition p a q = true ∧ ∃ x, Nonempty (A.toNFA.Path q p x) := by
  change (internalAutomaton A).transition p a q = true ↔ _
  simp only [internalAutomaton, decide_eq_true_eq]

theorem mem_internal_start (A : InputNFA) (p : Fin A.stateCount) :
    p ∈ (internalAutomaton A).toNFA.start ↔ useful (A := A.toNFA) p := by
  change (internalAutomaton A).initial p = true ↔ _
  simp only [internalAutomaton, decide_eq_true_eq]

theorem mem_internal_accept (A : InputNFA) (p : Fin A.stateCount) :
    p ∈ (internalAutomaton A).toNFA.accept ↔ useful (A := A.toNFA) p := by
  change (internalAutomaton A).final p = true ↔ _
  simp only [internalAutomaton, decide_eq_true_eq]

theorem internal_path_of_return (A : InputNFA) {p q : Fin A.stateCount}
    {x : List (Fin A.alphabetSize)} (P : A.toNFA.Path p q x)
    (hret : ∃ y, Nonempty (A.toNFA.Path q p y)) :
    Nonempty ((internalAutomaton A).toNFA.Path p q x) := by
  induction P with
  | nil p => exact ⟨NFA.Path.nil p⟩
  | cons t p q a x hp P ih =>
    obtain ⟨y, ⟨Q⟩⟩ := hret
    have hback : ∃ v, Nonempty (A.toNFA.Path t p v) :=
      ⟨x ++ y, path_append P Q⟩
    have hstep : t ∈ (internalAutomaton A).toNFA.step p a :=
      (mem_internal_step A p t a).2 ⟨hp, hback⟩
    have edge : A.toNFA.Path p t [a] :=
      NFA.Path.cons t p t a [] hp (NFA.Path.nil t)
    obtain ⟨R⟩ := ih ⟨y ++ [a], path_append Q edge⟩
    exact ⟨NFA.Path.cons t p q a x hstep R⟩

theorem path_and_return_of_internal (A : InputNFA)
    {p q : Fin A.stateCount} {x : List (Fin A.alphabetSize)}
    (P : (internalAutomaton A).toNFA.Path p q x) :
    Nonempty (A.toNFA.Path p q x) ∧ ∃ y, Nonempty (A.toNFA.Path q p y) := by
  induction P with
  | nil p => exact ⟨⟨NFA.Path.nil p⟩, [], ⟨NFA.Path.nil p⟩⟩
  | cons t p q a x hp P ih =>
    have hstep := (mem_internal_step A p t a).1 hp
    obtain ⟨hex, v, ⟨R⟩⟩ := hstep
    obtain ⟨⟨Q⟩, y, ⟨S⟩⟩ := ih
    exact ⟨⟨NFA.Path.cons t p q a x hex Q⟩, y ++ v, path_append S R⟩

theorem internal_accepts_iff (A : InputNFA) (x : List (Fin A.alphabetSize)) :
    x ∈ (internalAutomaton A).toNFA.accepts ↔ ∃ p q, internalAt A p q x := by
  constructor
  · intro h
    obtain ⟨p, hp, q, _, ⟨P⟩⟩ := NFA.accepts_iff_exists_path.1 h
    have hu := (mem_internal_start A p).1 hp
    have hpath := path_and_return_of_internal A P
    exact ⟨p, q, hu, hpath.2, hpath.1⟩
  · rintro ⟨p, q, hp, ⟨y, ⟨Q⟩⟩, ⟨P⟩⟩
    have hq : useful (A := A.toNFA) q := by
      obtain ⟨⟨i, hi, u, ⟨R⟩⟩, ⟨f, hf, v, ⟨S⟩⟩⟩ := hp
      exact ⟨⟨i, hi, u ++ x, path_append R P⟩, ⟨f, hf, y ++ v, path_append Q S⟩⟩
    apply NFA.accepts_iff_exists_path.2
    refine ⟨p, ?_, q, ?_, internal_path_of_return A P ⟨y, ⟨Q⟩⟩⟩
    · exact (mem_internal_start A p).2 hp
    · exact (mem_internal_accept A q).2 hq

/-- The finite-length statistic is a word count of an NFA on the same states. -/
theorem internalCount_eq_wordCount (A : InputNFA) (m : ℕ) :
    internalCount A m = wordCount (internalAutomaton A) m := by
  classical
  unfold internalCount wordCount
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight (fun w => (internal_accepts_iff A (List.ofFn w)).symm))


/-- Relative accuracy 1/4 for the finite count suffices once the block length
makes the fixed multiplicative factors small after taking roots. -/
theorem estimate_from_internal_count (A : InputNFA) {m : ℕ} (hm : 0 < m)
    (hA : 1 ≤ growthRate A) {ε estimate : ℝ} (hε : 0 ≤ ε)
    (hscale : 2 * (A.stateCount : ℝ) ^ 2 *
        (A.alphabetSize : ℝ) ^ (A.stateCount - 1) ≤ (1 + ε) ^ m)
    (htwo : (2 : ℝ) ≤ (1 + ε) ^ m)
    (hLower : (3 / 4 : ℝ) * internalCount A m ≤ estimate)
    (hUpper : estimate ≤ (5 / 4 : ℝ) * internalCount A m) :
    |estimate ^ (1 / (m : ℝ)) - growthRate A| ≤ ε * growthRate A := by
  let growth := growthRate A
  let σ := 1 + ε
  have hgrowth : 0 ≤ growth := zero_le_one.trans hA
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hroot : 0 ≤ 1 / (m : ℝ) := by positivity
  have hest : 0 ≤ estimate := (by positivity : 0 ≤ (3 / 4 : ℝ) * internalCount A m).trans hLower
  obtain ⟨hcount₁, hcount₂⟩ := finite_length_sandwich A hm hA
  have hlo : (growth / σ) ^ m ≤ estimate := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hσ _)).2
    have h' : (3 / 4 : ℝ) * growth ^ m ≤ estimate :=
      (mul_le_mul_of_nonneg_left hcount₁ (by norm_num)).trans hLower
    change (2 : ℝ) ≤ σ ^ m at htwo
    calc
      growth ^ m ≤ (3 / 4 : ℝ) * growth ^ m * 2 := by
        linarith [pow_nonneg hgrowth m]
      _ ≤ estimate * σ ^ m :=
        mul_le_mul h' htwo (by norm_num) hest
  have hhi : estimate ≤ (σ * growth) ^ m := by
    have hpow : growth ^ (A.stateCount - 1) ≤ (A.alphabetSize : ℝ) ^ (A.stateCount - 1) :=
      pow_le_pow_left₀ hgrowth (growthRate_le_alphabet A) _
    have hfac :
        (5 / 4 : ℝ) * (A.stateCount : ℝ) ^ 2 * growth ^ (A.stateCount - 1) ≤
          2 * (A.stateCount : ℝ) ^ 2 * (A.alphabetSize : ℝ) ^ (A.stateCount - 1) := by
      gcongr; norm_num
    change _ ≤ σ ^ m at hscale
    calc
      estimate ≤ (5 / 4 : ℝ) * internalCount A m := hUpper
      _ ≤ (5 / 4 : ℝ) * ((A.stateCount : ℝ) ^ 2 * growth ^ (m + (A.stateCount - 1))) :=
        mul_le_mul_of_nonneg_left hcount₂ (by norm_num)
      _ = ((5 / 4 : ℝ) * (A.stateCount : ℝ) ^ 2 * growth ^ (A.stateCount - 1)) * growth ^ m := by
        rw [pow_add]
        ring
      _ ≤ σ ^ m * growth ^ m := mul_le_mul_of_nonneg_right (hfac.trans hscale) (pow_nonneg hgrowth _)
      _ = (σ * growth) ^ m := (mul_pow _ _ _).symm
  have hrlo := Real.rpow_le_rpow (pow_nonneg (div_nonneg hgrowth hσ.le) _) hlo hroot
  rw [rpow_root_pow _ (div_nonneg hgrowth hσ.le) hm] at hrlo
  have hrhi := Real.rpow_le_rpow hest hhi hroot
  rw [rpow_root_pow _ (mul_nonneg hσ.le hgrowth) hm] at hrhi
  have hb : growth * (1 - ε) ≤ growth / σ := by
    apply (le_div_iff₀ hσ).2
    dsimp [σ]
    nlinarith [mul_nonneg hgrowth (sq_nonneg ε)]
  apply abs_le.mpr
  constructor
  · have hh := hb.trans hrlo
    change -(ε * growth) ≤ estimate ^ (1 / (m : ℝ)) - growth
    linarith
  · change estimate ^ (1 / (m : ℝ)) - growth ≤ ε * growth
    dsimp [σ] at hrhi
    linarith

/-- An explicit polynomial block length for inverse relative accuracy k. -/
def approximationLength (A : InputNFA) (k : ℕ) : ℕ :=
  k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))

theorem approximationLength_pos (A : InputNFA) {k : ℕ} (hk : 0 < k) :
    0 < approximationLength A k := by
  unfold approximationLength
  positivity

theorem approximationLength_scale (A : InputNFA) {k : ℕ} (hk : 0 < k) :
    (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ approximationLength A k ∧
    2 * (A.stateCount : ℝ) ^ 2 * (A.alphabetSize : ℝ) ^ (A.stateCount - 1) ≤
      (1 + 1 / (k : ℝ)) ^ approximationLength A k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hbase : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
    have hn : (-2 : ℝ) ≤ 1 / (k : ℝ) :=
      (by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)
    have hb := one_add_mul_le_pow hn k
    rw [show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp] at hb
    norm_num at hb ⊢
    exact hb
  let N := 1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1)
  have hs : (2 : ℝ) ^ N ≤ (1 + 1 / (k : ℝ)) ^ approximationLength A k := by
    unfold approximationLength
    change _ ≤ (1 + 1 / (k : ℝ)) ^ (k * N)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hbase N
  constructor
  · apply le_trans _ hs
    have hn : 1 ≤ N := by dsimp [N]; omega
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn
  · apply le_trans _ hs
    have hstates : (A.stateCount : ℝ) ≤ (2 : ℝ) ^ A.stateCount := by
      exact_mod_cast (Nat.lt_two_pow_self (n := A.stateCount)).le
    have hletters : (A.alphabetSize : ℝ) ≤ (2 : ℝ) ^ A.alphabetSize := by
      exact_mod_cast (Nat.lt_two_pow_self (n := A.alphabetSize)).le
    calc
      2 * (A.stateCount : ℝ) ^ 2 * (A.alphabetSize : ℝ) ^ (A.stateCount - 1)
        ≤ 2 * ((2 : ℝ) ^ A.stateCount) ^ 2 *
            ((2 : ℝ) ^ A.alphabetSize) ^ (A.stateCount - 1) := by gcongr
      _ = (2 : ℝ) ^ N := by
        have he : ((2 : ℝ) ^ A.stateCount) ^ 2 = ((2 : ℝ) ^ 2) ^ A.stateCount := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm A.stateCount 2]
        simp only [N, pow_add, pow_mul, pow_one, he]

/-- A single fixed-length count with relative error 1/4 gives a growth
estimate of relative error at most 1/k before dyadic rounding. -/
theorem one_count_estimates_growth (A : InputNFA) {k : ℕ} (hk : 0 < k)
    (hA : 1 ≤ growthRate A) {estimate : ℝ}
    (hLower : (3 / 4 : ℝ) * wordCount (internalAutomaton A) (approximationLength A k) ≤ estimate)
    (hUpper : estimate ≤ (5 / 4 : ℝ) * wordCount (internalAutomaton A) (approximationLength A k)) :
    |estimate ^ (1 / (approximationLength A k : ℝ)) - growthRate A| ≤
      growthRate A / (k : ℝ) := by
  obtain ⟨htwo, hscale⟩ := approximationLength_scale A hk
  rw [← internalCount_eq_wordCount] at hLower hUpper
  have h := estimate_from_internal_count A (approximationLength_pos A hk) hA
    (show 0 ≤ 1 / (k : ℝ) by positivity) hscale htwo hLower hUpper
  simpa [div_eq_mul_inv, mul_comm] using h


theorem one_le_growthRate_of_internalCount_pos (A : InputNFA) {m : ℕ} (hm : 0 < m)
    (h : 0 < internalCount A m) : 1 ≤ growthRate A := by
  classical
  unfold internalCount at h
  obtain ⟨⟨w, p, q, hp, ⟨y, ⟨Q⟩⟩, ⟨P⟩⟩⟩ := Fintype.card_pos_iff.mp h
  let code (_ : Unit) := List.ofFn w ++ y
  have hlen (u : Unit) : (code u).length = m + y.length := by simp [code]
  have hloop (u : Unit) : Nonempty (A.toNFA.Path p p (code u)) := path_append P Q
  obtain ⟨c, hc⟩ := loop_code_count A p (m + y.length) code hlen
    (fun _ _ _ => Subsingleton.elim _ _) hloop hp
  have hlo := growth_ge_of_repeated_blocks A (by omega : 0 < m + y.length) hc
  simpa using hlo

/-- A length-one count in the derived NFA detects the zero-growth case. -/
theorem growthRate_zero_iff_internal_wordCount_one_zero (A : InputNFA) :
    growthRate A = 0 ↔ wordCount (internalAutomaton A) 1 = 0 := by
  rw [← internalCount_eq_wordCount]
  constructor
  · intro h
    by_contra hn
    have hlo := one_le_growthRate_of_internalCount_pos A (by norm_num : 0 < 1)
      (Nat.pos_of_ne_zero hn)
    rw [h] at hlo
    norm_num at hlo
  · exact growthRate_zero_of_internalCount_zero A (by norm_num)

/-- The half-error estimate leaves enough room for absolute dyadic rounding. -/
theorem rounded_count_estimates_growth (A : InputNFA) {k : ℕ} (hk : 0 < k)
    (hA : 1 ≤ growthRate A) {estimate output : ℝ}
    (hLower : (3 / 4 : ℝ) * wordCount (internalAutomaton A) (approximationLength A (2 * k))
      ≤ estimate)
    (hUpper : estimate ≤ (5 / 4 : ℝ) *
      wordCount (internalAutomaton A) (approximationLength A (2 * k)))
    (hround : |output - estimate ^ (1 / (approximationLength A (2 * k) : ℝ))|
      ≤ 1 / (2 * (k : ℝ))) :
    |output - growthRate A| ≤ growthRate A / (k : ℝ) := by
  have h := one_count_estimates_growth A (by omega : 0 < 2 * k) hA hLower hUpper
  have h' : |estimate ^ (1 / (approximationLength A (2 * k) : ℝ)) - growthRate A|
      ≤ growthRate A / (2 * (k : ℝ)) := by simpa using h
  have h'' : 1 / (2 * (k : ℝ)) ≤ growthRate A / (2 * (k : ℝ)) :=
    div_le_div_of_nonneg_right hA (by positivity)
  calc
    |output - growthRate A| ≤
        |output - estimate ^ (1 / (approximationLength A (2 * k) : ℝ))| +
        |estimate ^ (1 / (approximationLength A (2 * k) : ℝ)) - growthRate A| :=
      abs_sub_le _ _ _
    _ ≤ growthRate A / (2 * (k : ℝ)) + growthRate A / (2 * (k : ℝ)) :=
      add_le_add (hround.trans h'') h'
    _ = growthRate A / (k : ℝ) := by ring


end OMAGrowth

open OMA.S_mo_199797 OMAGrowth

theorem OMA.solution : OMA.R_mo_199797_R1.H2 := by
  classical
  intro A k hk u B m e z h
  have hB : B = internalAutomaton A := by
    dsimp only [B,u,internalAutomaton,useful]
    congr 1
    all_goals try (funext p; apply congrArg (fun d => @decide _ d); exact Subsingleton.elim _ _)
  have hm : m = approximationLength A (2*k) := rfl
  rw [hB,hm] at h
  by_cases hz : wordCount (internalAutomaton A) 1 = 0
  · rw [if_pos hz] at h
    rw [h,(growthRate_zero_iff_internal_wordCount_one_zero A).2 hz]
    simp
  · rw [if_neg hz] at h
    have hp : 0 < internalCount A 1 := by
      rw [internalCount_eq_wordCount]
      exact Nat.pos_of_ne_zero hz
    have hg := one_le_growthRate_of_internalCount_pos A (by norm_num) hp
    exact rounded_count_estimates_growth A (by omega) hg h.1 h.2.1 h.2.2

