module

@[expose] public section
namespace TwoCases

namespace Collatz

/-- 经典 Collatz 变换。偶数除以 2，奇数乘以 3 再加 1。 -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `iterate n k` 表示从 n 出发做 k 次变换的结果。第 0 步为 n 本身。 -/
def iterate (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => step (iterate n k)

end Collatz

/-- Collatz 猜想原命题。每个正整数经过有限次变换都能到达 1。 -/
def CollatzConjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, Collatz.iterate n k = 1

-- Orbit.lean
namespace Collatz

def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def run (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => T (run n k)

def grade (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => grade n k + run n k % 2

theorem run_add (n i j : Nat) :
    run n (i + j) = run (run n i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, run, ih, run]

theorem run_first (n k : Nat) : run n (k + 1) = run (T n) k := by
  rw [Nat.add_comm, run_add]
  rfl

end Collatz

-- Barrier.lean
namespace Collatz

theorem slope_lower (w k : Nat) : w * 3^(grade w k) ≤ 2^k * run w k := by
  induction k with
  | zero => simp [grade,run]
  | succ k ih =>
    rw [grade,run,Nat.pow_succ,Nat.mul_assoc (2^k)]
    rcases Nat.mod_two_eq_zero_or_one (run w k) with e|e
    · rw [e, Nat.add_zero,T,ite_eq_left e,show 2*(run w k/2) = run w k by omega]
      exact ih
    · rw [e,Nat.pow_succ,← Nat.mul_assoc,T,ite_eq_right (by omega : run w k % 2 ≠ 0)]
      apply Nat.le_trans (Nat.mul_le_mul_right 3 ih)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem grade_add (w i j : Nat) :
    grade w (i+j) = grade w i + grade (run w i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,grade,ih,run_add,grade,Nat.add_assoc]

end Collatz

-- Uniform.lean
namespace Collatz

theorem repeated_cycle {r p : Nat} (e : run r p = r) (n : Nat) :
    run r (p*n) = r ∧ grade r (p*n) = grade r p*n := by
  induction n with
  | zero => simp [run,grade]
  | succ n ih =>
    rw [Nat.mul_succ,grade_add,run_add,ih.1,ih.2,Nat.mul_succ]
    exact ⟨e,rfl⟩

end Collatz

-- HighPoints.lean
namespace Collatz

theorem grade_le (x k : Nat) : grade x k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => rw [grade]; omega

end Collatz

-- Records.lean
namespace Collatz

theorem prefix_shift (w d k i : Nat) (hi : i ≤ k) :
    run (w + 2^k*d) i = run w i + 2^(k-i) * (3^(grade w i)*d) := by
  induction i with
  | zero => simp [run,grade]
  | succ i ih =>
    have ek : k-i = k-(i+1)+1 := by omega
    rw [run,ih (by omega),ek,Nat.pow_succ,Nat.mul_comm (2^(k-(i+1))) 2,
      Nat.mul_assoc 2,run,grade]
    rcases Nat.mod_two_eq_zero_or_one (run w i) with e|e
    · rw [e,Nat.add_zero (grade w i)]
      unfold T
      split <;> omega
    · rw [e,Nat.pow_succ 3,Nat.mul_comm (3^(grade w i)) 3,Nat.mul_assoc 3,
        Nat.mul_left_comm (2^(k-(i+1))) 3]
      unfold T
      split <;> split <;> omega

end Collatz

-- FiniteTrace.lean
namespace Collatz

def mass (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum

theorem mass_succ (f : Nat → Nat) (n : Nat) :
    mass f (n+1) = mass f n + f n := by
  simp [mass,List.range_succ]

end Collatz

-- Overlap.lean
namespace Collatz

theorem binary_cancel {f a d : Nat} (h : 2^f ∣ 3^a*d) : 2^f ∣ d := by
  induction f generalizing d with
  | zero => simp
  | succ f ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at h
    have even := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right 2 (2^f)) h)
    have odd : 3^a%2 = 1 := by
      rw [Nat.pow_mod,show 3%2=1 by decide,Nat.one_pow]
    rw [Nat.mul_mod,odd,Nat.one_mul] at even
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero (show d%2 = 0 by omega)
    rw [hu,Nat.mul_left_comm] at h
    rw [hu,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 2 (ih (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))

end Collatz

-- ParityWindows.lean
namespace Collatz

def Agree (x i j L : Nat) :=
  ∀ k < L, run x (i+k)%2=run x (j+k)%2

theorem parity_distance {u v L : Nat} (le : u≤v)
    (eq : ∀ i<L, run u i%2=run v i%2) :
    2^L ∣ v-u := by
  induction L generalizing u v with
  | zero => exact Nat.one_dvd _
  | succ L ih =>
    have p : u%2=v%2 := eq 0 (by omega)
    have tail : ∀ i<L, run (T u) i%2=run (T v) i%2 := by
      intro i hi
      rw [←run_first,←run_first]; exact eq _ (by omega)
    have step : T u ≤ T v := by
      unfold T; repeat' first | omega | split
    obtain ⟨d,e⟩ := ih step tail
    rcases Nat.mod_two_eq_zero_or_one u with h|h
    · refine ⟨d,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (2^L),Nat.mul_assoc,←e]
      unfold T; repeat' first | omega | split
    apply binary_cancel (a:=1)
    refine ⟨d,?_⟩
    rw [Nat.pow_succ 2 L,Nat.mul_comm (2^L),Nat.mul_assoc,←e,Nat.pow_one]
    unfold T; repeat' first | omega | split

theorem window_base (x i H k : Nat) (hk : k<H) :
    run x (i+k)%2=run (run x i%2^H) k%2 := by
  have p := prefix_shift (run x i%2^H) (run x i/2^H) H k (by omega)
  rw [Nat.mod_add_div,←run_add,show H-k=H-k-1+1 by omega,
    Nat.pow_succ,Nat.mul_comm (2^(H-k-1)),Nat.mul_assoc 2] at p
  omega

end Collatz

-- ParityRelation.lean
namespace Collatz

def SimplePrefix (x U : Nat) := ∀ i j, i<j → j≤U → run x i≠run x j

end Collatz

-- BestClock.lean
namespace Collatz

theorem periodic_rotation {x p : Nat} (back : run x p=x) (i : Nat) :
    run (run x i) p=run x i ∧ grade (run x i) p=grade x p := by
  refine ⟨by rw [←run_add,Nat.add_comm,run_add,back],?_⟩
  have e := grade_add x i p
  rw [Nat.add_comm i p,grade_add,back] at e
  omega

end Collatz

-- LongCycleArcs.lean
namespace Collatz

theorem cycle_from {x p : Nat} (back : run x p=x) (hp : 0<p) (t i : Nat) :
    ∃ j<p, run (run x t) j=run x i := by
  let k := i+p*t-t
  have le := Nat.le_mul_of_pos_left t hp
  have e : run (run x t) k=run x i := by
    rw [←run_add,show t+k=i+p*t by unfold k; omega,Nat.add_comm i,run_add,
      (repeated_cycle back t).1]
  refine ⟨k%p,Nat.mod_lt _ hp,?_⟩
  obtain ⟨bk,_⟩ := periodic_rotation back t
  have cyc := (repeated_cycle bk (k/p)).1
  conv at e => lhs; rw [←Nat.mod_add_div k p,Nat.add_comm,run_add,cyc]
  exact e

end Collatz

-- HeightProtection.lean
namespace Collatz

theorem cost_by_floor {x n M : Nat} (floor : ∀ t<n, M≤run x t) :
    3*M*(2^n*run x n) ≤ 3*M*x*3^(grade x n)+grade x n*(2^n*run x n) := by
  induction n with
  | zero => simp [grade,run]
  | succ n ih =>
    have h := ih (fun t lt => floor t (by omega))
    have localFloor := floor n (by omega)
    rw [grade,run,Nat.pow_succ 2,Nat.mul_assoc (2^n)]
    rcases Nat.mod_two_eq_zero_or_one (run x n) with e|e
    · rw [e,Nat.add_zero,T,ite_eq_left e,show 2*(run x n/2)=run x n by omega]
      exact h
    rw [e,Nat.pow_succ,T,ite_eq_right (by omega : run x n%2≠0),
      show 2*((3*run x n+1)/2)=3*run x n+1 by omega,Nat.mul_add (2^n),
      Nat.mul_left_comm (2^n) 3,Nat.mul_one,Nat.mul_add (3*M),
      Nat.mul_left_comm (3*M) 3,←Nat.mul_assoc (3*M*x),
      Nat.succ_mul (grade x n),Nat.mul_add (grade x n),Nat.mul_left_comm (grade x n) 3]
    have l := Nat.mul_le_mul_left (2^n) localFloor
    rw [Nat.mul_comm (2^n) M] at l
    rw [Nat.mul_assoc 3 M (2^n)]
    have := Nat.pow_pos (by decide : 0<2) (n:=n)
    omega

end Collatz

-- SyncShift.lean
namespace Collatz

theorem move_parity (x k u i : Nat) (hi : i < k) :
    run (x+2^k*u) i % 2 = run x i % 2 := by
  rw [prefix_shift _ _ _ _ (by omega),show k-i = k-i-1+1 by omega,
    Nat.pow_succ,Nat.mul_comm (2^(k-i-1)),Nat.mul_assoc]
  omega

theorem move_grade (x k u : Nat) : grade (x+2^k*u) k = grade x k := by
  suffices ∀ i, i ≤ k → grade (x+2^k*u) i = grade x i from this k (Nat.le_refl k)
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro le
    rw [grade,grade,ih (by omega),move_parity _ _ _ _ le]

theorem move_run (x k u : Nat) :
    run (x+2^k*u) k = run x k + 3^(grade x k)*u := by
  simpa using prefix_shift x u k k (Nat.le_refl _)

theorem odd_factor (g : Nat) : 3^g%2=1 := by
  rw [Nat.pow_mod,show 3%2=1 by decide,Nat.one_pow]

end Collatz

-- PrefixTransport.lean
namespace Collatz

theorem transport_up (b n s u : Nat) :
    grade (b+2^n*3^s*u) n=grade b n ∧
    run (b+2^n*3^s*u) n=run b n+3^(grade b n+s)*u := by
  rw [Nat.mul_assoc,move_grade,move_run,Nat.pow_add,Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

end Collatz

-- Crossing.lean
namespace Collatz

theorem first_bounded {P : Nat → Prop} {N : Nat} (h : P N) :
    ∃ i ≤ N, P i ∧ ∀ t, t < i → ¬ P t := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases e : ∃ t, t < N ∧ P t
    · obtain ⟨t,lt,p⟩ := e
      obtain ⟨i,le,r⟩ := ih t lt p
      exact ⟨i,by omega,r⟩
    exact ⟨N,Nat.le_refl _,h,fun t lt p => e ⟨t,lt,p⟩⟩

variable {X z y j : Nat}

end Collatz

-- OrderedSplit.lean
namespace Collatz

structure SplitAt (a b k : Nat) : Prop where
  earlier : ∀ i, i < k → run a i % 2 = run b i % 2
  apart : run a k % 2 ≠ run b k % 2

theorem split_exists {a b : Nat} (lt : a < b) : ∃ k, SplitAt a b k := by
  have h : ∃ k, run a k % 2 ≠ run b k % 2 := by
    by_cases r : ∃ k, run a k % 2 ≠ run b k % 2
    · exact r
    have eq : ∀ i, i < b-a → run a i % 2 = run b i % 2 :=
      fun i _ => Classical.byContradiction (fun ne => r ⟨i,ne⟩)
    have l := Nat.le_of_dvd (show 0 < b-a by omega) (parity_distance (Nat.le_of_lt lt) eq)
    have p : b-a < 2^(b-a) := Nat.lt_two_pow_self
    omega
  obtain ⟨k,e⟩ := h
  obtain ⟨j,_,w,q⟩ := first_bounded (P:=fun j => run a j % 2 ≠ run b j % 2) e
  exact ⟨j,fun i l => Classical.byContradiction (q i l),w⟩

theorem SplitAt.factor {a b k : Nat} (s : SplitAt a b k) (lt : a < b) :
    ∃ v, 0 < v ∧ b = a+2^k*v ∧ run b k = run a k+3^grade a k*v := by
  obtain ⟨v,e⟩ := parity_distance (Nat.le_of_lt lt) s.earlier
  have p : 0 < v := by
    by_cases t : v=0
    · rw [t,Nat.mul_zero] at e; omega
    omega
  have w : b = a+2^k*v := by omega
  exact ⟨v,p,w,by rw [w,move_run]⟩

theorem SplitAt.bound {a b k : Nat} (s : SplitAt a b k) (lt : a < b) : 2^k ≤ b-a :=
  Nat.le_of_dvd (by omega) (parity_distance (Nat.le_of_lt lt) s.earlier)

theorem three_mod_eight (k : Nat) : 3^k%8=1 ∨ 3^k%8=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]; omega

theorem unit_gap_zero {k g v : Nat} (eq : 3^(g+1)*v+1 = 2^(k+2)*v) :
    k = 0 := by
  have d : (2^(k+2)-3^(g+1))*v=1 := by
    rw [Nat.mul_sub_right_distrib]; omega
  have a := Nat.dvd_one.mp (show v ∣ 1 from ⟨_,by rw [Nat.mul_comm, d]⟩)
  rw [a,Nat.mul_one,Nat.mul_one] at eq
  cases k with
  | zero => rfl
  | succ k =>
    have w := three_mod_eight (g+1)
    rw [show k+1+2=k+3 by omega,Nat.pow_add 2 k 3] at eq
    omega

end Collatz

-- StripOrder.lean
namespace Collatz

structure ClosedStrip (S : Nat → Prop) (m M : Nat) : Prop where
  pos : 0 < m
  bot : S m
  top : S M
  bounds : ∀ {u}, S u → m ≤ u ∧ u ≤ M
  step : ∀ {u}, S u → S (T u)
  pre : ∀ {u}, S u → ∃ v, S v ∧ T v = u

structure Neighbors (S : Nat → Prop) (a b : Nat) : Prop where
  first : S a
  second : S b
  lt : a < b
  gap : ∀ {v}, S v → v ≤ a ∨ b ≤ v

variable {S : Nat → Prop} {m M a b v : Nat}

theorem even_twice {u : Nat} (p : u%2=0) : 2*T u=u := by
  unfold T; rw [ite_eq_left p]; omega

theorem odd_twice {u : Nat} (p : u%2=1) : 2*T u=3*u+1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

theorem ClosedStrip.ends (c : ClosedStrip S m M) : m%2=1 ∧ M%2=0 := by
  have p := c.pos
  have x := c.bounds c.top
  have u := c.bounds (c.step c.bot)
  have w := c.bounds (c.step c.top)
  constructor
  · rcases Nat.mod_two_eq_zero_or_one m with l|l
    · have := even_twice l; omega
    exact l
  rcases Nat.mod_two_eq_zero_or_one M with l|l
  · exact l
  have := odd_twice l; omega

theorem ClosedStrip.enter (c : ClosedStrip S m M) (narrow : M ≤ 3*m) :
    Neighbors S (T M) (T m) := by
  have e := even_twice c.ends.2
  have o := odd_twice c.ends.1
  refine ⟨c.step c.top,c.step c.bot,by omega,?_⟩
  intro u h
  obtain ⟨v,w,rfl⟩ := c.pre h
  have l := c.bounds w
  rcases Nat.mod_two_eq_zero_or_one v with q|q
  · have := even_twice q; omega
  have := odd_twice q; omega

theorem ClosedStrip.propagate (c : ClosedStrip S m M) (narrow : M ≤ 3*m)
    (r : Neighbors S a b) (same : a%2=b%2) : Neighbors S (T a) (T b) := by
  have ab := r.lt
  have la := c.bounds r.first
  have lb := c.bounds r.second
  refine ⟨c.step r.first,c.step r.second,?_,?_⟩
  · unfold T; split <;> split <;> omega
  intro u h
  obtain ⟨v,w,rfl⟩ := c.pre h
  have l := c.bounds w
  have s := r.gap w
  unfold T
  split <;> split <;> split <;> omega

theorem ClosedStrip.edge (c : ClosedStrip S m M) (narrow : M ≤ 3*m)
    (r : Neighbors S a b) (diff : a%2≠b%2) :
    3*a+1=2*M ∧ b=2*m := by
  have h := r.lt
  have p := c.pos
  have la := c.bounds (c.step r.first)
  have lb := c.bounds (c.step r.second)
  have o : a%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one a with e|e
    · have u := even_twice e
      have v := odd_twice (u:=b) (by omega)
      omega
    exact e
  have l := odd_twice o
  have g := even_twice (u:=b) (by omega)
  constructor
  · obtain ⟨w,z,q⟩ := c.pre c.top
    have bound := c.bounds z
    have d := r.gap z
    rcases Nat.mod_two_eq_zero_or_one w with t|t
    · have := even_twice t; omega
    have := odd_twice t; omega
  obtain ⟨w,z,q⟩ := c.pre c.bot
  have bound := c.bounds z
  have d := r.gap z
  rcases Nat.mod_two_eq_zero_or_one w with t|t
  · have := even_twice t; omega
  have := odd_twice t; omega

end Collatz

-- StripCycle.lean
namespace Collatz

variable {S : Nat → Prop} {m M : Nat}

theorem ClosedStrip.trivial (c : ClosedStrip S m M) (narrow : M ≤ 3*m) :
    m=1 ∧ M=2 := by
  have p := c.enter narrow
  obtain ⟨k,s⟩ := split_exists p.lt
  have a : ∀ i, i ≤ k → Neighbors S (run (T M) i) (run (T m) i) := by
    intro i
    induction i with
    | zero => intro; exact p
    | succ i ih =>
      intro l
      exact c.propagate narrow (ih (by omega)) (s.earlier i l)
  obtain ⟨u,v⟩ := c.edge narrow (a k (Nat.le_refl _)) s.apart
  obtain ⟨w,_,l,r⟩ := s.factor p.lt
  have low := odd_twice c.ends.1
  have high := even_twice c.ends.2
  have d : 3^(grade (T M) k+1)*w+1 = 2^(k+2)*w := by
    rw [Nat.pow_succ,Nat.pow_add 2 k 2,Nat.mul_right_comm _ 3 w,
      Nat.mul_right_comm (2^k) (2^2) w]
    omega
  have z := unit_gap_zero d
  rw [z,run] at u v
  omega

theorem strip_extrema {a b : Nat} (some : ∃ u, S u)
    (bound : ∀ u, S u → a ≤ u ∧ u ≤ b) :
    ∃ m M, S m ∧ S M ∧ a ≤ m ∧ M ≤ b ∧ ∀ u, S u → m ≤ u ∧ u ≤ M := by
  obtain ⟨u,p⟩ := some
  have q := bound u p
  obtain ⟨m,_,v,low⟩ := first_bounded (P:=S) p
  obtain ⟨d,_,⟨M,h,e⟩,top⟩ := first_bounded (P:=fun d => ∃ y, S y ∧ b=y+d)
    (N:=b-u) ⟨u,p,by omega⟩
  refine ⟨m,M,v,h,(bound m v).1,(bound M h).2,?_⟩
  intro y hy
  have l := bound y hy
  refine ⟨Nat.le_of_not_gt (fun t => low y t hy),?_⟩
  apply Nat.le_of_not_gt
  intro t
  exact top (b-y) (by omega) ⟨y,hy,by omega⟩

def OnRay (x u : Nat) : Prop := ∃ i, run x i = u

theorem strip_of_loop {x p a b : Nat} (hp : 0 < p) (back : run x p=x)
    (pa : 0 < a) (bound : ∀ i, i < p → a ≤ run x i ∧ run x i ≤ b) :
    ∃ m M, a ≤ m ∧ M ≤ b ∧ ClosedStrip (OnRay x) m M := by
  have all : ∀ u, OnRay x u → a ≤ u ∧ u ≤ b := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,l,e⟩ := cycle_from back hp 0 i
    rw [← e]
    exact bound j l
  obtain ⟨m,M,h,r,q,t,l⟩ := strip_extrema (S:=OnRay x) ⟨x,0,rfl⟩ all
  refine ⟨m,M,q,t,by omega,h,r,fun {u} e => l u e,?_,?_⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨i+1,rfl⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨run x (i+p-1),⟨_,rfl⟩,?_⟩
  change run x (i+p-1+1) = _
  rw [show i+p-1+1=i+p by omega,Nat.add_comm,run_add,back]

theorem no_narrow_loop {x p a : Nat} (hp : 0 < p) (back : run x p=x) (pa : 1 < a)
    (bound : ∀ i, i < p → a ≤ run x i ∧ run x i ≤ 3*a) : False := by
  obtain ⟨m,M,l,h,c⟩ := strip_of_loop hp back (by omega : 0<a) bound
  have := c.trivial (by omega)
  omega

end Collatz

-- StripCuts.lean
namespace Collatz

def InStrip (m u L : Nat) : Prop :=
  ∀ i, i ≤ L → m ≤ run u i ∧ run u i ≤ 3*m

def stripCut (m : Nat) : Nat → Nat
  | 0 => 2*m
  | k+1 => let c := stripCut m k
           if 2*c ≤ 3*m then 2*c else (2*c+1)/3

def stripRank (m u : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => stripRank m u k + if stripCut m k ≤ u then 1 else 0

variable {m u v L k : Nat}

theorem InStrip.tail (h : InStrip m u (L+1)) : InStrip m (T u) L := by
  intro i l
  rw [← run_first]
  exact h (i+1) (by omega)

theorem InStrip.side (h : InStrip m u (L+1)) :
    (u%2=0 ∧ 2*m ≤ u) ∨ (u%2=1 ∧ u < 2*m) := by
  have a : m ≤ T u ∧ T u ≤ 3*m := h 1 (by omega)
  rcases Nat.mod_two_eq_zero_or_one u with p|p
  · have := even_twice p; omega
  have := odd_twice p; omega

theorem cut_between (a : InStrip m u (k+1)) (b : InStrip m v (k+1))
    (lt : u < v) (s : SplitAt u v k) :
    u < stripCut m k ∧ stripCut m k ≤ v := by
  induction k generalizing u v with
  | zero =>
    have d : u%2 ≠ v%2 := s.apart
    have f := a.side
    have g := b.side
    rw [stripCut]
    omega
  | succ k ih =>
    have e : u%2=v%2 := s.earlier 0 (by omega)
    have next : SplitAt (T u) (T v) k := by
      constructor
      · intro i l
        rw [← run_first,← run_first]
        exact s.earlier _ (by omega)
      rw [← run_first,← run_first]
      exact s.apart
    have le : T u < T v := by unfold T; split <;> split <;> omega
    obtain ⟨l,r⟩ := ih a.tail b.tail le next
    have low : m ≤ u := (a 0 (Nat.zero_le _)).1
    have high : v ≤ 3*m := (b 0 (Nat.zero_le _)).2
    rw [stripCut]
    rcases Nat.mod_two_eq_zero_or_one u with p|p
    · have f := even_twice p
      have g := even_twice (u:=v) (by omega)
      split <;> omega
    have f := odd_twice p
    have g := odd_twice (u:=v) (by omega)
    split <;> omega

theorem stripRank_bound (m u L : Nat) : stripRank m u L ≤ L := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih => rw [stripRank]; split <;> omega

theorem stripRank_mono (m L : Nat) (h : u ≤ v) : stripRank m u L ≤ stripRank m v L := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih => rw [stripRank,stripRank]; split <;> split <;> omega

theorem stripRank_lt (h : u < stripCut m k) (w : stripCut m k ≤ v) (p : k < L) :
    stripRank m u L < stripRank m v L := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [stripRank,stripRank]
    by_cases eq : k=L
    · subst L
      rw [ite_eq_right (by omega),ite_eq_left w]
      have := stripRank_mono m k (by omega : u ≤ v)
      omega
    have l := ih (by omega)
    split <;> split <;> omega

theorem InStrip.distinguish (a : InStrip m u L) (b : InStrip m v L)
    (lt : u < v) (d : v-u < 2^L) : stripRank m u L < stripRank m v L := by
  obtain ⟨i,s⟩ := split_exists lt
  have h := Nat.lt_of_le_of_lt (s.bound lt) d
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
  have r := cut_between (m:=m) (fun j hj => a j (by omega)) (fun j hj => b j (by omega)) lt s
  exact stripRank_lt r.1 r.2 l

end Collatz

-- StripEscape.lean
namespace Collatz

variable {x m L n : Nat}

theorem strip_injective_bound {f : Nat → Nat} (u : ∀ i, i < n → f i ≤ L)
    (inj : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ L+1 := by
  have nd : ∀ t, t ≤ n → ((List.range t).map f).Nodup := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro h
      rw [List.range_succ,List.map_append,List.nodup_append]
      refine ⟨ih (by omega),by simp,?_⟩
      intro a ha b hb e
      obtain ⟨i,hi,id⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hi
      simp at hb
      exact inj i t hi h (by rw [id,e,hb])
  have sub : (List.range n).map f ⊆ List.range (L+1) := by
    intro v hv
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (Nat.lt_succ_of_le (u i (List.mem_range.mp l)))
  have h := (nd _ (Nat.le_refl _)).length_le_of_subset sub
  simpa using h

theorem strip_population {f : Nat → Nat} (h : ∀ i, i < n → InStrip m (f i) L)
    (nd : ∀ i j, i < j → j < n → f i ≠ f j)
    (near : ∀ i j, i < n → j < n → f j < f i+2^L) : n ≤ L+1 := by
  apply strip_injective_bound (f:=fun i => stripRank m (f i) L) (fun _ _ => stripRank_bound _ _ _)
  intro i j ij lj
  have li := Nat.lt_trans ij lj
  rcases Nat.lt_trichotomy (f i) (f j) with lt|e|lt
  · have := near i j li lj
    exact Nat.ne_of_lt ((h i li).distinguish (h j lj) lt (by omega))
  · exact False.elim (nd i j ij lj e)
  have := near j i lj li
  exact Nat.ne_of_gt ((h j lj).distinguish (h i li) lt (by omega))

theorem InStrip.simple (s : InStrip m x n) (p : 1<m) : SimplePrefix x n := by
  intro i j lt b e
  have w : run (run x i) (j-i) = run x i := by
    rw [← run_add,Nat.add_sub_of_le (by omega),e]
  apply no_narrow_loop (by omega : 0 < j-i) w p
  intro t l
  rw [← run_add]
  exact s _ (by omega)

theorem strip_escape (p : 1<m) (size : 2*m < 2^L) (x : Nat) :
    ∃ i, i ≤ 2*L+1 ∧ (run x i < m ∨ 3*m < run x i) := by
  by_cases r : ∃ i, i ≤ 2*L+1 ∧ (run x i < m ∨ 3*m < run x i)
  · exact r
  have s : InStrip m x (2*L+1) := by
    intro i l
    have w : ¬(run x i < m ∨ 3*m < run x i) := fun q => r ⟨i,l,q⟩
    omega
  have u : L+2 ≤ L+1 := by
    apply strip_population (f:=run x) (m:=m)
    · intro i l j b; rw [← run_add]; exact s _ (by omega)
    · intro i j lt l; exact s.simple p i j lt (by omega)
    intro i j a b
    have h := s i (by omega)
    have w := s j (by omega)
    omega
  omega

end Collatz

-- StripEstimate.lean
namespace Collatz

def InBand (m W x N : Nat) : Prop :=
  ∀ i, i ≤ N → m ≤ run x i ∧ run x i ≤ 3*m+W

def CloseBy (a b R : Nat) : Prop := a ≤ b+R ∧ b ≤ a+R

variable {m W x y N k j : Nat}

theorem InBand.sub (h : InBand m W x N) (l : j+k ≤ N) :
    InBand m W (run x j) k := by
  intro i b
  rw [← run_add]
  exact h _ (by omega)

theorem InBand.shorten (h : InBand m W x N) (l : k ≤ N) :
    InBand m W x k := fun i b => h _ (by omega)

theorem InBand.base (h : InBand m W x N) : m ≤ x ∧ x ≤ 3*m+W := h 0 (Nat.zero_le _)

theorem InBand.ratio (h : InBand m W x N) (p : 0 < m) (b : W ≤ m) (l : k ≤ N) :
    3^grade x k ≤ 4*2^k := by
  have s := h k l
  have t := h.base
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<x)
  calc
    _ ≤ 2^k*run x k := slope_lower x k
    _ ≤ 2^k*(4*x) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

theorem InBand.error (h : InBand m W x N) (p : 0 < m) (b : W ≤ m)
    (l : k ≤ N) (short : k ≤ W) :
    2^k*run x k ≤ 3^grade x k*x + 2*2^k*W := by
  have c := cost_by_floor (x:=x) (n:=k) (M:=m) (fun i hi => (h i (by omega)).1)
  have a := h k l
  have u := Nat.mul_le_mul (Nat.le_trans (grade_le x k) short)
    (Nat.mul_le_mul_left (2^k) (by omega : run x k ≤ 6*m))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<3*m)
  calc
    _ ≤ _ := c
    _ ≤ 3*m*x*3^grade x k + W*(2^k*(6*m)) := Nat.add_le_add_left u _
    _ = _ := by grind

theorem contact_lower {D P R : Nat}
    (unit : P < D ∨ D < P)
    (low : P*m ≤ D*m + R) (high : D*m ≤ P*m + R) :
    m ≤ R := by
  rcases unit with l|l
  · have w := Nat.mul_le_mul_right m l
    rw [Nat.succ_mul] at w
    omega
  have w := Nat.mul_le_mul_right m l
  rw [Nat.succ_mul] at w
  omega

theorem InBand.resonance (h : InBand m W x N) (p : 0 < m) (_w : 0 < W)
    (b : W ≤ m) (start : 3*m ≤ 2*x ∧ 2*x ≤ 3*m+W) (l : k ≤ N) (short : k ≤ W)
    {R : Nat} (near : CloseBy (run x k) (2*m) (R*W)) :
    CloseBy (3*3^grade x k*m) (4*2^k*m) ((2*R+8)*2^k*W) := by
  have a := slope_lower x k
  have c := h.error p b l short
  have e := h.ratio p b l
  obtain ⟨lo,hi⟩ := near
  have u := Nat.mul_le_mul_left (2^k) lo
  have v := Nat.mul_le_mul_left (2^k) hi
  have y := Nat.mul_le_mul_left (3^grade x k) start.1
  have t := Nat.mul_le_mul_left (3^grade x k) start.2
  have z := Nat.mul_le_mul_right W e
  rw [Nat.mul_assoc 4] at z
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at u v y t ⊢
  rw [Nat.mul_left_comm (2^k) 2,Nat.mul_left_comm (2^k) R] at u v
  rw [Nat.mul_left_comm (3^grade x k) 2,Nat.mul_left_comm (3^grade x k) 3] at y t
  rw [Nat.mul_comm x] at a
  rw [Nat.mul_assoc 2 (2^k)] at c
  have positive : 0 < 3^grade x k := Nat.pow_pos (by decide)
  unfold CloseBy
  omega

end Collatz

-- ContactSpacing.lean
namespace Collatz

variable {x m n W N j k : Nat}

theorem not_two_three {i g : Nat} (p : 0 < i) : 3^g < 2^i ∨ 2^i < 3^g := by
  have eq : 3^g ≠ 2^i := by
    intro q
    have y := odd_factor g
    rw [q] at y
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [Nat.pow_succ] at y
    omega
  omega

theorem InBand.first_contact (h : InBand m W x N) (p : 0 < m) (w : 0 < W)
    (b : W ≤ m) (start : 3*m ≤ 2*x ∧ 2*x ≤ 3*m+W) (l : k ≤ N) (short : k ≤ W)
    {R : Nat} (near : CloseBy (run x k) (2*m) (R*W)) :
    m ≤ (2*R+8)*2^k*W := by
  have s := h.resonance p w b start l short near
  have r := not_two_three (g:=grade x k+1) (by omega : 0 < k+2)
  rw [Nat.pow_succ,Nat.pow_add 2 k,Nat.mul_comm (3^grade x k),Nat.mul_comm (2^k)] at r
  exact contact_lower r s.1 s.2

theorem InBand.next_contact (h : InBand m W x N) (p : 0 < m) (b : W ≤ m)
    (l : k ≤ N) (pk : 0 < k) (short : k ≤ W)
    (u : CloseBy x (2*m) (13*W)) (v : CloseBy (run x k) (2*m) (13*W)) :
    m ≤ 34*2^k*W := by
  have g := h.ratio p b l
  have e := h.error p b l short
  have f := slope_lower x k
  rw [Nat.mul_comm x] at f
  have g' := Nat.mul_le_mul_right W g
  have s := Nat.mul_le_mul_left (3^grade x k) u.1
  have t := Nat.mul_le_mul_left (3^grade x k) u.2
  have a := Nat.mul_le_mul_left (2^k) v.1
  have c := Nat.mul_le_mul_left (2^k) v.2
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 13] at s t a c
  rw [Nat.mul_assoc 4] at g'
  rw [Nat.mul_assoc 2] at e
  rw [Nat.mul_assoc 34]
  apply contact_lower (not_two_three (g:=grade x k) pk) <;> omega

theorem no_two_contacts (h : InBand m W x N) (p : 0<m) (w : 0<W) (b : W ≤ m)
    (start : 3*m ≤ 2*x ∧ 2*x ≤ 3*m+W) (space : 1024*W^3 < m^2)
    (jk : j < k) (l : k ≤ N) (cap : 2*2^k ≤ W)
    (s : CloseBy (run x j) (2*m) (13*W))
    (t : CloseBy (run x k) (2*m) (13*W)) : False := by
  have kl : k ≤ W := by have q : k < 2^k := Nat.lt_two_pow_self; omega
  have u := h.first_contact p w b start (by omega) (by omega) s
  have y := (h.sub (j:=j) (k:=k-j) (by omega)).next_contact p b (Nat.le_refl _)
    (by omega) (by omega) s (by rw [← run_add,Nat.add_sub_of_le (by omega)]; exact t)
  have d : m^2 ≤ 1024*W^3 := by
    calc
      _ = m*m := Nat.pow_two _
      _ ≤ (34*2^j*W)*(34*2^(k-j)*W) := Nat.mul_le_mul u y
      _ = 578*(2*(2^j*2^(k-j)))*(W*W) := by grind
      _ = 578*(2*2^k)*(W*W) := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ 1024*W*(W*W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) cap)
      _ = _ := by rw [Nat.pow_succ,Nat.pow_two]; ac_rfl
  omega

end Collatz

-- ContactReturn.lean
namespace Collatz

variable {m W x y k N L : Nat}

theorem InBand.split_close (a : InBand m W x N) (b : InBand m W y L)
    (p : 0<m) (w : W ≤ m) (l : k ≤ N) (t : k ≤ L)
    {D : Nat} (near : CloseBy x y D) (s : SplitAt x y k) :
    CloseBy (run x k) (run y k) (4*D) := by
  have f : ∀ u v n, InBand m W u n → k ≤ n → SplitAt u v k → u < v → v ≤ u+D →
      CloseBy (run u k) (run v k) (4*D) := by
    intro u v n h kn q lt cap
    obtain ⟨z,_,e,d⟩ := q.factor lt
    have g := Nat.mul_le_mul_right z (h.ratio p w kn)
    rw [Nat.mul_assoc] at g
    unfold CloseBy
    omega
  rcases Nat.lt_trichotomy x y with h|h|h
  · exact f x y N a l s h near.2
  · subst y; exact False.elim (s.apart rfl)
  have r := f y x L b t ⟨fun i hi => (s.earlier i hi).symm,Ne.symm s.apart⟩ h near.1
  exact ⟨r.2,r.1⟩

theorem opposite_contact (a : m ≤ T x ∧ T x ≤ 3*m+W) (b : m ≤ T y ∧ T y ≤ 3*m+W)
    (e : x%2 ≠ y%2) {D : Nat} (near : CloseBy x y D) :
    CloseBy x (2*m) (D+W) ∧ CloseBy y (2*m) (D+W) := by
  unfold CloseBy at *
  rcases Nat.mod_two_eq_zero_or_one x with o|o
  · have := even_twice o
    have := odd_twice (u:=y) (by omega)
    omega
  have := odd_twice o
  have := even_twice (u:=y) (by omega)
  omega

theorem contact_pair (a : InBand m W x N) (b : InBand m W y L)
    (p : 0<m) (w : W ≤ m) (l : k+1 ≤ N) (t : k+1 ≤ L)
    {D : Nat} (near : CloseBy x y D) (s : SplitAt x y k) :
    CloseBy (run x k) (2*m) (4*D+W) ∧ CloseBy (run y k) (2*m) (4*D+W) :=
  opposite_contact (a (k+1) l) (b (k+1) t) s.apart
    (a.split_close b p w (by omega) (by omega) near s)

theorem contact_turn (large : 32*W < m) (near : CloseBy x (2*m) (3*W))
    (s : InBand m W x 2) : 4*run x 2 = 3*x+2-x%2 := by
  have u : m ≤ T (T x) ∧ T (T x) ≤ 3*m+W := s 2 (Nat.le_refl _)
  change 4*T (T x) = _
  unfold CloseBy at near
  rcases Nat.mod_two_eq_zero_or_one x with o|o
  · have := even_twice o
    rcases Nat.mod_two_eq_zero_or_one (T x) with l|l
    · have := even_twice l; omega
    have := odd_twice l; omega
  have := odd_twice o
  rcases Nat.mod_two_eq_zero_or_one (T x) with l|l
  · have := even_twice l; omega
  have := odd_twice l; omega

theorem contact_return {A : Nat} (large : 32*W < m) (_w : 0 < W)
    (start : 3*m ≤ 2*A ∧ 2*A ≤ 3*m+W) (near : CloseBy x (2*m) (3*W)) (s : InBand m W x 2) :
    CloseBy A (run x 2) (3*W) := by
  have := contact_turn large near s
  unfold CloseBy at *
  omega

theorem contact_match (a : InBand m W x N) (b : InBand m W y L) (w : 0<W)
    (large : 32*W < m) (start : 3*m ≤ 2*x ∧ 2*x ≤ 3*m+W) (space : 1024*W^3 < m^2)
    (l : k ≤ N) (t : k ≤ L) (cap : 2*2^k ≤ W)
    (first : CloseBy (run x k) (2*m) (3*W)) (near : CloseBy x y (3*W)) :
    ∀ j, j < k → run x j%2 = run y j%2 := by
  intro j hj
  by_cases e : run x j%2 = run y j%2
  · exact e
  obtain ⟨i,u,d,q⟩ := first_bounded (P:=fun i => run x i%2 ≠ run y i%2) e
  have s : SplitAt x y i := ⟨fun z h => Classical.byContradiction (q z h),d⟩
  have r := (contact_pair a b (by omega) (by omega) (by omega) (by omega) near s).1
  apply False.elim
  apply no_two_contacts (j:=i) a (by omega) w (by omega) start space (by omega) l cap
  · unfold CloseBy at *; omega
  unfold CloseBy at *; omega

end Collatz

-- ContactDefect.lean
namespace Collatz

theorem three_mod_eighty (n : Nat) :
    3^n%80=1 ∨ 3^n%80=3 ∨ 3^n%80=9 ∨ 3^n%80=27 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem two_mod_five (n : Nat) : 2^n%5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem large_unit_impossible {k g : Nat} (q : 2 ≤ k) :
    3*3^g ≠ 4*2^k+1 ∧ 4*2^k ≠ 3*3^g+1 := by
  have a := three_mod_eighty (g+1)
  rw [Nat.pow_succ,Nat.mul_comm] at a
  have b := two_mod_five k
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le q
  rw [e,Nat.pow_add] at b ⊢
  omega

theorem contact_jump {g k v e : Nat} (h : 2 ≤ k)
    (q : (3*3^g)*v+1 = 4*2^k*e ∨ (3*3^g)*v = 4*2^k*e+1) :
    4*2^k*v+3*2^k ≤ (3*3^g)*v ∨ (3*3^g)*v+3*2^k ≤ 4*2^k*v := by
  rcases Nat.lt_trichotomy v e with l|l|l
  · have u := Nat.mul_le_mul_left (4*2^k) l
    rw [Nat.mul_succ] at u
    have w := Nat.two_pow_pos k
    simp only [Nat.mul_assoc 4 (2^k)] at u q ⊢
    omega
  · subst e
    have d : v ∣ 1 := by
      rcases q with r|r
      · have a : 1 = 4*2^k*v-3*3^g*v := by omega
        rw [a]
        exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
      · have a : 1 = 3*3^g*v-4*2^k*v := by omega
        rw [a]
        exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    rw [Nat.dvd_one] at d
    subst v
    simp only [Nat.mul_one] at q
    have := large_unit_impossible (g:=g) h
    omega
  have u := Nat.mul_le_mul_left (4*2^k) l
  rw [Nat.mul_succ] at u
  have w := Nat.two_pow_pos k
  simp only [Nat.mul_assoc 4 (2^k)] at u q ⊢
  omega

end Collatz

-- ContactBridge.lean
namespace Collatz

theorem contact_scale {k g v m W : Nat}
    (res : CloseBy (3*3^g*m) (4*2^k*m) (14*2^k*W))
    (cap : 2^k*v ≤ W)
    (big : 4*2^k*v+3*2^k ≤ (3*3^g)*v ∨ (3*3^g)*v+3*2^k ≤ 4*2^k*v) :
    3*2^k*m ≤ 14*W^2 := by
  have a := Nat.mul_le_mul_right v res.1
  have b := Nat.mul_le_mul_right v res.2
  have e : 14*2^k*W*v ≤ 14*W^2 := by
    rw [Nat.mul_right_comm _ W v, Nat.mul_assoc 14 (2^k),Nat.pow_two,← Nat.mul_assoc 14 W]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  rw [Nat.add_mul,Nat.mul_right_comm (3*3^g) m v,Nat.mul_right_comm (4*2^k) m v] at a b
  rcases big with l|l
  · have c := Nat.mul_le_mul_right m l
    rw [Nat.add_mul] at c
    omega
  have c := Nat.mul_le_mul_right m l
  rw [Nat.add_mul] at c
  omega

theorem contact_contradiction {k m W : Nat} (space : 1024*W^3 < m^2)
    (early : m ≤ 14*2^k*W) (jump : 3*2^k*m ≤ 14*W^2) : False := by
  have t : 3*m^2 ≤ 196*W^3 := by
    calc
      _ = (3*m)*m := by rw [Nat.pow_two,Nat.mul_assoc]
      _ ≤ (3*m)*(14*2^k*W) := Nat.mul_le_mul_left _ early
      _ = 14*W*(3*2^k*m) := by ac_rfl
      _ ≤ 14*W*(14*W^2) := Nat.mul_le_mul_left _ jump
      _ = _ := by rw [Nat.pow_succ W 2]; grind
  have p : 0 ≤ W^3 := Nat.zero_le _
  omega

theorem contact_division {x y k u v : Nat}
    (e : y = x+3^grade u k*v)
    (diff : x%2 ≠ y%2)
    (a : 4*run x 2 = 3*x+2-x%2)
    (b : 4*run y 2 = 3*y+2-y%2)
    (sa : ∀ i, i < k → run u i%2=run (run x 2) i%2)
    (sb : ∀ i, i < k → run u i%2=run (run y 2) i%2)
    (p : 0 < v) :
    ∃ z, (3*3^grade u k)*v+1 = 4*2^k*z ∨
      (3*3^grade u k)*v = 4*2^k*z+1 := by
  have t := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=grade u k)) p
  have l : run x 2 ≤ run y 2 := by omega
  obtain ⟨z,h⟩ := parity_distance l (fun i hi => (sa i hi).symm.trans (sb i hi))
  refine ⟨z,?_⟩
  rw [Nat.mul_assoc 3,Nat.mul_assoc 4]
  omega

end Collatz

-- SplitBarrier.lean
namespace Collatz

theorem split_barrier {x y m W k : Nat}
    (a : InBand m W x (2*k+2)) (b : InBand m W y (2*k+2))
    (w : 0 < W) (large : 32*W < m) (space : 1024*W^3 < m^2)
    (start : 3*m ≤ 2*x ∧ 2*x ≤ 3*m+W) (lt : x < y) (near : 2*(y-x) ≤ W)
    (s : SplitAt x y k) : False := by
  have p : 0 < m := by omega
  have le : W ≤ m := by omega
  have cap : 2*2^k ≤ W := by have := s.bound lt; omega
  have short : k ≤ W := by have l : k < 2^k := Nat.lt_two_pow_self; omega
  have n : CloseBy x y (y-x) := by unfold CloseBy; omega
  obtain ⟨u,v⟩ := contact_pair a b p le (by omega) (by omega) n s
  have r : CloseBy (run x k) (2*m) (3*W) := by unfold CloseBy at *; omega
  have t : CloseBy (run y k) (2*m) (3*W) := by unfold CloseBy at *; omega
  have h := a.first_contact p w le start (by omega) short r
  change m ≤ 14*2^k*W at h
  have l : 2 ≤ k := by
    by_cases q : k < 2
    · rcases (show k=0 ∨ k=1 by omega) with z|z <;> rw [z] at h <;> omega
    omega
  have ra := a.sub (j:=k) (k:=2) (by omega)
  have rb := b.sub (j:=k) (k:=2) (by omega)
  have nextA : InBand m W (run (run x k) 2) k := by
    rw [← run_add]; exact a.sub (by omega)
  have nextB : InBand m W (run (run y k) 2) k := by
    rw [← run_add]; exact b.sub (by omega)
  have sa := contact_match a nextA w large start space (by omega) (Nat.le_refl _) cap r
    (contact_return large w start r ra)
  have sb := contact_match a nextB w large start space (by omega) (Nat.le_refl _) cap r
    (contact_return large w start t rb)
  obtain ⟨d,pd,e,g⟩ := s.factor lt
  obtain ⟨z,q⟩ := contact_division g s.apart (contact_turn large r ra)
    (contact_turn large t rb) sa sb pd
  have j := contact_jump l q
  have res := a.resonance p w le start (by omega) short r
  have jump := contact_scale res (by omega : 2^k*d ≤ W) j
  exact contact_contradiction space h jump

end Collatz

-- WideEscape.lean
namespace Collatz

theorem cube_margin {W m : Nat} (space : 1024*W^3 < m^2) : 32*W < m := by
  apply Nat.lt_of_not_ge
  intro h
  have d := Nat.pow_le_pow_left h 2
  by_cases p : W=0
  · rw [p] at d; omega
  have b := Nat.pow_le_pow_right (by omega : 0<W) (by decide : 2 ≤ 3)
  rw [Nat.mul_pow] at d
  omega

theorem InBand.upper_pair {x W i N : Nat} (u : InBand x W x N) (p : 1<x)
    (d : W ≤ x) (h : 3*x < run x i) (b : i+1 ≤ N) :
    2*T x=3*x+1 ∧ T x < run x (i+1) ∧ 2*(run x (i+1)-T x) ≤ W := by
  have init : x ≤ T x := (u 1 (by omega)).1
  have o : 2*T x=3*x+1 := by
    rcases Nat.mod_two_eq_zero_or_one x with t|t
    · have := even_twice t; omega
    exact odd_twice t
  have e : 2*run x (i+1) = run x i := by
    have a : T (run x i) ≤ 3*x+W := (u _ b).2
    rcases Nat.mod_two_eq_zero_or_one (run x i) with t|t
    · exact even_twice t
    have := odd_twice t
    omega
  have top := u i (by omega)
  have neq : run x i ≠ 3*x+1 := by
    cases i with
    | zero => change 3*x<x at h; omega
    | succ i =>
      have l := u i (by omega)
      rw [run]
      rcases Nat.mod_two_eq_zero_or_one (run x i) with t|t
      · have := even_twice t; omega
      have := odd_twice t
      omega
  exact ⟨o,by omega,by omega⟩

theorem wide_escape {x W L : Nat} (p : 1<x) (size : 2*x < 2^L)
    (space : 1024*W^3 < x^2) :
    ∃ i, i ≤ 4*L+2 ∧ (run x i < x ∨ 3*x+W < run x i) := by
  by_cases h : ∃ i, i ≤ 4*L+2 ∧ (run x i < x ∨ 3*x+W < run x i)
  · exact h
  have band : InBand x W x (4*L+2) := by
    intro i l
    have u : ¬(run x i < x ∨ 3*x+W < run x i) := fun q => h ⟨i,l,q⟩
    omega
  obtain ⟨i,l,r⟩ := strip_escape p size x
  have w := band i (by omega)
  have g := cube_margin space
  obtain ⟨start,lt,n⟩ := band.upper_pair p (by omega) (by omega : 3*x < run x i) (by omega)
  obtain ⟨k,s⟩ := split_exists lt
  have kl : k < L := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    have := s.bound lt
    omega
  have a : InBand x W (T x) (2*k+2) := band.sub (j:=1) (by omega)
  have b : InBand x W (run x (i+1)) (2*k+2) := band.sub (by omega)
  exact False.elim (split_barrier a b (by omega) g space (by omega) lt n s)

theorem fixed_wide_escape {x W : Nat} (p : 1<x) (space : 1024*W^3 < x^2) :
    ∃ i, i ≤ 4*(2*x).log2+6 ∧ (run x i < x ∨ 3*x+W < run x i) := by
  obtain ⟨i,l,t⟩ := wide_escape p Nat.lt_log2_self space
  exact ⟨i,by omega,t⟩

theorem ClosedStrip.width {S : Nat → Prop} {m M : Nat}
    (c : ClosedStrip S m M) (p : 1<m) :
    3*m < M ∧ m^2 ≤ 1024*(M-3*m)^3 := by
  have l : 3*m<M := by
    by_cases e : M ≤ 3*m
    · have := c.trivial e; omega
    omega
  have all : ∀ i, S (run m i) := by
    intro i
    induction i with
    | zero => exact c.bot
    | succ i ih => exact c.step ih
  refine ⟨l,Nat.le_of_not_gt ?_⟩
  intro w
  obtain ⟨i,_,t⟩ := fixed_wide_escape p w
  have := c.bounds (all i)
  omega

end Collatz

-- BandEscape.lean
namespace Collatz

variable {x m W L N : Nat}

theorem InBand.simple (a : InBand m W x N) (p : 1 < m) (space : 1024*W^3 < m^2) :
    SimplePrefix x N := by
  intro i j lt l e
  have rep : run (run x i) (j-i) = run x i := by
    rw [← run_add,Nat.add_sub_of_le (by omega),e]
  have b : ∀ t, t < j-i → m ≤ run (run x i) t ∧ run (run x i) t ≤ 3*m+W := by
    intro t h
    rw [← run_add]
    exact a _ (by omega)
  obtain ⟨u,v,r,t,c⟩ := strip_of_loop (by omega) rep (by omega : 0<m) b
  have h := (c.width (by omega)).2
  have g := Nat.pow_le_pow_left (by omega : v-3*u ≤ W) 3
  have d := Nat.pow_le_pow_left r 2
  omega

theorem middle_unique {y : Nat} (a : InBand m W x (2*L)) (b : InBand m W y (2*L))
    (space : 1024*W^3 < m^2) (size : W < 2*2^L)
    (h : 3*m ≤ 2*x) (l : x ≤ y) (r : 2*y ≤ 3*m+W) : x=y := by
  by_cases lt : x < y
  · obtain ⟨k,s⟩ := split_exists lt
    have kl : k < L := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      have := s.bound lt
      omega
    exact False.elim (split_barrier (a.shorten (by omega)) (b.shorten (by omega))
      (by omega) (cube_margin space) space (by omega) lt (by omega) s)
  omega

theorem InBand.prune {H : Nat} (a : InBand m W x N) (p : 1 < m)
    (space : 1024*W^3 < m^2) (size : W < 2*2^L) (time : H+1+2*L ≤ N) :
    ∃ u, m ≤ u ∧ u ≤ 3*m+W ∧ InStrip u x H := by
  let S := fun v => ∃ i, i ≤ H ∧ run x i=v
  have q : ∀ v, S v → m ≤ v ∧ v ≤ 3*m+W := by
    rintro _ ⟨i,l,rfl⟩
    exact a _ (by omega)
  obtain ⟨u,v,hu,hv,l,r,c⟩ := strip_extrema (S:=S) ⟨x,0,Nat.zero_le _,rfl⟩ q
  have up := (q u hu).2
  suffices v ≤ 3*u by
    refine ⟨u,l,up,?_⟩
    intro j b
    have := c _ ⟨j,b,rfl⟩
    omega
  apply Nat.le_of_not_gt
  intro w
  obtain ⟨i,bi,ei⟩ := hu
  obtain ⟨j,bj,ej⟩ := hv
  have s : InBand m W (T u) (2*L) := by rw [← ei]; exact a.sub (j:=i+1) (by omega)
  have t : InBand m W (T v) (2*L) := by rw [← ej]; exact a.sub (j:=j+1) (by omega)
  have small := cube_margin space
  have d := s.base
  have e := t.base
  have ou : 2*T u=3*u+1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h|h
    · have := even_twice h; omega
    exact odd_twice h
  have ev : 2*T v=v := by
    rcases Nat.mod_two_eq_zero_or_one v with h|h
    · exact even_twice h
    have := odd_twice h; omega
  have eq := middle_unique s t space size (by omega) (by omega) (by omega)
  rw [← ei,← ej] at eq
  change run x (i+1)=run x (j+1) at eq
  have nd := a.simple p space
  rcases Nat.lt_trichotomy i j with o|o|o
  · exact nd _ _ (by omega) (by omega) eq
  · subst i; omega
  exact nd _ _ (by omega) (by omega) eq.symm

theorem band_escape {K : Nat} (x : Nat) (p : 1 < m) (space : 1024*W^3 < m^2)
    (wide : 2*m+W < 2^K) (size : W < 2*2^L) :
    ∃ i, i ≤ 2*K+2*L+2 ∧ (run x i < m ∨ 3*m+W < run x i) := by
  by_cases h : ∃ i, i ≤ 2*K+2*L+2 ∧ (run x i < m ∨ 3*m+W < run x i)
  · exact h
  have s : InBand m W x (2*K+2*L+2) := by
    intro i l
    have w : ¬ (run x i < m ∨ 3*m+W < run x i) := fun q => h ⟨i,l,q⟩
    omega
  obtain ⟨u,_,_,r⟩ := s.prune p space size (H:=2*K+1) (by omega)
  have pop : K+2 ≤ K+1 := by
    apply strip_population (m:=u) (f:=run x)
    · intro i li j lj
      rw [← run_add]; exact r _ (by omega)
    · intro i j lt b; exact s.simple p space i j lt (by omega)
    intro i j l b
    have c := s i (by omega)
    have d := s j (by omega)
    omega
  omega

end Collatz

-- 差分/NearPower.lean
namespace Collatz

variable {A B m R t p q g h K : Nat}

theorem near_power_upper (b : B ≤ A) (l : A*m ≤ B*m+A*R) (t : Nat) :
    A^t*m ≤ B^t*m+A^t*(t*R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := Nat.mul_le_mul_left (B^t) l
    have k := Nat.mul_le_mul_right (A*R) (Nat.pow_le_pow_left b t)
    rw [Nat.mul_add] at a
    calc
      _ = A*(A^t*m) := by rw [Nat.pow_succ',Nat.mul_assoc]
      _ ≤ A*(B^t*m+A^t*(t*R)) := Nat.mul_le_mul_left _ ih
      _ = B^t*(A*m) + A*(A^t*(t*R)) := by rw [Nat.mul_add,Nat.mul_left_comm A (B^t)]
      _ ≤ B^t*(B*m)+A^t*(A*R) + A*(A^t*(t*R)) := by omega
      _ = _ := by
        rw [Nat.pow_succ A,Nat.pow_succ B,Nat.succ_mul, Nat.mul_add]
        grind

theorem near_power_ratio (pm : 0<m) (cap : 4*(t*R) ≤ m)
    (l : A*m ≤ B*m+A*R ∨ A*m ≤ B*m+B*R) : 3*A^t ≤ 4*B^t := by
  rcases Nat.le_total A B with b|b
  · have := Nat.pow_le_pow_left b t; omega
  have z := Nat.mul_le_mul_right R b
  have u := near_power_upper b (by omega : A*m ≤ B*m+A*R) t
  have w := Nat.mul_le_mul_left (A^t) cap
  rw [Nat.mul_left_comm] at w
  apply Nat.le_of_mul_le_mul_right _ pm
  rw [Nat.mul_assoc,Nat.mul_assoc]; omega

end Collatz

-- 分层计数/AxisDigits.lean
namespace Collatz

variable {a b d e : Nat → Nat} {n m W x y p h i G B : Nat}

theorem grade_agreement (eq : ∀ i, i<n → grade x (i+1)=grade y (i+1)) :
    ∀ i, i<n → run x i%2=run y i%2 := by
  intro i l
  have a := eq i l
  rw [grade,grade] at a
  have b : grade x i=grade y i := by
    cases i with
    | zero => rfl
    | succ i => exact eq i (by omega)
  omega

end Collatz

-- 分层计数/PowerBracket.lean
namespace Collatz

structure PowerBracket (a b L U : Nat) : Prop where
  pos : 0<L
  order : 3^a≤2^b
  upper : 2^b*L≤3^a*L+2^b*1
  lower : 3^a*U+2^b≤2^b*U

variable {a b L U g t v m X Y : Nat}

theorem PowerBracket.side (z : PowerBracket a b L U) (l : 4*t≤L) (s : 3^g<2^t) :
    g*b≤a*t := by
  have u := near_power_ratio (A:=2^b) (B:=3^a) z.pos
    (R:=1) (t:=t) (by omega) (Or.inl z.upper)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm b t] at u
  have h := Nat.pow_le_pow_left (Nat.le_of_lt s) b
  rw [← Nat.pow_mul,← Nat.pow_mul] at h
  apply Nat.le_of_not_gt
  intro e
  have d := Nat.pow_le_pow_right (by decide : 0<3) (show a*t+1≤g*b from e)
  rw [Nat.pow_succ] at d
  have := Nat.pow_pos (n:=a*t) (by decide : 0<3)
  omega

theorem bracket_power (s : Y≤X) (d : Y*U+X≤X*U) (p : 0<t) :
    Y^t*U+X^t≤X^t*U := by
  cases t with
  | zero => omega
  | succ t =>
    have u := Nat.mul_le_mul_left (X^t) d
    have w := Nat.mul_le_mul_right (Y*U) (Nat.pow_le_pow_left s t)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (X^t) X U] at u
    rw [← Nat.mul_assoc,← Nat.mul_assoc (X^t)] at w
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem PowerBracket.accuracy (z : PowerBracket a b L U)
    (p : 0<t) (l : 4*t≤L) (s : 3^g<2^t) :
    (3^g)^b*U+(2^t)^b≤(2^t)^b*U := by
  have u := bracket_power z.order z.lower p
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm b t] at u
  have h := Nat.mul_le_mul_right U (Nat.pow_le_pow_right
    (by decide : 0<3) (z.side l s))
  rw [← Nat.pow_mul,← Nat.pow_mul]
  omega

theorem compare_power_errors (d : Y*U+X≤X*U) (p : 0<X)
    (w : X*m≤Y*m+X*v) : m≤U*v := by
  have h := Nat.mul_le_mul_right m d
  have u := Nat.mul_le_mul_right U w
  rw [Nat.add_mul,Nat.mul_right_comm Y,Nat.mul_right_comm X U] at h
  rw [Nat.add_mul,Nat.mul_right_comm X v U, Nat.mul_assoc X U v] at u
  apply Nat.le_of_mul_le_mul_left _ p
  omega

theorem PowerBracket.limit (z : PowerBracket a b L U) (p : 0<t)
    (l : 4*t≤L) (s : 3^g<2^t) (w : m*(2^t-3^g)≤v*2^t) :
    m≤U*(b*v) := by
  have e : 2^t*m≤3^g*m+2^t*v := by
    rw [Nat.mul_sub,Nat.mul_comm m,Nat.mul_comm m,Nat.mul_comm v] at w
    omega
  exact compare_power_errors (z.accuracy p l s)
    (Nat.pow_pos (Nat.two_pow_pos _)) (near_power_upper (Nat.le_of_lt s) e b)

set_option exponentiation.threshold 310000 in
theorem long_bracket : PowerBracket 190537 301994 15000000 16000000 := by
  constructor <;> decide +kernel

end Collatz

-- 幂间距/PascalCover.lean
namespace Collatz

def pascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => pascal n j+pascal n (j+1)

variable {n i k d L : Nat}

theorem pascal_first (n : Nat) : pascal n 0=1 := by cases n <;> rfl

theorem pascal_pos (l : i≤n) : 0<pascal n i := by
  induction n generalizing i with
  | zero => rw [show i=0 by omega]; decide
  | succ n ih =>
    cases i with
    | zero => rw [pascal_first]; decide
    | succ i =>
      rw [pascal]
      have := ih (i:=i) (by omega)
      omega

theorem pascal_cap (n i : Nat) : pascal (n+1) i≤2^n := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i => cases i <;> simp [pascal]
  | succ n ih =>
    cases i with
    | zero => exact Nat.two_pow_pos _
    | succ i =>
      rw [pascal,Nat.pow_succ]
      have := ih i
      have := ih (i+1)
      omega

theorem pascal_next (n i : Nat) :
    pascal (n+1) (i+1)=pascal n i+pascal n (i+1) := rfl

theorem pascal_identity (n i : Nat) :
    (i+1)*pascal (n+1) (i+1)=(n+1)*pascal n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i => cases i <;> simp [pascal]
  | succ n ih =>
    cases i with
    | zero =>
      have u := ih 0
      rw [pascal_next (n+1),pascal_first]
      rw [pascal_first] at u
      omega
    | succ i =>
      have u := ih i
      have v := ih (i+1)
      rw [pascal_next (n+1),Nat.mul_add, Nat.succ_mul (i+1) (pascal (n+1) (i+1)),u,v,
          Nat.succ_mul (n+1),pascal_next n i,Nat.mul_add (n+1)]
      omega

theorem pascal_divides (p : 0<k) (l : k≤n) (inside : n<k+i)
    (muls : ∀ j, 0<j → j≤i → j∣L) : k∣pascal n i*L := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases i with
    | zero => omega
    | succ i =>
      by_cases e : k=n
      · subst n
        cases k with
        | zero => omega
        | succ k =>
          obtain ⟨a,rfl⟩ := muls (i+1) (Nat.succ_pos _) (Nat.le_refl _)
          rw [← Nat.mul_assoc,Nat.mul_comm (pascal _ _),pascal_identity,Nat.mul_assoc]
          exact Nat.dvd_mul_right _ _
      cases n with
      | zero => omega
      | succ n =>
        rw [pascal,Nat.add_mul]
        exact Nat.dvd_add (ih n (by omega) (by omega) (by omega : n<k+i)
          (fun j s t => muls j s (by omega))) (ih n (by omega) (by omega) (by omega) muls)

end Collatz

-- 幂间距/CommonScale.lean
namespace Collatz

structure CommonScale (n L : Nat) : Prop where
  pos : 0<L
  bound : L≤4^n
  all : ∀ k, 0<k → k≤n → k∣L

theorem common_scale (n : Nat) : ∃ L, CommonScale n L := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lo : n≤1
    · exact ⟨1,Nat.succ_pos _,Nat.pow_pos (by decide),fun k l t => by
        rw [show k=1 by omega]; exact Nat.one_dvd _⟩
    let v := (n+1)/2
    have h : v<n := by unfold v; omega
    have u : n≤v+v := by unfold v; omega
    have c : n-1+2*v≤2*n := by unfold v; omega
    obtain ⟨L,w⟩ := ih v h
    refine ⟨pascal n v*L,Nat.mul_pos (pascal_pos (Nat.le_of_lt h)) w.pos,?_,?_⟩
    · have t := pascal_cap (n-1) v
      rw [show n-1+1=n by omega] at t
      apply Nat.le_trans (Nat.mul_le_mul t w.bound)
      rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) c
    intro k l t
    by_cases small : k≤v
    · exact Nat.dvd_mul_left_of_dvd (w.all k l small) _
    exact pascal_divides l t (by omega) w.all

end Collatz

-- 幂间距/EightTerms.lean
namespace Collatz

def padNumer (x : Rat) := (x-2)^2*(x-3)^3*(x-4)^2*(5*x-12)

def formEight (a b c d e f g h i u v : Rat) :=
  a*v^8+b*u*v^7+c*u^2*v^6+d*u^3*v^5+e*u^4*v^4+
    f*u^5*v^3+g*u^6*v^2+h*u^7*v+i*u^8

theorem formEight_nonneg {a b c d e f g h i u v : Rat}
    (l : 0≤u) (r : 0≤v)
    (co : 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 0≤e ∧ 0≤f ∧ 0≤g ∧ 0≤h ∧ 0≤i) :
    0≤formEight a b c d e f g h i u v := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := co
  unfold formEight
  exact (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg ha (Rat.pow_nonneg r))
    (Rat.mul_nonneg (Rat.mul_nonneg hb l) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg hc (Rat.pow_nonneg l)) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg hd (Rat.pow_nonneg l)) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg he (Rat.pow_nonneg l)) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg hf (Rat.pow_nonneg l)) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg hg (Rat.pow_nonneg l)) (Rat.pow_nonneg r)))
    (Rat.mul_nonneg (Rat.mul_nonneg hh (Rat.pow_nonneg l)) r))
    (Rat.mul_nonneg hi (Rat.pow_nonneg l)))

theorem pad_box {x u v C : Rat} (p : 0<C) (l : 0≤u) (r : 0≤v)
    (s : C*(x^4+300*padNumer x)=u) (t : C*(x^4-300*padNumer x)=v) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  have a : 0≤x^4+300*padNumer x := Rat.le_of_mul_le_mul_left
    (c:=C) (by rw [s]; grind) p
  have b : 0≤x^4-300*padNumer x := Rat.le_of_mul_le_mul_left
    (c:=C) (by rw [t]; grind) p
  grind

end Collatz

-- 幂间距/PadBound.lean
namespace Collatz

set_option maxHeartbeats 1200000 in
theorem pad_16 (x : Rat) (l : 16≤8*x) (r : 8*x≤18) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  let u := 8*x-16
  let v := 18-8*x
  have hu : 0≤u := by unfold u; grind
  have hv : 0≤v := by unfold v; grind
  have a : 0≤formEight 268435456 2281701376 10997465088 29014097920 43733549056 39114178560 20653719552 5977608192 734800896 u v :=
    formEight_nonneg hu hv (by decide)
  have b : 0≤formEight 268435456 2281701376 5964300288 6994001920 4018733056 1394933760 813514752 519892992 125162496 u v :=
    formEight_nonneg hu hv (by decide)
  apply pad_box (C:=4294967296) (by decide) a b <;>
    unfold u v padNumer formEight <;> grind only

set_option maxHeartbeats 1200000 in
theorem pad_18 (x : Rat) (l : 18≤8*x) (r : 8*x≤26) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  let u := 8*x-18
  let v := 26-8*x
  have hu : 0≤u := by unfold u; grind
  have hv : 0≤v := by unfold v; grind
  have a : 0≤formEight 734800896 5481603072 7954993152 1107025920 74816014336 76700016640 34246299648 11463172096 2165533696 u v :=
    formEight_nonneg hu hv (by decide)
  have b : 0≤formEight 125162496 2926927872 27844964352 85573509120 55721998336 48505200640 40447438848 13877764096 1578013696 u v :=
    formEight_nonneg hu hv (by decide)
  apply pad_box (C:=281474976710656) (by decide) a b <;>
    unfold u v padNumer formEight <;> grind only

set_option maxHeartbeats 1200000 in
theorem pad_26 (x : Rat) (l : 26≤8*x) (r : 8*x≤29) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  let u := 8*x-26
  let v := 29-8*x
  have hu : 0≤u := by unfold u; grind
  have hv : 0≤v := by unfold v; grind
  have a : 0≤formEight 2165533696 19522181120 78078939136 180269258240 260968940416 240281951360 135927554176 42749595680 5691860476 u v :=
    formEight_nonneg hu hv (by decide)
  have b : 0≤formEight 1578013696 12153989120 39133966336 67470256640 66153356416 36042892160 9895010176 1205235680 102185476 u v :=
    formEight_nonneg hu hv (by decide)
  apply pad_box (C:=110075314176) (by decide) a b <;>
    unfold u v padNumer formEight <;> grind only

set_option maxHeartbeats 1200000 in
theorem pad_29 (x : Rat) (l : 29≤8*x) (r : 8*x≤32) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  let u := 8*x-29
  let v := 32-8*x
  have hu : 0≤u := by unfold u; grind
  have hv : 0≤v := by unfold v; grind
  have a : 0≤formEight 5691860476 48320171936 174921587968 349836154880 418799620096 304653271040 131860529152 32749125632 4294967296 u v :=
    formEight_nonneg hu hv (by decide)
  have b : 0≤formEight 102185476 429731936 4466483968 27236526080 76406788096 111426928640 86562045952 32749125632 4294967296 u v :=
    formEight_nonneg hu hv (by decide)
  apply pad_box (C:=110075314176) (by decide) a b <;>
    unfold u v padNumer formEight <;> grind only

theorem pad_bound (x : Rat) (l : 2≤x) (r : x≤4) :
    -x^4≤300*padNumer x ∧ 300*padNumer x≤x^4 := by
  by_cases a : 8*x≤18
  · exact pad_16 x (by grind) a
  by_cases b : 8*x≤26
  · exact pad_18 x (by grind) b
  by_cases c : 8*x≤29
  · exact pad_26 x (by grind) c
  exact pad_29 x (by grind) (by grind)

end Collatz

-- 幂间距/RatOrder.lean
namespace Collatz

variable {a b c d : Rat}

theorem qtrans (l : a≤b) (u : b≤c) : a≤c := by grind

theorem qadd (l : a≤b) (u : c≤d) : a+c≤b+d := by grind

theorem qmul (l : a≤b) (u : c≤d) (p : 0≤c) (r : 0≤b) :
    a*c≤b*d :=
  qtrans (Rat.mul_le_mul_of_nonneg_right l p) (Rat.mul_le_mul_of_nonneg_left u r)

theorem qpow_le (p : 0≤a) (l : a≤b) (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact qmul ih l p (Rat.pow_nonneg (by grind))

theorem qpow_mul (a b : Rat) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,ih,Rat.pow_succ a,Rat.pow_succ b]; grind

theorem qpow_add (a : Rat) (n k : Nat) : a^(n+k)=a^n*a^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ a k]; grind

theorem qone (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ,ih]; simp

theorem qdiv_le (p : 0<c) : a/c≤b ↔ a≤b*c := by
  have t := Rat.div_mul_cancel (a:=a) (by grind : c≠0)
  constructor
  · intro l; rw [← t]; exact Rat.mul_le_mul_of_nonneg_right l (by grind)
  intro l; apply Rat.le_of_mul_le_mul_right _ p; rwa [t]

theorem qle_div (p : 0<c) : a≤b/c ↔ a*c≤b := by
  have t := Rat.div_mul_cancel (a:=b) (by grind : c≠0)
  constructor
  · intro l; rw [← t]; exact Rat.mul_le_mul_of_nonneg_right l (by grind)
  intro l; apply Rat.le_of_mul_le_mul_right _ p; rwa [t]

theorem qrecip (p : 0<a) (l : a≤b) : 1/b≤1/a := by
  have d := Rat.div_mul_cancel (a:=1) (by grind : b≠0)
  have e : 0≤1/b := (qle_div (by grind : 0<b)).mpr (by grind)
  have t := Rat.mul_le_mul_of_nonneg_left l e
  exact (qle_div p).mpr (by grind)

theorem qnat {n : Nat} (p : 0<n) : 0<(n:Rat) := Rat.natCast_pos.mpr p

theorem qnat_succ (n : Nat) : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp

end Collatz

-- 幂间距/HarmonicGrid.lean
namespace Collatz

def qsum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => qsum f k + f k

def beta (i : Nat) : Rat := 1/(i:Rat)

def harm := qsum (fun i => beta (i+1))

def logGrid (a b n : Nat) := harm (b*n)-harm (a*n)

theorem beta_id {n : Nat} (p : 0<n) : beta n*(n:Rat)=1 :=
  Rat.div_mul_cancel (by have := qnat p; grind)

theorem beta_nn (n : Nat) : 0≤beta n := by
  cases n with
  | zero => decide +kernel
  | succ k => exact (qle_div (qnat (Nat.succ_pos k))).mpr (by grind)

theorem beta_anti {n k : Nat} (p : 0<n) (h : n≤k) : beta k≤beta n :=
  qrecip (qnat p) (Rat.natCast_le_natCast.mpr h)

theorem increments_le {a b : Nat} (l : a≤b) (f g : Nat → Rat)
    (h : ∀ k, a≤k → k<b → f (k+1)-f k≤g (k+1)-g k) :
    f b-f a≤g b-g a := by
  induction b with
  | zero => have : a=0 := by omega
            rw [this]; grind
  | succ b ih =>
    by_cases m : a≤b
    · have := ih m (fun k e r => h k e (by omega))
      have := h b m (by omega)
      grind
    rw [show a=b+1 by omega]; grind

theorem harm_step (k : Nat) : harm (k+1)-harm k=beta (k+1) := by
  unfold harm; rw [qsum]; grind

theorem harm_bound {a b : Nat} (p : 0<a) (l : a≤b) :
    ((b:Rat)-a)*beta b≤harm b-harm a ∧ harm b-harm a≤((b:Rat)-a)*beta a := by
  constructor
  · rw [show ((b:Rat)-a)*beta b=b*beta b-a*beta b by grind]
    apply increments_le l (fun i => (i:Rat)*beta b) harm
    intro k e r
    rw [harm_step,qnat_succ]
    have := beta_anti (Nat.succ_pos k) r
    grind
  rw [show ((b:Rat)-a)*beta a=b*beta a-a*beta a by grind]
  apply increments_le l harm (fun i => (i:Rat)*beta a)
  intro k e _
  rw [harm_step,qnat_succ]
  have := beta_anti p (show a≤k+1 by omega)
  grind

theorem beta_scale {n r : Nat} (p : 0<n) (s : 0<r) : (r:Rat)*beta (r*n)=beta n := by
  have t := beta_id (Nat.mul_pos s p)
  rw [Rat.natCast_mul] at t
  have := beta_id p
  grind

theorem grid_scale {a b n r : Nat} (p : 0<a) (l : a≤b) (s : 0<n) (t : 0<r) :
    logGrid a b n≤logGrid a b (r*n) ∧
    logGrid a b (r*n)≤logGrid a b n+beta n := by
  have h := Nat.mul_le_mul_right n l
  have j := Nat.le_mul_of_pos_left n p
  have step : ∀ k, a*n≤k →
      beta (k+1)≤harm (r*(k+1))-harm (r*k) ∧
      harm (r*(k+1))-harm (r*k)≤beta k := by
    intro k e
    have v : 0<k := by omega
    have w := harm_bound (Nat.mul_pos t v) (Nat.mul_le_mul_left r (Nat.le_succ k))
    rw [Rat.natCast_mul,Rat.natCast_mul,qnat_succ,
      show (r:Rat)*((k:Rat)+1)-r*k=r by grind,
      beta_scale (by omega) t,beta_scale v t] at w
    exact w
  unfold logGrid
  rw [Nat.mul_left_comm b r,Nat.mul_left_comm a r]
  constructor
  · apply increments_le h harm (fun i => harm (r*i))
    intro k e _
    rw [harm_step]; exact (step k e).1
  have w := increments_le h (fun i => harm (r*i)) (fun i => harm i - beta i)
    (fun k e _ => by have := (step k e).2; have := harm_step k; grind)
  have := beta_nn (b*n)
  have := beta_anti s j
  grind

end Collatz

-- 幂间距/GridPowers.lean
namespace Collatz

theorem grid_power {a b n : Nat} (p : 0<a) (l : a≤b) (s : 0<n)
    (z r : Nat) (t : 0<r) :
    (z:Rat)*logGrid a b n≤logGrid (a^z) (b^z) (r*n) ∧
    logGrid (a^z) (b^z) (r*n)≤z*(logGrid a b n+beta n) := by
  induction z generalizing r with
  | zero => simp [logGrid]; grind
  | succ z ih =>
    have w := ih (b*r) (Nat.mul_pos (by omega) t)
    have u := grid_scale p l s (Nat.mul_pos (Nat.pow_pos (n:=z) p) t)
    have d : logGrid (a^(z+1)) (b^(z+1)) (r*n)=
        logGrid (a^z) (b^z) (b*r*n)+logGrid a b (a^z*r*n) := by
      unfold logGrid
      rw [Nat.pow_succ,Nat.pow_succ]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      grind
    rw [d,qnat_succ]
    grind

theorem grid_range {a b n : Nat} (p : 0<a) (l : a≤b) (s : 0<n) :
    ((b:Rat)-a)*beta b≤logGrid a b n ∧ logGrid a b n≤((b:Rat)-a)*beta a := by
  have w := harm_bound (Nat.mul_pos p s) (Nat.mul_le_mul_right n l)
  rw [Rat.natCast_mul,Rat.natCast_mul,Nat.mul_comm b n,Nat.mul_comm a n] at w
  have u := beta_scale (Nat.lt_of_lt_of_le p l) s
  have v := beta_scale p s
  unfold logGrid
  rw [Nat.mul_comm b n,Nat.mul_comm a n,← u,← v]
  grind

def trial (u v n : Nat) := (v:Rat)*logGrid 3 4 n-u*logGrid 2 3 n

theorem trial_sandwich {u v n X Y : Nat} (s : 0<n) (l : Y<X)
    (x : X=4^v*2^u) (y : Y=3^v*3^u) :
    ((X:Rat)-Y)*beta X≤trial u v n+v*beta n ∧
    trial u v n≤((X:Rat)-Y)*beta Y+u*beta n := by
  have w := grid_range (show 0<Y by rw [y]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.le_of_lt l) s
  have a := grid_power (by decide : 0<3) (by decide : 3≤4) s v (2^u) (Nat.pow_pos (by decide))
  have b := grid_power (by decide : 0<2) (by decide : 2≤3) s u (3^v) (Nat.pow_pos (by decide))
  have d : logGrid Y X n=logGrid (3^v) (4^v) (2^u*n)-logGrid (2^u) (3^u) (3^v*n) := by
    unfold logGrid
    rw [x,y]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    grind
  rw [d] at w
  unfold trial
  grind

end Collatz

-- 幂间距/GridArea.lean
namespace Collatz

def node (n k : Nat) := (k:Rat)/(n:Rat)

def samples (f : Rat → Rat) (n : Nat) :=
  qsum (fun i => f (node n (i+1))*beta (i+1))

def area (f : Rat → Rat) (a b n : Nat) := samples f n (b*n)-samples f n (a*n)

theorem grid_sample_step (f : Rat → Rat) (n k : Nat) :
    samples f n (k+1)-samples f n k=f (node n (k+1))*beta (k+1) := by
  unfold samples; rw [qsum]; grind

theorem area_const (c : Rat) (a b n : Nat) :
    area (fun _ => c) a b n=c*logGrid a b n := by
  have e (k : Nat) : samples (fun _ => c) n k=c*harm k := by
    induction k with
    | zero => simp [samples,harm,qsum]
    | succ k ih =>
      have := grid_sample_step (fun _ => c) n k
      have := harm_step k
      grind
  unfold area logGrid; rw [e,e]; grind

theorem area_add (f g : Rat → Rat) (a b n : Nat) :
    area (fun x => f x+g x) a b n=area f a b n+area g a b n := by
  have e (k : Nat) : samples (fun x => f x+g x) n k=samples f n k+samples g n k := by
    induction k with
    | zero => simp [samples,qsum]; grind
    | succ k ih =>
      have := grid_sample_step (fun x => f x+g x) n k
      have := grid_sample_step f n k
      have := grid_sample_step g n k
      grind
  unfold area; rw [e,e]; grind

theorem area_mul (f : Rat → Rat) (c : Rat) (a b n : Nat) :
    area (fun x => c*f x) a b n=c*area f a b n := by
  have e (k : Nat) : samples (fun x => c*f x) n k=c*samples f n k := by
    induction k with
    | zero => simp [samples,qsum]
    | succ k ih =>
      have := grid_sample_step (fun x => c*f x) n k
      have := grid_sample_step f n k
      grind
  unfold area; rw [e,e]; grind

theorem node_times {n : Nat} (p : 0<n) (k : Nat) : node n k*(n:Rat)=k :=
  Rat.div_mul_cancel (by have := qnat p; grind)

theorem node_end {n : Nat} (p : 0<n) (a : Nat) : node n (a*n)=a := by
  have := node_times p (a*n)
  rw [Rat.natCast_mul] at this
  have := qnat p
  grind

theorem area_le {a b n : Nat} (l : a≤b) (p : 0<n) (f g : Rat → Rat)
    (h : ∀ x : Rat, (a:Rat)≤x → x≤b → f x≤g x) : area f a b n≤area g a b n := by
  apply increments_le (Nat.mul_le_mul_right n l) (samples f n) (samples g n)
  intro k e r
  rw [grid_sample_step,grid_sample_step]
  apply Rat.mul_le_mul_of_nonneg_right _ (beta_nn _)
  apply h
  · apply (qle_div (qnat p)).mpr
    rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr (by omega)
  apply (qdiv_le (qnat p)).mpr
  rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr r

theorem area_bound {a n : Nat} (t : 0<a) (p : 0<n) (f : Rat → Rat)
    {c d : Rat} (u : c≤0) (v : 0≤d)
    (h : ∀ x : Rat, (a:Rat)≤x → x≤((a+1:Nat):Rat) → c≤f x ∧ f x≤d) :
    c≤area f a (a+1) n ∧ area f a (a+1) n≤d := by
  have s := Nat.le_succ a
  have x := area_le s p (fun _ => c) f (fun z i j => (h z i j).1)
  have y := area_le s p f (fun _ => d) (fun z i j => (h z i j).2)
  rw [area_const] at x
  rw [area_const] at y
  have w := (grid_range t s p).2
  rw [qnat_succ] at w
  have := beta_anti (by decide : 0<1) t
  have : beta 1=1 := by decide +kernel
  have l : logGrid a (a+1) n≤1 := by grind
  have := Rat.mul_le_mul_of_nonneg_left l v
  have := Rat.mul_le_mul_of_nonneg_left l (show 0≤ -c by grind)
  grind

end Collatz

-- 幂间距/GridDifferences.lean
namespace Collatz

theorem qbern {r : Rat} (p : 0≤r) (q : r≤1) (d : Nat) :
    0≤r^d ∧ r^d≤1 ∧ (d:Rat)*(1-r)*r^d≤1-r^d ∧ 1-r^d≤d*(1-r) := by
  induction d with
  | zero => simp; grind
  | succ d ih =>
    obtain ⟨h,i,l,u⟩ := ih
    have s := Rat.mul_le_mul_of_nonneg_left q h
    have t : r^d*r≤r^d := by grind
    have := Rat.mul_nonneg h p
    have := Rat.mul_le_mul_of_nonneg_left t
      (Rat.mul_nonneg (show (0:Rat)≤d from Rat.natCast_nonneg) (show 0≤1-r by grind))
    have := Rat.mul_le_mul_of_nonneg_left t (show 0≤1-r by grind)
    have := Rat.mul_le_mul_of_nonneg_left i (show 0≤1-r by grind)
    rw [qnat_succ,Rat.pow_succ]
    grind

theorem grid_pair {d n k : Nat} {V W : Rat} (h : 0<d) (p : 0<n) (t : n≤k)
    (w : 0≤W) (e : V=W*(1-beta (k+1))^d) :
    0≤W-V ∧ (beta d-beta n)*(W-V)≤V*beta (k+1) ∧
    V*beta (k+1)≤beta d*(W-V) ∧ beta d*(W-V)≤W*beta (k+1) ∧
    W*beta (k+1)≤(beta d+beta n)*(W-V) := by
  have a := beta_anti p (Nat.le.step t)
  have b := beta_anti (by decide : 0<1) (Nat.succ_pos k)
  have : beta 1=1 := by decide +kernel
  have := beta_nn (k+1)
  obtain ⟨_,i,l,u⟩ := qbern (show 0≤1-beta (k+1) by grind) (by grind) d
  have m : 0≤W-V := by
    have := Rat.mul_le_mul_of_nonneg_left i w; grind
  have lo : (d:Rat)*(V*beta (k+1))≤W-V := by
    have := Rat.mul_le_mul_of_nonneg_left l w; grind
  have hi : W-V≤(d:Rat)*(W*beta (k+1)) := by
    have := Rat.mul_le_mul_of_nonneg_left u w; grind
  have := Rat.mul_le_mul_of_nonneg_left lo (beta_nn d)
  have := Rat.mul_le_mul_of_nonneg_left hi (beta_nn d)
  have := beta_id h
  have := Rat.mul_le_mul_of_nonneg_left a m
  grind

theorem node_move {n : Nat} (p : 0<n) (k : Nat) :
    node n k=node n (k+1)*(1-beta (k+1)) := by
  have := qnat p
  have := node_times p k
  have t := node_times p (k+1)
  have u := beta_id (Nat.succ_pos k)
  rw [qnat_succ] at t u
  grind

theorem node_pos {n k : Nat} (p : 0<n) (l : 0<k) : 0<node n k := by
  have := qnat l
  have := node_times p k
  by_cases a : node n k≤0
  · have := Rat.mul_le_mul_of_nonneg_right a (show 0≤(n:Rat) from Rat.natCast_nonneg)
    grind
  grind

end Collatz

-- 幂间距/TrackArea.lean
namespace Collatz

def Tracked (f : Rat → Rat) (a b L : Nat) (A : Rat) :=
  ∃ R : Int, ∃ C : Rat, 0≤C ∧ ∀ n, 0<n →
    -(C*beta n)≤(L:Rat)*(area f a b n-A*logGrid a b n)-(R:Rat) ∧
    (L:Rat)*(area f a b n-A*logGrid a b n)-(R:Rat)≤C*beta n

variable {f g : Rat → Rat} {a b L d : Nat} {A B : Rat}

theorem tracked_const (a b L : Nat) (c : Rat) :
    Tracked (fun _ => c) a b L c := by
  refine ⟨0,0,by grind,fun n _ => ?_⟩
  rw [area_const]; simp; grind

theorem Tracked.add (s : Tracked f a b L A) (t : Tracked g a b L B) :
    Tracked (fun x => f x+g x) a b L (A+B) := by
  obtain ⟨R,C,c,x⟩ := s
  obtain ⟨T,D,k,y⟩ := t
  refine ⟨R+T,C+D,Rat.add_nonneg c k,fun n p => ?_⟩
  have := x n p
  have := y n p
  rw [area_add,Rat.intCast_add]
  grind

theorem Tracked.scale (s : Tracked f a b L 0) (z : Int) :
    Tracked (fun x => (z:Rat)*f x) a b L 0 := by
  obtain ⟨R,C,c,x⟩ := s
  by_cases h : 0≤(z:Rat)
  · refine ⟨z*R,z*C,Rat.mul_nonneg h c,fun n p => ?_⟩
    have := Rat.mul_le_mul_of_nonneg_left (x n p).1 h
    have := Rat.mul_le_mul_of_nonneg_left (x n p).2 h
    rw [area_mul,Rat.intCast_mul]
    grind
  have t : 0≤ -(z:Rat) := by grind
  refine ⟨z*R,-(z:Rat)*C,Rat.mul_nonneg t c,fun n p => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (x n p).1 t
  have := Rat.mul_le_mul_of_nonneg_left (x n p).2 t
  rw [area_mul,Rat.intCast_mul]
  grind

theorem Tracked.eqOn (s : Tracked f a b L A) (l : a≤b)
    (e : ∀ x : Rat, (a:Rat)≤x → x≤b → g x=f x) : Tracked g a b L A := by
  obtain ⟨R,C,c,x⟩ := s
  refine ⟨R,C,c,fun n p => ?_⟩
  have := x n p
  have := area_le l p f g (fun z i j => by rw [e z i j]; grind)
  have := area_le l p g f (fun z i j => by rw [e z i j]; grind)
  have : area f a b n=area g a b n := by grind
  rw [← this]; exact x n p

theorem tracked_power (l : a≤b) (p : 0<a) (t : 0<d) (div : d∣L)
    (f g : Rat → Rat) (R : Int) (e : g b-g a=(R:Rat))
    (h : ∀ n k : Nat, 0<n → n≤k →
      (beta d-beta n)*(g (node n (k+1))-g (node n k))≤f (node n (k+1))*beta (k+1) ∧
      f (node n (k+1))*beta (k+1)≤(beta d+beta n)*(g (node n (k+1))-g (node n k)) ∧
      g (node n k)≤g (node n (k+1))) :
    Tracked f a b L 0 := by
  have pos : 0≤(R:Rat) := by
    have w := increments_le l (fun _ => 0) (fun k => g (node 1 k)) (fun k z _ => by
      have := (h 1 k (by decide) (by omega)).2.2; grind)
    have y (k : Nat) : node 1 k=k := by simpa using node_end (by decide : 0<1) k
    rw [y,y] at w; grind
  obtain ⟨j,rfl⟩ := div
  have nn : (0:Rat)≤↑(d*j) := Rat.natCast_nonneg
  refine ⟨(j:Int)*R,↑(d*j)*(R:Rat),Rat.mul_nonneg nn pos,fun n u => ?_⟩
  have q := Nat.mul_le_mul_right n l
  have r := Nat.le_mul_of_pos_left n p
  have i := increments_le q (fun k => (beta d-beta n)*g (node n k)) (samples f n)
    (fun k w _ => by rw [grid_sample_step]; have := (h n k u (by omega)).1; grind)
  have o := increments_le q (samples f n) (fun k => (beta d+beta n)*g (node n k))
    (fun k w _ => by rw [grid_sample_step]; have := (h n k u (by omega)).2.1; grind)
  rw [node_end u,node_end u] at i o
  clear h
  have low : (beta d-beta n)*(R:Rat)≤area f a b n := by unfold area; rw [← e]; grind only
  have high : area f a b n≤(beta d+beta n)*(R:Rat) := by unfold area; rw [← e]; grind only
  have lo := Rat.mul_le_mul_of_nonneg_left low nn
  have hi := Rat.mul_le_mul_of_nonneg_left high nn
  have z : (↑(d*j):Rat)*beta d=j := by rw [Rat.natCast_mul]; have := beta_id t; grind
  rw [Rat.intCast_mul,Rat.intCast_natCast]
  rw [show (↑(d*j):Rat)*((beta d-beta n)*(R:Rat))=
      (↑(d*j):Rat)*beta d*R-↑(d*j)*R*beta n by grind only,z] at lo
  rw [show (↑(d*j):Rat)*((beta d+beta n)*(R:Rat))=
      (↑(d*j):Rat)*beta d*R+↑(d*j)*R*beta n by grind only,z] at hi
  grind only

end Collatz

-- 幂间距/LaurentGrid.lean
namespace Collatz

structure Segment12 (a b : Nat) : Prop where
  pos : 0<a
  le : a≤b
  left : ∃ c : Nat, 12/(a:Rat)=c
  right : ∃ c : Nat, 12/(b:Rat)=c

variable {a b d L : Nat}

theorem tracked_up (s : Segment12 a b) (t : 0<d) (div : d∣L) :
    Tracked (fun x => x^d) a b L 0 := by
  apply tracked_power s.le s.pos t div _ (fun x => x^d) ((↑(b^d):Int)-↑(a^d))
  · simp only [Rat.intCast_sub,Rat.intCast_natCast,Rat.natCast_pow]
  intro n k p l
  have u := node_pos p (Nat.succ_pos k)
  have w := grid_pair t p l (Rat.pow_nonneg (show 0≤node n (k+1) by grind))
    (V:=node n k^d) (by rw [node_move p k,qpow_mul])
  have := Rat.mul_nonneg (beta_nn n) w.1
  grind only

theorem invert_node {n k : Nat} (p : 0<n) (l : n≤k) :
    12/node n (k+1)=12/node n k*(1-beta (k+1)) := by
  have i := node_pos p (show 0<k by omega)
  have j := node_pos p (Nat.succ_pos k)
  have a := Rat.div_mul_cancel (a:=12) (show node n k≠0 by grind)
  have b := Rat.div_mul_cancel (a:=12) (show node n (k+1)≠0 by grind)
  have := node_move p k
  grind only

theorem tracked_down (s : Segment12 a b) (t : 0<d) (div : d∣L) :
    Tracked (fun x => (12/x)^d) a b L 0 := by
  obtain ⟨c,r⟩ := s.left
  obtain ⟨e,w⟩ := s.right
  apply tracked_power s.le s.pos t div _ (fun x => -((12/x)^d)) ((↑(c^d):Int)-↑(e^d))
  · rw [r,w,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_natCast,
      Rat.natCast_pow,Rat.natCast_pow]
    grind
  intro n k p l
  have u : 0≤12/node n k := (qle_div (node_pos p (show 0<k by omega))).mpr (by grind)
  have h := grid_pair t p l (Rat.pow_nonneg u) (V:=(12/node n (k+1))^d)
    (by rw [invert_node p l,qpow_mul])
  have := Rat.mul_nonneg (beta_nn n) h.1
  grind only

theorem seg23 : Segment12 2 3 :=
  ⟨by decide,by decide,⟨6,by decide +kernel⟩,⟨4,by decide +kernel⟩⟩

theorem seg34 : Segment12 3 4 :=
  ⟨by decide,by decide,⟨4,by decide +kernel⟩,⟨3,by decide +kernel⟩⟩

end Collatz

-- 幂间距/PositiveCone.lean
namespace Collatz

def mon (c i j : Nat) (x y : Rat) := (c:Rat)*x^i*y^j

inductive Cone (D : Nat) : (Rat → Rat → Rat) → Prop where
  | atom (c i j : Nat) (l : i≤D) (r : j≤D) : Cone D (mon c i j)
  | add {f g} : Cone D f → Cone D g → Cone D (fun x y => f x y+g x y)

variable {D E : Nat} {f g : Rat → Rat → Rat}

theorem Cone.mul (u : Cone D f) (v : Cone E g) :
    Cone (D+E) (fun x y => f x y*g x y) := by
  induction u with
  | atom c i j l r =>
    induction v with
    | atom k a b p q =>
      have w : (fun x y => mon c i j x y*mon k a b x y)=mon (c*k) (i+a) (j+b) := by
        funext x y; unfold mon; rw [Rat.natCast_mul,qpow_add,qpow_add]; grind
      rw [w]
      exact Cone.atom _ _ _ (by omega) (by omega)
    | @add g h _ _ s t =>
      have e : (fun x y => mon c i j x y*(g x y+h x y))=
          fun x y => mon c i j x y*g x y+mon c i j x y*h x y := by funext x y; grind
      rw [e]; exact s.add t
  | @add f h _ _ s t =>
    have e : (fun x y => (f x y+h x y)*g x y)=
        fun x y => f x y*g x y+h x y*g x y := by funext x y; grind
    rw [e]; exact s.add t

theorem Cone.pow (u : Cone D f) (n : Nat) :
    Cone (D*n) (fun x y => (f x y)^n) := by
  induction n with
  | zero =>
    have e : (fun x y => (f x y)^0)=mon 1 0 0 := by funext x y; simp [mon]
    rw [e]; exact Cone.atom _ _ _ (by omega) (by omega)
  | succ n ih =>
    simp only [Nat.mul_succ,Rat.pow_succ]
    exact ih.mul u

def diagEval (f : Rat → Rat → Rat) (x : Rat) := f (-x) (-(12/x))

theorem mon_const {i c : Nat} (x : Rat) (p : 0<x) :
    diagEval (mon c i i) x=(c:Rat)*12^i := by
  have u := Rat.div_mul_cancel (a:=12) (show x≠0 by grind)
  have e : -x * -(12/x)=12 := by grind
  unfold diagEval mon
  rw [Rat.mul_assoc,← qpow_mul,e]

theorem mon_x (c i d : Nat) (x : Rat) (p : 0<x) :
    diagEval (mon c (i+d) i) x=(((c:Int)*12^i*(-1)^d:Int):Rat)*x^d := by
  have e := mon_const (i:=i) (c:=c) x p
  unfold diagEval mon at *
  rw [qpow_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_ofNat,Rat.intCast_ofNat]
  have w : (-1:Rat)^d*x^d=(-x)^d := by
    rw [← qpow_mul,show (-1:Rat)*x= -x by grind]
  grind only

theorem mon_y (c i d : Nat) (x : Rat) (p : 0<x) :
    diagEval (mon c i (i+d)) x=(((c:Int)*12^i*(-1)^d:Int):Rat)*(12/x)^d := by
  have e := mon_const (i:=i) (c:=c) x p
  unfold diagEval mon at *
  rw [qpow_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_ofNat,Rat.intCast_ofNat]
  have w : (-1:Rat)^d*(12/x)^d=(-(12/x))^d := by
    rw [← qpow_mul,show (-1:Rat)*(12/x)= -(12/x) by grind]
  grind only

end Collatz

-- 幂间距/ConeBounds.lean
namespace Collatz

theorem qzero_pow (n : Nat) (p : 0<n) : (0:Rat)^n=0 := by
  cases n with
  | zero => omega
  | succ k => rw [Rat.pow_succ]; simp

theorem mon_nn (c i j : Nat) : 0≤mon c i j 3 4 :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg (by grind)))
    (Rat.pow_nonneg (by grind))

theorem mon_bound (c i : Nat) : mon c i i 0 0≤(c:Rat)*12^i ∧
    (c:Rat)*12^i≤mon c i i 3 4 := by
  have e : mon c i i 3 4=(c:Rat)*12^i := by
    unfold mon; rw [Rat.mul_assoc,← qpow_mul,show (3:Rat)*4=12 by grind]
  rw [← e]
  by_cases h : i=0
  · rw [h]; simp [mon]
  have := mon_nn c i i
  rw [show mon c i i 0 0=0 by unfold mon; rw [qzero_pow i (by omega)]; simp]
  grind

theorem Cone.bounds {D L : Nat} {f : Rat → Rat → Rat} (s : Cone D f)
    (t : CommonScale D L) :
    ∃ A : Rat, f 0 0≤A ∧ A≤f 3 4 ∧
      ∀ a b, Segment12 a b → Tracked (diagEval f) a b L A := by
  induction s with
  | @add f g _ _ u v =>
    obtain ⟨A,l,r,h⟩ := u
    obtain ⟨B,i,j,m⟩ := v
    exact ⟨A+B,qadd l i,qadd r j,fun a b p => (h a b p).add (m a b p)⟩
  | atom c i j l r =>
    by_cases e : i=j
    · subst j
      refine ⟨(c:Rat)*12^i,(mon_bound c i).1,(mon_bound c i).2,fun a b p => ?_⟩
      apply (tracked_const a b L _).eqOn p.le
      intro x k _
      exact mon_const x (by have := qnat p.pos; grind)
    refine ⟨0,?_,mon_nn _ _ _,fun a b p => ?_⟩
    · unfold mon
      by_cases h : 0<i
      · rw [qzero_pow i h]; grind
      rw [qzero_pow j (by omega)]; grind
    by_cases u : j<i
    · have m : 0<i-j := by omega
      apply ((tracked_up p m (t.all _ m (by omega))).scale
        ((c:Int)*12^j*(-1)^(i-j))).eqOn p.le
      intro x k _
      have w := mon_x c j (i-j) x (by have := qnat p.pos; grind)
      rw [show j+(i-j)=i by omega] at w
      exact w
    have m : 0<j-i := by omega
    apply ((tracked_down p m (t.all _ m (by omega))).scale
      ((c:Int)*12^i*(-1)^(j-i))).eqOn p.le
    intro x k _
    have w := mon_y c i (j-i) x (by have := qnat p.pos; grind)
    rw [show i+(j-i)=j by omega] at w
    exact w

end Collatz

-- 幂间距/KernelPoly.lean
namespace Collatz

def hp (x y : Rat) := mon 1 0 4 x y+
  mon 35 0 3 x y+
  mon 531 0 2 x y+
  mon 4561 0 1 x y+
  mon 24260 0 0 x y+
  mon 6819 1 0 x y+
  mon 1187 2 0 x y+
  mon 117 3 0 x y+
  mon 5 4 0 x y

def lead (x y : Rat) := mon 3 0 0 x y + mon 1 1 0 x y

def kernelPoly (s : Nat) (x y : Rat) := lead x y * hp x y^(2*s)

def kernelF (s : Nat) := diagEval (kernelPoly s)

def errPad (s : Nat) := beta (300^(2*s))

theorem hp_cone : Cone 4 hp := by
  unfold hp
  exact (Cone.add (Cone.add (Cone.add (Cone.add (Cone.add (Cone.add (Cone.add (Cone.add (Cone.atom 1 0 4 (by decide) (by decide))
    (Cone.atom 35 0 3 (by decide) (by decide)))
    (Cone.atom 531 0 2 (by decide) (by decide)))
    (Cone.atom 4561 0 1 (by decide) (by decide)))
    (Cone.atom 24260 0 0 (by decide) (by decide)))
    (Cone.atom 6819 1 0 (by decide) (by decide)))
    (Cone.atom 1187 2 0 (by decide) (by decide)))
    (Cone.atom 117 3 0 (by decide) (by decide)))
    (Cone.atom 5 4 0 (by decide) (by decide)))

theorem lead_cone : Cone 1 lead := by
  unfold lead
  exact Cone.add (Cone.atom 3 0 0 (by decide) (by decide))
    (Cone.atom 1 1 0 (by decide) (by decide))

theorem kernel_bounds {s L : Nat} (t : CommonScale (8*s+1) L) :
    ∃ A : Rat, 0<A ∧ A≤6*(88200:Rat)^(2*s) ∧
      Tracked (kernelF s) 2 3 L A ∧ Tracked (kernelF s) 3 4 L A := by
  have w : Cone (8*s+1) (kernelPoly s) := by
    rw [show 8*s+1=1+4*(2*s) by omega]
    exact lead_cone.mul (hp_cone.pow _)
  obtain ⟨A,l,r,h⟩ := w.bounds t
  unfold kernelPoly at l r
  rw [show lead 0 0=3 by decide +kernel,show hp 0 0=24260 by decide +kernel] at l
  rw [show lead 3 4=6 by decide +kernel,show hp 3 4=88200 by decide +kernel] at r
  have := Rat.mul_pos (by decide : (0:Rat)<3) (Rat.pow_pos (n:=2*s) (by decide : (0:Rat)<24260))
  exact ⟨A,by grind,r,h _ _ seg23,h _ _ seg34⟩

theorem hp_id (x y : Rat) (e : x*y=12) : x^4*hp (-x) (-y)=padNumer x := by
  unfold hp padNumer mon
  simp only [Rat.natCast_ofNat]
  grind only

theorem kernel_value (s : Nat) (x : Rat) :
    kernelF s x=(3-x)*hp (-x) (-(12/x))^(2*s) := by
  have e (y : Rat) : lead (-x) y=3-x := by unfold lead mon; simp; grind
  unfold kernelF diagEval kernelPoly
  rw [e]

end Collatz

-- 幂间距/KernelArea.lean
namespace Collatz

theorem qpow_iter (x : Rat) (d s : Nat) : x^(d*s)=(x^d)^s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ,qpow_add,ih,Rat.pow_succ]

theorem kernel_height (s : Nat) (x : Rat) (l : 2≤x) (r : x≤4) :
    0≤hp (-x) (-(12/x))^(2*s) ∧ hp (-x) (-(12/x))^(2*s)≤errPad s := by
  let w := hp (-x) (-(12/x))
  have e : x*(12/x)=12 := by
    have := Rat.div_mul_cancel (a:=12) (show x≠0 by grind)
    grind
  have h := pad_bound x l r
  rw [← hp_id x _ e] at h
  have p := Rat.pow_pos (n:=4) (show 0<x by grind)
  have a : -1≤300*w := Rat.le_of_mul_le_mul_left (c:=x^4) (by unfold w; grind only) p
  have b : 300*w≤1 := Rat.le_of_mul_le_mul_left (c:=x^4) (by unfold w; grind only) p
  have d : 0≤w^2 := by
    by_cases y : 0≤w
    · exact Rat.pow_nonneg y
    have := Rat.pow_nonneg (n:=2) (show 0≤ -w by grind); grind
  have z : (300:Rat)^2*w^2≤1 := by
    have := Rat.mul_nonneg (show 0≤1-300*w by grind) (show 0≤1+300*w by grind)
    grind
  have y := qpow_le (Rat.mul_nonneg (Rat.pow_nonneg (by decide : (0:Rat)≤300)) d) z s
  rw [qone,qpow_mul,← qpow_iter,← qpow_iter] at y
  change 0≤w^(2*s) ∧ w^(2*s)≤1/(↑(300^(2*s):Nat):Rat)
  constructor
  · rw [qpow_iter]; exact Rat.pow_nonneg d
  apply (qle_div (qnat (Nat.pow_pos (by decide)))).mpr
  rw [Rat.natCast_pow,Rat.natCast_ofNat]; grind only

theorem kernel_area (s n : Nat) (p : 0<n) :
    (0≤area (kernelF s) 2 3 n ∧ area (kernelF s) 2 3 n≤errPad s) ∧
    (-errPad s≤area (kernelF s) 3 4 n ∧ area (kernelF s) 3 4 n≤0) := by
  have v : 0≤errPad s := beta_nn _
  constructor
  · apply area_bound (a:=2) (by decide) p _ (by grind) v
    intro x l r
    have w := kernel_height s x (by grind) (by grind)
    have := Rat.mul_nonneg (show 0≤3-x by grind) w.1
    have := Rat.mul_le_mul_of_nonneg_right (show 3-x≤1 by grind) w.1
    rw [kernel_value]; grind
  apply area_bound (a:=3) (by decide) p _ (by grind) (by grind)
  intro x l r
  have w := kernel_height s x (by grind) (by grind)
  have := Rat.mul_nonneg (show 0≤x-3 by grind) w.1
  have := Rat.mul_le_mul_of_nonneg_right (show x-3≤1 by grind) w.1
  rw [kernel_value]; grind

end Collatz

-- 幂间距/IntegerRemainder.lean
namespace Collatz

theorem rat_limit {x y C : Rat} (h : ∀ n, 0<n → x≤y+C*beta n) : x≤y := by
  by_cases p : x≤y
  · exact p
  let z := C/(x-y)
  let n := (z.floor+1).toNat+1
  have s : 0<n := Nat.succ_pos _
  have r := Rat.lt_floor_add_one z
  have i : z.floor+1≤(n:Int) := by unfold n; omega
  have j := Rat.intCast_le_intCast.mpr i
  rw [Rat.intCast_natCast] at j
  have k := Rat.mul_le_mul_of_nonneg_right (h n s) Rat.natCast_nonneg (c:=(n:Rat))
  rw [show (y+C*beta n)*(n:Rat)=y*n+C*(beta n*n) by grind only,beta_id s] at k
  have l : (n:Rat)*(x-y)≤C := by grind only
  have m : (n:Rat)≤z := (qle_div (show 0<x-y by grind)).mpr l
  grind

def combined (s u v n : Nat) :=
  (v:Rat)*area (kernelF s) 3 4 n-u*area (kernelF s) 2 3 n

theorem combined_bound (s u v n : Nat) (p : 0<n) :
    -(((u:Rat)+v)*errPad s)≤combined s u v n ∧ combined s u v n≤0 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := kernel_area s n p
  have m : (0:Rat)≤u := Rat.natCast_nonneg
  have r : (0:Rat)≤v := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left a m
  have := Rat.mul_le_mul_of_nonneg_left b m
  have := Rat.mul_le_mul_of_nonneg_left c r
  have := Rat.mul_le_mul_of_nonneg_left d r
  unfold combined
  grind only

theorem combined_track {s L : Nat} {A : Rat}
    (i : Tracked (kernelF s) 2 3 L A) (j : Tracked (kernelF s) 3 4 L A) (u v : Nat) :
    ∃ R : Int, ∃ C : Rat, ∀ n, 0<n →
      -(C*beta n)≤(L:Rat)*combined s u v n-L*A*trial u v n-(R:Rat) ∧
      (L:Rat)*combined s u v n-L*A*trial u v n-(R:Rat)≤C*beta n := by
  obtain ⟨S,B,_,i⟩ := i
  obtain ⟨T,D,_,j⟩ := j
  refine ⟨(v:Int)*T-u*S,v*D+u*B,fun n p => ?_⟩
  have m : (0:Rat)≤u := Rat.natCast_nonneg
  have r : (0:Rat)≤v := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left (i n p).1 m
  have := Rat.mul_le_mul_of_nonneg_left (i n p).2 m
  have := Rat.mul_le_mul_of_nonneg_left (j n p).1 r
  have := Rat.mul_le_mul_of_nonneg_left (j n p).2 r
  unfold combined trial
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
  grind only

end Collatz

-- 幂间距/GapWitness.lean
namespace Collatz

theorem beta_pos {n : Nat} (p : 0<n) : 0<beta n := by
  have := beta_nn n
  have := beta_id p
  grind

theorem neg_integer {R : Int} (t : (R:Rat)<0) : (R:Rat)≤ -1 := by
  have h : R<0 := Rat.intCast_lt_intCast.mp (by simpa using t)
  have := Rat.intCast_le_intCast.mpr (show R≤ -1 by omega)
  simpa using this

theorem integer_gap {s L u v X Y : Nat} {A : Rat} (l : Y<X)
    (x : X=4^v*2^u) (y : Y=3^v*3^u) (p : 0<L) (a : 0<A)
    (i : Tracked (kernelF s) 2 3 L A) (j : Tracked (kernelF s) 3 4 L A) :
    1≤(L:Rat)*A*((X-Y:Rat)*beta Y)+L*((u:Rat)+v)*errPad s := by
  obtain ⟨R,C,h⟩ := combined_track i j u v
  have nn : 0≤(L:Rat) := Rat.natCast_nonneg
  have m := Rat.mul_pos (qnat p) a
  have mn : 0≤(L:Rat)*A := by grind
  have left : (L:Rat)*A*((X-Y:Rat)*beta X)+(R:Rat)≤0 := by
    apply rat_limit (C:=C+L*A*v)
    intro n k
    have := Rat.mul_le_mul_of_nonneg_left (trial_sandwich k l x y).1 mn
    have := Rat.mul_le_mul_of_nonneg_left (combined_bound s u v n k).2 nn
    have := (h n k).1
    grind only
  have r : (R:Rat)≤ -1 := by
    have t := Rat.natCast_lt_natCast.mpr l
    have := Rat.mul_pos m (Rat.mul_pos (show 0<(X-Y:Rat) by grind) (beta_pos (show 0<X by omega)))
    exact neg_integer (by grind)
  apply rat_limit (C:=C+L*A*u)
  intro n k
  have := Rat.mul_le_mul_of_nonneg_left (trial_sandwich k l x y).2 mn
  have := Rat.mul_le_mul_of_nonneg_left (combined_bound s u v n k).1 nn
  have := (h n k).2
  grind only

theorem small_pad {s L u v : Nat} (h : 2*L*(u+v)≤300^(2*s)) :
    2*((L:Rat)*((u:Rat)+v)*errPad s)≤1 := by
  have k := Rat.natCast_le_natCast.mpr h
  have := Rat.mul_le_mul_of_nonneg_right k (beta_nn (300^(2*s)))
  have w := beta_id (Nat.pow_pos (by decide : 0<300) (n:=2*s))
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at this
  unfold errPad
  grind only

theorem gap_nat {s L u v X Y : Nat} (l : Y<X)
    (x : X=4^v*2^u) (y : Y=3^v*3^u) (hc : CommonScale (8*s+1) L)
    (h : 2*L*(u+v)≤300^(2*s)) : Y≤2*L*(6*88200^(2*s))*(X-Y) := by
  obtain ⟨A,a,r,i,j⟩ := kernel_bounds hc
  have g := integer_gap l x y hc.pos a i j
  have m := small_pad h
  have t : (1:Rat)≤2*L*A*((X-Y:Rat)*beta Y) := by grind only
  have k := Rat.mul_le_mul_of_nonneg_right t (show 0≤(Y:Rat) from Rat.natCast_nonneg)
  have p : 0<Y := by rw [y]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [show 2*(L:Rat)*A*((X-Y:Rat)*beta Y)*Y=2*L*A*(X-Y:Rat)*(beta Y*Y) by grind only,
    beta_id p] at k
  have d : (X:Rat)-Y=↑(X-Y) := by
    have e := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt l))
    simp only [Rat.natCast_add] at e
    grind
  rw [d] at k
  have b := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r (show (0:Rat)≤L from Rat.natCast_nonneg))
    (show (0:Rat)≤↑(X-Y) from Rat.natCast_nonneg)
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  grind only

end Collatz

-- 幂间距/GapParameters.lean
namespace Collatz

def gapOrder (z : Nat) := (9*(z+4)+3)/4

theorem pad_cost {s L : Nat} (w : CommonScale (8*s+1) L) :
    L≤4*256^(2*s) := by
  apply Nat.le_trans w.bound
  rw [Nat.pow_succ,Nat.mul_comm,show 8*s=4*(2*s) by omega,Nat.pow_mul]
  exact Nat.le_refl _

theorem pad_gain (z : Nat) :
    2^(z+4)*256^(2*gapOrder z)≤300^(2*gapOrder z) := by
  let k := (z+4)/2
  let r := (z+4)%2
  have hr : r≤1 := by unfold r; omega
  have hz : z+4=2*k+r := by unfold k r; omega
  have hd : 9*k+5*r≤2*gapOrder z := by unfold gapOrder; omega
  obtain ⟨e,u⟩ := Nat.exists_eq_add_of_le hd
  have l := Nat.pow_le_pow_left (by decide : 2^2*256^9≤300^9) k
  have m := Nat.pow_le_pow_left (by decide : 2*256^5≤300^5) r
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at m
  rw [hz,u,Nat.pow_add 256 _ e,Nat.pow_add 300 _ e,← Nat.mul_assoc]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by decide) e)
  rw [Nat.pow_add,Nat.pow_add 256,Nat.pow_add 300,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul l m

theorem pad_sufficient {z L g : Nat} (w : CommonScale (8*gapOrder z+1) L)
    (h : g≤2^(z+1)) : 2*L*g≤300^(2*gapOrder z) := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (pad_cost w)) h)
  apply Nat.le_trans _ (pad_gain z)
  rw [show z+4=(z+1)+3 by omega,Nat.pow_add 2 _ 3]
  exact Nat.le_of_eq (by rw [show (2:Nat)^3=2*4 by decide]; ac_rfl)

theorem pad_size {s L : Nat} (w : CommonScale (8*s+1) L) :
    2*L*(6*88200^(2*s))≤2^(6+25*(2*s)) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (pad_cost w)))
  rw [← Nat.mul_assoc 2 4,Nat.mul_mul_mul_comm,← Nat.mul_pow,
    Nat.pow_add,Nat.pow_mul 2 25]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

theorem gap_budget {t L : Nat} (l : 10≤t.log2)
    (w : CommonScale (8*gapOrder t.log2+1) L) :
    2*L*(6*88200^(2*gapOrder t.log2))+1≤t^164 := by
  have p : t≠0 := by intro u; rw [u] at l; exact (by decide : ¬10≤Nat.log2 0) l
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.log2_self_le p) 164)
  rw [← Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (pad_size w)
    (Nat.pow_lt_pow_right (by decide) (by unfold gapOrder; omega))

end Collatz

-- 幂间距/PowerSeparation.lean
namespace Collatz

set_option exponentiation.threshold 1200 in
theorem gap_short {t : Nat} (p : 2≤t) (h : t.log2<10) : 2^t≤t^164 := by
  have u := (Nat.log2_lt (by omega : t≠0)).mp h
  by_cases l : t≤164
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.pow_le_pow_left p _)
  have b : 2^7≤t := by omega
  apply Nat.le_trans _ (Nat.pow_le_pow_left b 164)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem gap_upper_half {t g : Nat} (p : 2≤t) (l : 2*g<t) :
    2^t≤t^164*(2^t-3^g) := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show 2*g+1≤t by omega)
  rw [Nat.pow_succ,Nat.pow_mul] at a
  have b := Nat.pow_le_pow_left (show 3≤2^2 by decide) g
  have w := Nat.le_trans p (Nat.le_self_pow (by decide : 164≠0) t)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ w)
  omega

theorem power_separation {t g : Nat} (p : 2≤t) (l : 3^g<2^t) :
    2^t≤t^164*(2^t-3^g) := by
  by_cases short : t.log2<10
  · exact Nat.le_trans (gap_short p short) (Nat.le_mul_of_pos_right _ (by omega))
  by_cases half : 2*g<t
  · exact gap_upper_half p half
  have top : g≤t := by
    have a := Nat.pow_le_pow_left (by decide : 2≤3) g
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  let u := 2*g-t
  let v := t-g
  have i : u+v=g := by unfold u v; omega
  have j : 2*v+u=t := by unfold u v; omega
  have x : 2^t=4^v*2^u := by rw [← j,Nat.pow_add,Nat.pow_mul]
  have y : 3^g=3^v*3^u := by rw [← i,Nat.add_comm,Nat.pow_add]
  obtain ⟨L,w⟩ := common_scale (8*gapOrder t.log2+1)
  have h := pad_sufficient w (show u+v≤2^(t.log2+1) by
    rw [i]; exact Nat.le_trans top (Nat.le_of_lt Nat.lt_log2_self))
  have b := gap_nat l x y w h
  have c := gap_budget (by omega) w
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ c)
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Collatz

-- 幂间距/BracketProduct.lean
namespace Collatz

structure PowerBox (a b N P Q : Nat) : Prop where
  pos : 0<N
  lo : 2^b*P≤3^a*N
  hi : 3^a*N≤2^b*Q

variable {a b N P Q c d M R S : Nat}

theorem PowerBox.power (h : PowerBox a b N P Q) (k : Nat) :
    PowerBox (a*k) (b*k) (N^k) (P^k) (Q^k) := by
  have l := Nat.pow_le_pow_left h.lo k
  have r := Nat.pow_le_pow_left h.hi k
  simp only [Nat.mul_pow,← Nat.pow_mul] at l r
  exact ⟨Nat.pow_pos h.pos,l,r⟩

theorem PowerBox.product (x : PowerBox a b N P Q) (y : PowerBox c d M R S) :
    PowerBox (a+c) (b+d) (N*M) (P*R) (Q*S) := by
  have l := Nat.mul_le_mul x.lo y.lo
  have r := Nat.mul_le_mul x.hi y.hi
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (3^a),← Nat.pow_add,← Nat.pow_add] at l
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (2^b),← Nat.pow_add,← Nat.pow_add] at r
  exact ⟨Nat.mul_pos x.pos y.pos,l,r⟩

theorem PowerBox.bracket {L U : Nat} (h : PowerBox a b N P Q)
    (p : 0<L) (w : Q≤N) (i : N*L≤P*L+N) (j : Q*U+N≤N*U) :
    PowerBracket a b L U := by
  have u := Nat.le_trans h.hi (Nat.mul_le_mul_left _ w)
  have m := Nat.mul_le_mul_left (2^b) i
  have l := Nat.mul_le_mul_right L h.lo
  have n := Nat.mul_le_mul_left (2^b) j
  have r := Nat.mul_le_mul_right U h.hi
  refine ⟨p,Nat.le_of_mul_le_mul_right u h.pos,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ h.pos
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ N L] at m
    rw [Nat.mul_right_comm (3^a)] at l
    rw [Nat.add_mul,Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ h.pos
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ N U] at n
  rw [Nat.mul_right_comm (3^a)] at r
  rw [Nat.add_mul]
  omega

set_option exponentiation.threshold 310000 in
theorem box_first : PowerBox 190537 301994 (10^18) 999999935492499308 999999935492499309 := by
  constructor <;> decide +kernel

set_option exponentiation.threshold 180000 in
theorem box_second : PowerBox 111202 176251 (10^18) 1000003600219653212 1000003600219653213 := by
  constructor <;> decide +kernel

set_option exponentiation.threshold 2100 in
theorem wide_bracket : PowerBracket 397573379 630138897 9000000000 10000000000 := by
  have h := (box_first.power 2065).product (box_second.power 37)
  exact h.bracket (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Collatz

-- 轨道间距/ReverseKernel.lean
namespace Collatz

def revLead (x y : Rat) := mon 4 0 0 x y + mon 1 0 1 x y

def revPoly (s : Nat) (x y : Rat) := revLead x y * hp x y^(2*s)

def revF (s : Nat) := diagEval (revPoly s)

theorem rev_cone : Cone 1 revLead := by
  unfold revLead
  exact Cone.add (Cone.atom 4 0 0 (by decide) (by decide))
    (Cone.atom 1 0 1 (by decide) (by decide))

theorem reverse_bounds {s L : Nat} (t : CommonScale (8*s+1) L) :
    ∃ A : Rat, 0<A ∧ A≤8*(88200:Rat)^(2*s) ∧
      Tracked (revF s) 2 3 L A ∧ Tracked (revF s) 3 4 L A := by
  have w : Cone (8*s+1) (revPoly s) := by
    rw [show 8*s+1=1+4*(2*s) by omega]
    exact rev_cone.mul (hp_cone.pow _)
  obtain ⟨A,l,r,h⟩ := w.bounds t
  unfold revPoly at l r
  rw [show revLead 0 0=4 by decide +kernel,show hp 0 0=24260 by decide +kernel] at l
  rw [show revLead 3 4=8 by decide +kernel,show hp 3 4=88200 by decide +kernel] at r
  have := Rat.mul_pos (by decide : (0:Rat)<4) (Rat.pow_pos (n:=2*s) (by decide : (0:Rat)<24260))
  exact ⟨A,by grind,r,h _ _ seg23,h _ _ seg34⟩

theorem rev_value (s : Nat) (x : Rat) :
    revF s x=(4-12/x)*hp (-x) (-(12/x))^(2*s) := by
  have e (y : Rat) : revLead (-x) (-y)=4-y := by unfold revLead mon; simp; grind
  unfold revF diagEval revPoly
  rw [e]

theorem reverse_area (s n : Nat) (p : 0<n) :
    (-(2*errPad s)≤area (revF s) 2 3 n ∧ area (revF s) 2 3 n≤0) ∧
    (0≤area (revF s) 3 4 n ∧ area (revF s) 3 4 n≤2*errPad s) := by
  have v : 0≤errPad s := beta_nn _
  constructor
  · apply area_bound (a:=2) (by decide) p _ (by grind) (by grind)
    intro x l r
    have w := kernel_height s x (by grind) (by grind)
    have b : 0<x := by grind
    have a : 4≤12/x := (qle_div b).mpr (by grind)
    have d : 12/x≤6 := (qdiv_le b).mpr (by grind)
    have := Rat.mul_nonneg (show 0≤12/x-4 by grind) w.1
    have := Rat.mul_le_mul_of_nonneg_right (show 12/x-4≤2 by grind) w.1
    rw [rev_value]; grind only
  apply area_bound (a:=3) (by decide) p _ (by grind) (by grind)
  intro x l r
  have w := kernel_height s x (by grind) (by grind)
  have b : 0<x := by grind
  have a : 3≤12/x := (qle_div b).mpr (by grind)
  have d : 12/x≤4 := (qdiv_le b).mpr (by grind)
  have := Rat.mul_nonneg (show 0≤4-12/x by grind) w.1
  have := Rat.mul_le_mul_of_nonneg_right (show 4-12/x≤2 by grind) w.1
  rw [rev_value]; grind only

end Collatz

-- 轨道间距/ReverseSums.lean
namespace Collatz

def revSum (s u v n : Nat) :=
  (u:Rat)*area (revF s) 2 3 n-v*area (revF s) 3 4 n

theorem revSum_bound (s u v n : Nat) (p : 0<n) :
    -(((u:Rat)+v)*2*errPad s)≤revSum s u v n ∧ revSum s u v n≤0 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := reverse_area s n p
  have m : (0:Rat)≤u := Rat.natCast_nonneg
  have r : (0:Rat)≤v := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left a m
  have := Rat.mul_le_mul_of_nonneg_left b m
  have := Rat.mul_le_mul_of_nonneg_left c r
  have := Rat.mul_le_mul_of_nonneg_left d r
  unfold revSum
  grind only

theorem revSum_track {s L : Nat} {A : Rat}
    (i : Tracked (revF s) 2 3 L A) (j : Tracked (revF s) 3 4 L A) (u v : Nat) :
    ∃ R : Int, ∃ C : Rat, ∀ n, 0<n →
      -(C*beta n)≤(L:Rat)*revSum s u v n+L*A*trial u v n-(R:Rat) ∧
      (L:Rat)*revSum s u v n+L*A*trial u v n-(R:Rat)≤C*beta n := by
  obtain ⟨S,B,_,i⟩ := i
  obtain ⟨T,D,_,j⟩ := j
  refine ⟨(u:Int)*S-v*T,v*D+u*B,fun n p => ?_⟩
  have m : (0:Rat)≤u := Rat.natCast_nonneg
  have r : (0:Rat)≤v := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left (i n p).1 m
  have := Rat.mul_le_mul_of_nonneg_left (i n p).2 m
  have := Rat.mul_le_mul_of_nonneg_left (j n p).1 r
  have := Rat.mul_le_mul_of_nonneg_left (j n p).2 r
  unfold revSum trial
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
  grind only

theorem reverse_sandwich {u v n X Y : Nat} (s : 0<n) (l : Y<X)
    (x : X=3^v*3^u) (y : Y=4^v*2^u) :
    ((X:Rat)-Y)*beta X≤ -trial u v n+u*beta n ∧
    -trial u v n≤((X:Rat)-Y)*beta Y+v*beta n := by
  have w := grid_range (show 0<Y by rw [y]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.le_of_lt l) s
  have a := grid_power (by decide : 0<3) (by decide : 3≤4) s v (2^u) (Nat.pow_pos (by decide))
  have b := grid_power (by decide : 0<2) (by decide : 2≤3) s u (3^v) (Nat.pow_pos (by decide))
  have d : logGrid Y X n=logGrid (2^u) (3^u) (3^v*n)-logGrid (3^v) (4^v) (2^u*n) := by
    unfold logGrid
    rw [x,y]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    grind
  rw [d] at w
  unfold trial
  grind

end Collatz

-- 轨道间距/ReverseGap.lean
namespace Collatz

theorem reverse_integer_gap {s L u v X Y : Nat} {A : Rat} (l : Y<X)
    (x : X=3^v*3^u) (y : Y=4^v*2^u) (p : 0<L) (a : 0<A)
    (i : Tracked (revF s) 2 3 L A) (j : Tracked (revF s) 3 4 L A) :
    1≤(L:Rat)*A*((X-Y:Rat)*beta Y)+L*((u:Rat)+v)*2*errPad s := by
  obtain ⟨R,C,h⟩ := revSum_track i j u v
  have nn : 0≤(L:Rat) := Rat.natCast_nonneg
  have m := Rat.mul_pos (qnat p) a
  have mn : 0≤(L:Rat)*A := by grind
  have left : (L:Rat)*A*((X-Y:Rat)*beta X)+(R:Rat)≤0 := by
    apply rat_limit (C:=C+L*A*u)
    intro n k
    have := Rat.mul_le_mul_of_nonneg_left (reverse_sandwich k l x y).1 mn
    have := Rat.mul_le_mul_of_nonneg_left (revSum_bound s u v n k).2 nn
    have := (h n k).1
    grind only
  have r : (R:Rat)≤ -1 := by
    have t := Rat.natCast_lt_natCast.mpr l
    have := Rat.mul_pos m (Rat.mul_pos (show 0<(X-Y:Rat) by grind) (beta_pos (show 0<X by omega)))
    exact neg_integer (by grind)
  apply rat_limit (C:=C+L*A*v)
  intro n k
  have := Rat.mul_le_mul_of_nonneg_left (reverse_sandwich k l x y).2 mn
  have := Rat.mul_le_mul_of_nonneg_left (revSum_bound s u v n k).1 nn
  have := (h n k).2
  grind only

theorem reverse_gap_nat {s L u v X Y : Nat} (l : Y<X)
    (x : X=3^v*3^u) (y : Y=4^v*2^u) (hc : CommonScale (8*s+1) L)
    (h : 2*(2*L)*(u+v)≤300^(2*s)) : Y≤2*L*(8*88200^(2*s))*(X-Y) := by
  obtain ⟨A,a,r,i,j⟩ := reverse_bounds hc
  have g := reverse_integer_gap l x y hc.pos a i j
  have m := small_pad h
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at m
  have t : (1:Rat)≤2*L*A*((X-Y:Rat)*beta Y) := by grind only
  have k := Rat.mul_le_mul_of_nonneg_right t (show 0≤(Y:Rat) from Rat.natCast_nonneg)
  have p : 0<Y := by rw [y]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [show 2*(L:Rat)*A*((X-Y:Rat)*beta Y)*Y=2*L*A*(X-Y:Rat)*(beta Y*Y) by grind only,
    beta_id p] at k
  have d : (X:Rat)-Y=↑(X-Y) := by
    have e := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt l))
    simp only [Rat.natCast_add] at e
    grind
  rw [d] at k
  have b := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r (show (0:Rat)≤L from Rat.natCast_nonneg))
    (show (0:Rat)≤↑(X-Y) from Rat.natCast_nonneg)
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  grind only

end Collatz

-- 轨道间距/BothDirections.lean
namespace Collatz

theorem rev_size {s L : Nat} (w : CommonScale (8*s+1) L) :
    2*L*(8*88200^(2*s))≤2^(6+49*s) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (pad_cost w)))
  rw [← Nat.mul_assoc 2 4,Nat.mul_mul_mul_comm,← Nat.mul_pow,
    Nat.pow_add,Nat.pow_mul 2 49,Nat.pow_mul (256*88200) 2]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

set_option exponentiation.threshold 2000 in
theorem rev_budget {t L : Nat} (l : 1640<t)
    (w : CommonScale (8*gapOrder (t.log2+1)+1) L) :
    2*L*(8*88200^(2*gapOrder (t.log2+1)))+1≤t^164 := by
  apply Nat.lt_of_le_of_lt (rev_size w)
  have p : t≠0 := by omega
  by_cases b : 11≤t.log2
  · apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.log2_self_le p) 164)
    rw [← Nat.pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    by_cases e : t.log2=11
    · rw [e]; decide
    unfold gapOrder; omega
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left (by omega : 1640≤t) 164)
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show
    6+49*gapOrder (t.log2+1)≤1706 by unfold gapOrder; omega))
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem reverse_separation {t g : Nat} (p : 2≤t) (l : 2^t<3^g) :
    2^t≤t^164*(3^g-2^t) := by
  by_cases short : t≤1640
  · apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    by_cases b : t.log2<10
    · exact gap_short p b
    have h := (Nat.le_log2 (by omega : t≠0)).mp (show 10≤t.log2 by omega)
    apply Nat.le_trans _ (Nat.pow_le_pow_left h 164)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) short
  by_cases top : t<g
  · have e := Nat.pow_le_pow_right (by decide : 0<3) (show t+1≤g by omega)
    rw [Nat.pow_succ] at e
    have := Nat.pow_le_pow_left (by decide : 2≤3) t
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    omega
  have half : t≤2*g := by
    have b := Nat.pow_le_pow_left (by decide : 3≤2^2) g
    rw [← Nat.pow_mul] at b
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  let u := 2*g-t
  let v := t-g
  have i : u+v=g := by unfold u v; omega
  have j : 2*v+u=t := by unfold u v; omega
  have y : 2^t=4^v*2^u := by rw [← j,Nat.pow_add,Nat.pow_mul]
  have x : 3^g=3^v*3^u := by rw [← i,Nat.add_comm,Nat.pow_add]
  obtain ⟨L,w⟩ := common_scale (8*gapOrder (t.log2+1)+1)
  have a := pad_sufficient w (show 2*(u+v)≤2^(t.log2+1+1) by
    rw [Nat.pow_succ]; have := Nat.lt_log2_self (n:=t); omega)
  rw [show 2*L*(2*(u+v))=2*(2*L)*(u+v) by ac_rfl] at a
  have b := reverse_gap_nat l x y w a
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_of_succ_le (rev_budget (by omega) w)))

end Collatz

-- 轨道间距/SlopeGap.lean
namespace Collatz

def Spread (D A B : Nat) := (D+1)*A≤D*B

variable {D A B a b i j n k : Nat}

theorem Spread.weaken (s : Spread D A B) (d : D≤k) : Spread k A B := by
  unfold Spread at *
  rw [Nat.succ_mul] at s ⊢
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le d
  have h : A≤B := by
    by_cases e : D=0
    · rw [e] at s; omega
    exact Nat.le_of_mul_le_mul_left (by omega : D*A≤D*B) (by omega)
  have := Nat.mul_le_mul_left z h
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Spread.of_double (d : 1≤D) (h : 2*A≤B) : Spread D A B :=
  Spread.weaken (D:=1) (by unfold Spread; omega) d

theorem Spread.of_delta (h : A≤D*(B-A)) : Spread D A B := by
  unfold Spread
  by_cases e : A=0
  · rw [e,Nat.mul_zero]; exact Nat.zero_le _
  rw [Nat.mul_sub] at h
  rw [Nat.succ_mul]; omega

theorem slope_up (p : 2≤n) (t : i≤n) (l : 2^i<3^a) : Spread (n^164) (2^i) (3^a) := by
  by_cases s : 2≤i
  · exact (Spread.of_delta (reverse_separation s l)).weaken (Nat.pow_le_pow_left t 164)
  have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤1)
  have k := Nat.le_self_pow (by decide : 164≠0) n
  apply Spread.of_delta
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem slope_down (p : 2≤n) (t : i≤n) (l : 3^a<2^i) : Spread (n^164) (3^a) (2^i) := by
  by_cases s : 2≤i
  · have k := power_separation s l
    exact (Spread.of_delta (Nat.le_trans (Nat.le_of_lt l) k)).weaken
      (Nat.pow_le_pow_left t 164)
  have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤1)
  exact Spread.of_double (Nat.pow_pos (by omega)) (by omega)

end Collatz

-- 倍率筛选/RatioFrame.lean
namespace Collatz

variable {p q H a b i j D U V : Nat}

def GradeGap (H D : Nat) : Prop :=
  ∀ a≤H, ∀ i, (3^a<2^i → Spread D (3^a) (2^i)) ∧
              (2^i<3^a → Spread D (2^i) (3^a))

theorem factor_product (h : 3*U≤4*V) {W : Nat} (e : 3*V≤4*W) (p : 0<W) :
    U<2*W := by omega

theorem frame_ratio (l : 4*H*(2^p)≤(4*H+1)*3^q)
    (u : 4*H*(3^q)≤(4*H+1)*2^p) (ph : 0<H) (s : a≤H) :
    3*2^(p*a)≤4*3^(a*q) ∧ 3*3^(a*q)≤4*2^(p*a) := by
  rw [Nat.mul_comm a q,Nat.pow_mul,Nat.pow_mul]
  rw [Nat.succ_mul (4*H)] at l u
  constructor
  · exact near_power_ratio (m:=4*H) (R:=1) (by omega) (by omega) (Or.inr (by
      rw [Nat.mul_comm _ (4*H),Nat.mul_comm _ (4*H),Nat.mul_one]; exact l))
  exact near_power_ratio (m:=4*H) (R:=1) (by omega) (by omega) (Or.inr (by
    rw [Nat.mul_comm _ (4*H),Nat.mul_comm _ (4*H),Nat.mul_one]; exact u))

theorem no_equal_frame (p0 : 0<q) (cop : q.Coprime p) (s : a<q)
    (e : p*a=i*q) : a=0 ∧ i=0 := by
  have k := cop.dvd_of_dvd_mul_left (show q∣p*a by rw [e,Nat.mul_comm]; exact Nat.dvd_mul_right _ _)
  have v : a=0 := by
    by_cases w : a=0
    · exact w
    exact False.elim (Nat.not_le_of_gt s (Nat.le_of_dvd (Nat.pos_of_ne_zero w) k))
  rw [v,Nat.mul_zero] at e
  exact ⟨v,by rcases Nat.mul_eq_zero.mp e.symm with h|h <;> omega⟩

end Collatz

-- 倍率筛选/GapByFrame.lean
namespace Collatz

variable {a i H p q D X Y : Nat}

theorem frame_close (u : D*X<(D+1)*Y) (l : 4*q≤D) (d : 0<D) :
    3*X^q≤4*Y^q := by
  rw [Nat.succ_mul D,Nat.mul_comm D X,Nat.mul_comm D Y] at u
  exact near_power_ratio (m:=D) (R:=1) d (by omega) (Or.inr (by omega))

theorem dyad_close (s : 3*2^i≤4*X) (v : 3*X≤4*2^a) : i≤a := by
  apply Nat.le_of_not_gt
  intro w
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤i by omega)
  rw [Nat.pow_succ] at h
  have := factor_product s v (Nat.two_pow_pos _)
  omega

theorem gap_by_frame (p0 : 0<H) (big : H<q) (cop : q.Coprime p)
    (l : 4*H*2^p≤(4*H+1)*3^q) (u : 4*H*3^q≤(4*H+1)*2^p) :
    GradeGap H (4*q) := by
  intro a h i
  obtain ⟨c,d⟩ := frame_ratio l u p0 h
  have never : p*a=i*q → 3^a=2^i := by
    intro e
    obtain ⟨g,b⟩ := no_equal_frame (by omega) cop (by omega : a<q) e
    simp [g,b]
  constructor
  · intro v
    apply Nat.le_of_not_gt
    intro gap
    have k := frame_close gap (Nat.le_refl (4*q)) (by omega)
    rw [←Nat.pow_mul,←Nat.pow_mul] at k
    have f := dyad_close k d
    have t := Nat.pow_le_pow_left (Nat.le_of_lt v) q
    rw [←Nat.pow_mul,←Nat.pow_mul] at t
    have w := dyad_close c (Nat.le_trans (Nat.mul_le_mul_left 3 t) (by omega : 3*2^(i*q)≤4*2^(i*q)))
    exact Nat.ne_of_lt v (never (by omega))
  intro v
  apply Nat.le_of_not_gt
  intro gap
  have k := frame_close gap (Nat.le_refl (4*q)) (by omega)
  rw [←Nat.pow_mul,←Nat.pow_mul] at k
  have f := dyad_close c k
  have t := Nat.pow_le_pow_left (Nat.le_of_lt v) q
  rw [←Nat.pow_mul,←Nat.pow_mul] at t
  have w := dyad_close (Nat.le_trans (Nat.mul_le_mul_left 3 t) (by omega : 3*3^(a*q)≤4*3^(a*q))) d
  exact Nat.ne_of_lt v (never (by omega)).symm

theorem medium_frame : GradeGap 40 (4*53) :=
  gap_by_frame (p:=84) (q:=53) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 30000 in
theorem large_frame : GradeGap 4096 (4*15601) :=
  gap_by_frame (p:=24727) (q:=15601) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Collatz

-- 倍率筛选/AllGradeGaps.lean
namespace Collatz

variable {H D a i : Nat}

theorem GradeGap.trim {n : Nat} (v : GradeGap n D) (p : H≤n) : GradeGap H D :=
  fun a s => v a (Nat.le_trans s p)

theorem eventual_budget (p : 4096≤H) : (2*H)^165≤2^H := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    let H := 4096+k
    have l : 4096≤H := by unfold H; omega
    change (2*H)^165≤2^H at ih
    change (2*(H+1))^165≤2^(H+1)
    have u := near_power_ratio (m:=H) (R:=1) (t:=165) (A:=2*(H+1)) (B:=2*H)
      (by omega) (by omega) (Or.inr (by rw [Nat.mul_comm _ H,Nat.mul_comm (2*H) H,Nat.mul_one,
        Nat.mul_succ 2 H,Nat.mul_add,Nat.mul_comm H 2]; omega))
    rw [Nat.pow_succ 2 H]
    omega

end Collatz

-- 截段消元/SpinePrecision.lean
namespace Collatz

variable {g s w v M d r : Nat}

set_option exponentiation.threshold 30000 in
theorem extended_frame : GradeGap 8192 (4*15601) :=
  gap_by_frame (p:=24727) (q:=15601) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem large_spine_power (l : 4096≤M) : (4*M)^165≤2^M := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    let n := 4096+k
    have a : 4096≤n := by unfold n; omega
    change (4*n)^165≤2^n at ih
    change (4*(n+1))^165≤2^(n+1)
    have u := near_power_ratio (m:=n) (R:=1) (t:=165) (A:=4*(n+1)) (B:=4*n)
      (by omega) (by omega) (Or.inr (by
        rw [Nat.mul_comm _ n,Nat.mul_comm (4*n) n,Nat.mul_one,
          Nat.mul_succ 4 n,Nat.mul_add,Nat.mul_comm n 4]; omega))
    rw [Nat.pow_succ 2 n]
    omega

end Collatz

-- 素因子筛/SieveMass59.lean
namespace Collatz

variable {x y z i j k t n b s h a u v w H N T B D L M C R d q p m r f g A E K : Nat}

variable {F G Y Z : Nat → Nat}

theorem mass_order59 (h : ∀ i<n, F i≤G i) : mass F n≤mass G n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [mass_succ,mass_succ]
    exact Nat.add_le_add (ih (fun i y => h i (by omega))) (h n (by omega))

end Collatz

-- 替换间距/Transient66.lean
namespace Collatz

variable {x n m k r B D w : Nat} {f g y z : Word66} {a b i j L : Int} {W V : Nat → Nat} {s t u : Nat}

variable {U : List Nat}

def Distinct66 (x w : Nat) (U : List Nat) :=
  U.Nodup ∧ ∀ i∈U, ∀ j∈U, Agree x i j w → i=j

end Collatz

-- 片段失衡/Order68.lean
namespace Collatz

variable {x y i j k n s t w m h r B N M L A D : Nat} {F G : Nat → Nat} {U V : List Nat}

def Within68 (x i j w : Nat) :=
  ∀ t n, t+n≤w → grade (run x (i+t)) n≤grade (run x (j+t)) n+1

def Matches68 (x i j w : Nat) := Within68 x i j w ∧ Within68 x j i w

def Below68 (x i j w : Nat) :=
  ∀ n, n≤w → grade (run x i) n≤grade (run x j) n

def area68 (x i w : Nat) := mass (fun k => grade (run x i) (k+1)) w

theorem Within68.start (p : Within68 x i j w) (l : n≤w) :
    grade (run x i) n≤grade (run x j) n+1 := p 0 n (by omega)

theorem Within68.persist (p : Within68 x i j w) (l : m≤n) (u : n≤w)
    (v : grade (run x i) m<grade (run x j) m) :
    grade (run x i) n≤grade (run x j) n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have t₀ := p m k u
  rw [grade_add,grade_add,←run_add,←run_add]
  omega

theorem Matches68.chain (p : Matches68 x i j w) :
    Below68 x i j w ∨ Below68 x j i w := by
  by_cases q : ∃ m≤w, grade (run x i) m<grade (run x j) m
  · obtain ⟨m,l,u⟩ := q
    left
    intro n v
    by_cases r₀ : m≤n
    · exact p.1.persist r₀ v u
    exact Nat.le_of_not_gt (fun g => Nat.not_le_of_gt u (p.2.persist (by omega) l g))
  exact .inr (fun n v => Nat.le_of_not_gt (fun g => q ⟨n,v,g⟩))

theorem mass68.equal (h₀ : ∀ i<n, F i≤G i) (e : mass F n=mass G n) :
    ∀ i<n, F i=G i := by
  induction n with
  | zero => intro i l; omega
  | succ n ih =>
    have d : ∀ i<n, F i≤G i := fun i l => h₀ i (by omega)
    have u := mass_order59 d
    have t₀ := h₀ n (by omega)
    rw [mass_succ,mass_succ] at e
    intro i l
    by_cases a₀ : i=n
    · subst i; omega
    exact ih d (by omega) i (by omega)

theorem Below68.equal (p : Below68 x i j w) (e : area68 x i w=area68 x j w) :
    Agree x i j w := by
  have g : ∀ k<w, grade (run x i) (k+1)≤grade (run x j) (k+1) :=
    fun k l => p _ l
  have v₀ := grade_agreement (x:=run x i) (y:=run x j) (n:=w)
    (mass68.equal (F:=fun k => grade (run x i) (k+1))
      (G:=fun k => grade (run x j) (k+1)) g e)
  intro k l
  rw [run_add,run_add]
  exact v₀ k l

theorem Matches68.equal (p : Matches68 x i j w) (e : area68 x i w=area68 x j w) :
    Agree x i j w := by
  rcases p.chain with u|u
  · exact u.equal e
  exact fun k l => (u.equal e.symm k l).symm

theorem Within68.bound (p : Within68 x i j w) : area68 x i w≤area68 x j w+w := by
  have t₀ (n : Nat) (l : n≤w) : area68 x i n≤area68 x j n+n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      specialize ih (by omega)
      have v₀ := p.start l
      unfold area68 at *
      rw [mass_succ,mass_succ]
      omega
  exact t₀ w (Nat.le_refl _)

end Collatz

-- 片段失衡/Population68.lean
namespace Collatz

variable {x y i j k n s t w m h r B N M L A D : Nat} {F G : Nat → Nat} {U V : List Nat}

def Compatible68 (x w : Nat) (U : List Nat) :=
  ∀ i∈U, ∀ j∈U, Within68 x i j w

theorem Compatible68.code (c : Compatible68 x w U) :
    ∃ F : Nat → Nat, (∀ i∈U, F i≤w) ∧
      ∀ i∈U, ∀ j∈U, F i=F j → Agree x i j w := by
  by_cases p : ∃ i, i∈U
  · obtain ⟨k,l⟩ := p
    let P := fun a => ∃ i∈U, area68 x i w=a
    obtain ⟨B,_,⟨s,t₀,e⟩,h₀⟩ := first_bounded (P:=P) (N:=area68 x k w) ⟨k,l,rfl⟩
    have g (i : Nat) (u : i∈U) : B≤area68 x i w :=
      Nat.le_of_not_gt (fun d => h₀ _ d ⟨i,u,rfl⟩)
    refine ⟨fun i => area68 x i w-B,?_,?_⟩
    · intro i v
      have := (c i v s t₀).bound
      change area68 x i w-B≤w
      omega
    intro i v j r a
    change area68 x i w-B=area68 x j w-B at a
    have u₀ := g i v
    have u₁ := g j r
    exact Matches68.equal ⟨c i v j r,c j r i v⟩ (by omega)
  exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun i a => (p ⟨i,a⟩).elim⟩

theorem Compatible68.population (c : Compatible68 x w U) (d : Distinct66 x w U) :
    U.length≤w+1 := by
  obtain ⟨f,g,h₀⟩ := c.code
  have p : (U.map f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ d.1
    intro i j l r u e
    exact u (d.2 i l j r (h₀ i l j r e))
  have q : U.map f ⊆ List.range (w+1) := by
    intro y r
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp r
    exact List.mem_range.mpr (Nat.lt_succ_of_le (g i l))
  simpa using p.length_le_of_subset q

end Collatz

-- 回文升降/Heights73.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v L D B : Nat}

theorem slope73 (x i w : Nat) (l : 2^w<3^grade (run x i) w) (q : 0<run x i) :
    run x i<run x (i+w) := by
  have t₀ := slope_lower (run x i) w
  rw [←run_add] at t₀
  have u : 2^w*run x i<2^w*run x (i+w) := Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_lt_mul_of_pos_left l q)) t₀
  exact Nat.lt_of_not_ge (fun r => Nat.not_le_of_gt u (Nat.mul_le_mul_left _ r))

end Collatz

-- 起点门槛/Scale78.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v L D B M A C P Q : Nat}

variable {y : Nat}

def limit78 (x : Nat) := 2*x.log2+6

set_option exponentiation.threshold 8200 in
theorem gradeBound78 (h : 3^a<2^n) (l : n≤8196) : a≤8192 := by
  apply Nat.le_of_not_gt
  intro q
  have z : 2^8196≤3^8192 := by
    rw [show 8196=12+8184 by decide,show 8192=8+8184 by decide,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2≤3) 8184)
  have s := Nat.pow_le_pow_right (by decide : 0<2) l
  have y := Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_of_lt q)
  exact Nat.not_le_of_gt h (Nat.le_trans s (Nat.le_trans z y))

theorem margin78 (e : 2^29≤x) (w : n≤limit78 x) :
    ∃ D, 0<D ∧ D*n<x ∧ ∀ a, 3^a<2^n → Spread D (3^a) (2^n) := by
  unfold limit78 at w
  by_cases r : 4096≤x.log2
  · let m := x.log2
    have b : n<4*m := by unfold m; omega
    have g : 0<(4*m)^164 := Nat.pow_pos (by omega)
    have h := large_spine_power r
    have l := Nat.log2_self_le (n:=x) (by omega)
    change (4*m)^165≤2^m at h
    rw [Nat.pow_succ] at h
    refine ⟨(4*m)^164,g,?_,fun _ => slope_down (by omega) (Nat.le_of_lt b)⟩
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b g) (Nat.le_trans h l)
  have f : n≤8196 := by omega
  exact ⟨4*15601,by decide,by omega,fun a h => (extended_frame a (gradeBound78 h f) n).1 h⟩

end Collatz

-- 越界后缀/Stair79.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v L D B M A C P Q : Nat}

variable {y : Nat}

def stair79 : Nat → Nat
  | 0 => 0
  | n+1 => if 3^stair79 n<2^(n+1) then stair79 n+1 else stair79 n

theorem stair79.band (n : Nat) : 2^n≤3^stair79 n ∧ 3^stair79 n<3*2^n := by
  induction n with
  | zero => simp [stair79]
  | succ n ih =>
    rw [stair79]
    split
    · rw [Nat.pow_succ 3]
      have := Nat.pow_succ 2 n
      omega
    have := Nat.pow_succ 2 n
    omega

theorem stair79.le : stair79 n≤a ↔ 2^n≤3^a := by
  constructor
  · intro h
    exact Nat.le_trans (band n).1 (Nat.pow_le_pow_right (by decide : 0<3) h)
  intro f
  apply Nat.le_of_not_gt
  intro g
  have h := Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_of_lt g)
  rw [Nat.pow_succ] at h
  have := (band n).2
  omega

theorem stair79.lt : a<stair79 n ↔ 3^a<2^n := by
  rw [←Nat.not_le,←Nat.not_le (a:=2^n) (b:=3^a),le]

end Collatz

-- 共用终点/Record82.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def lower82 (n : Nat) := stair79 n-1

theorem lower82.lt (l : 0<n) : 3^lower82 n<2^n := by
  have t : 0<stair79 n := stair79.lt.mpr (by
    rw [Nat.pow_zero]
    exact Nat.one_lt_two_pow (by omega))
  exact stair79.lt.mp (by unfold lower82; omega)

theorem lower82.max (h : 3^k<2^n) : k≤lower82 n := by
  have := stair79.lt.mpr h
  unfold lower82
  omega

end Collatz

-- 三倍回落/Advance83.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Safe83 (x n : Nat) := ∀ i j, i≤j → j≤n → run x i≤3*run x j

theorem Safe83.cut (h : Safe83 x n) (v : i+m≤n) : Safe83 (run x i) m := by
  intro a b g t
  rw [←run_add,←run_add]
  exact h _ _ (by omega) (by omega)

end Collatz

-- 回落门槛/Count84.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem before84 (p : 2<run x n) (l : i≤n) : 2<run x i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [run_add] at p
  apply Nat.lt_of_not_ge
  intro r
  apply Nat.not_le_of_gt p
  clear p
  induction j with
  | zero => exact r
  | succ j ih =>
    rw [run]
    generalize run (run x i) j=y at *
    unfold T
    split <;> omega

end Collatz

-- 单向越界/Lower89.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Inside89 (x n : Nat) := 3^grade x n<2^n ∧ 2^n<3^(grade x n+1)

def Track89 (x t : Nat) := ∀ n, 0<n → n≤t → Inside89 x n

def Fits89 (x n : Nat) :=
  (3^grade x n<2^n → run x n<x) ∧ (3^(grade x n+1)<2^n → 3*run x n<x)

theorem affine89 (p : Track89 x (n-1)) :
    2^n*run x n≤3^grade x n*(x+n) := by
  induction n with
  | zero => simp [run,grade]
  | succ n ih =>
    have a : 2^n≤3^(grade x n+1) := by
      by_cases l : n=0
      · simp [l,grade]
      exact Nat.le_of_lt (p n (by omega) (by omega)).2
    have b := ih (fun j h l => p j h (by omega))
    rw [Nat.pow_succ] at a
    rw [Nat.pow_succ,run,grade,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (run x n) with f|f
    · rw [even_twice f,f,Nat.add_zero]
      exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
    rw [odd_twice f,f,Nat.pow_succ,Nat.mul_add (2^n),Nat.mul_one,
      Nat.mul_left_comm (2^n) 3,Nat.mul_comm (3^grade x n) 3,Nat.mul_assoc,
      ←Nat.add_assoc x n 1,Nat.mul_add (3^grade x n) (x+n),Nat.mul_one,Nat.mul_add 3]
    omega

theorem Track89.strict (p : Track89 x (n-1)) (e : 2^29≤x) (l : n≤limit78 x)
    (v : 3^(grade x n+c)<2^n) : 3^c*run x n<x := by
  obtain ⟨D,_,r,g⟩ := margin78 e l
  have b : D*(x+n)<(D+1)*x := by rw [Nat.mul_add,Nat.succ_mul]; omega
  have q := g _ v
  apply Nat.lt_of_mul_lt_mul_left (a:=D*2^n)
  calc
    _ = (3^c*D)*(2^n*run x n) := by ac_rfl
    _ ≤ (3^c*D)*(3^grade x n*(x+n)) := Nat.mul_le_mul_left _ (affine89 p)
    _ = 3^(grade x n+c)*(D*(x+n)) := by rw [Nat.pow_add]; ac_rfl
    _ < 3^(grade x n+c)*((D+1)*x) := Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide))
    _ = (D+1)*3^(grade x n+c)*x := by ac_rfl
    _ ≤ D*2^n*x := Nat.mul_le_mul_right _ q

theorem Fits89.lift (h : Fits89 b n) (t : Nat) : Fits89 (b+2^n*t) n := by
  have g : grade (b+2^n*t) n=grade b n := by
    simpa using (transport_up b n 0 t).1
  have r : run (b+2^n*t) n=run b n+3^grade b n*t := by
    simpa using (transport_up b n 0 t).2
  unfold Fits89
  rw [g,r]
  constructor
  · intro a
    exact Nat.add_lt_add_of_lt_of_le (h.1 a) (Nat.mul_le_mul_right t (Nat.le_of_lt a))
  intro a
  have u := Nat.mul_le_mul_right t (Nat.le_of_lt a)
  rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc] at u
  rw [Nat.mul_add]
  exact Nat.add_lt_add_of_lt_of_le (h.2 a) u

end Collatz

-- 单向越界/Small89.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def ref89 : Nat := 1564152818

def base89 (k : Nat) := 3+(ref89-3)%2^k

instance fitsDec89 (x n : Nat) : Decidable (Fits89 x n) := by
  unfold Fits89
  infer_instance

def test89 (k : Nat) : Bool :=
  let n := k+1
  let r := base89 k
  decide (3^grade ref89 n<2^n ∧ 2^n<3^(grade ref89 n+1)) &&
    decide (Fits89 r n) && decide (Fits89 (r+2^k) n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem finite89 : (List.range 31).all test89=true := by decide +kernel

theorem row89 (l : k<31) :
    Inside89 ref89 (k+1) ∧ Fits89 (base89 k) (k+1) ∧ Fits89 (base89 k+2^k) (k+1) := by
  have a := List.all_eq_true.mp finite89 k (List.mem_range.mpr l)
  simp only [test89,Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

theorem refTrack89 : Track89 ref89 31 := by
  intro n a b
  cases n with
  | zero => omega
  | succ k => exact (row89 (k:=k) (by omega)).1

theorem Track89.parities (p : Track89 x n) (q : Track89 y n) :
    ∀ k<n, run x k%2=run y k%2 := by
  have g (k : Nat) (r : k≤n) : grade x k=grade y k := by
    by_cases v : k=0
    · simp [v,grade]
    have z (a : Nat) (h : Track89 a n) : grade a k=lower82 k := by
      have b := h k (by omega) r
      apply Nat.le_antisymm (lower82.max b.1)
      apply Nat.le_of_not_gt
      intro f
      exact Nat.lt_asymm b.2 (Nat.lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt f)) (lower82.lt (by omega)))
    exact (z _ p).trans (z _ q).symm
  intro k l
  have a := g k (by omega)
  have b := g (k+1) l
  rw [grade,grade] at b
  omega

theorem Track89.same (p : Track89 x n) (q : Track89 y n) (a : 2<x) (b : 2<y) :
    (x-3)%2^n=(y-3)%2^n := by
  have f {u v : Nat} (l : u≤v) (e : 2<u) (g : ∀ k<n, run u k%2=run v k%2) :
      (u-3)%2^n=(v-3)%2^n := by
    obtain ⟨d,w⟩ := parity_distance l g
    rw [show v-3=u-3+2^n*d by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total x y with h|h
  · exact f h a (p.parities q)
  exact (f h b (q.parities p)).symm

end Collatz

-- 单向越界/Margin89.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem Track89.cut (p : Track89 x t) (l : n≤t) : Track89 x n :=
  fun j a b => p j a (by omega)

theorem Track89.short (p : Track89 x k) (a : 2<x) (l : x<2^29) : k<31 := by
  apply Nat.lt_of_not_ge
  intro h
  have v := (p.cut h).same refTrack89 a (by decide)
  rw [Nat.mod_eq_of_lt (by omega : x-3<2^31),
    Nat.mod_eq_of_lt (by decide : ref89-3<2^31)] at v
  unfold ref89 at v
  omega

theorem Track89.small (p : Track89 x k) (a : 2<x) (l : k<31) : Fits89 x (k+1) := by
  have r := p.same (refTrack89.cut (Nat.le_of_lt l)) a (by decide)
  obtain ⟨_,v,b⟩ := row89 l
  let d := (x-3)/2^k
  have h : x=base89 k+2^k*d := by
    unfold base89 d
    rw [←r,Nat.add_assoc,Nat.mod_add_div]
    omega
  have g : d=d%2+2*(d/2) := (Nat.mod_add_div d _).symm
  rcases Nat.mod_two_eq_zero_or_one d with z|z
  · have f : x=base89 k+2^(k+1)*(d/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(d/2)=d by omega]
      exact h
    rw [f]
    exact v.lift _
  have f : x=base89 k+2^k+2^(k+1)*(d/2) := by
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm (2^k),←Nat.mul_succ,show (2*(d/2)).succ=d by omega]
    exact h
  rw [f]
  exact b.lift _

theorem fits89 (p : Track89 x (n-1)) (a : 2<x) (l : 0<n) (b : n≤limit78 x) :
    Fits89 x n := by
  rcases Nat.lt_or_ge x (2^29) with r|r
  · have f := p.small a (p.short a r)
    rwa [Nat.sub_add_cancel l] at f
  constructor
  · intro z
    simpa only [Nat.pow_zero,Nat.one_mul] using p.strict (c:=0) r b z
  intro z
  simpa only [Nat.pow_one] using p.strict (c:=1) r b z

theorem hit89 (a : 2<x) :
    ∃ n≤limit78 x, 3*run x n<x ∨ x<run x n := by
  by_cases v : x=3
  · subst x
    exact ⟨1,by decide,Or.inr (by decide)⟩
  let m := (x+2)/3
  have b : 1<m := by unfold m; omega
  have h := Nat.lt_log2_self (n:=x)
  have g : 2*m+0<2^(x.log2+2) := by
    rw [Nat.pow_succ]
    unfold m
    omega
  have z : 1024*0^3<m^2 := by
    change 0<m^2
    exact Nat.pow_pos (by omega)
  obtain ⟨i,r,t⟩ := band_escape (L:=0) x b z g (by decide)
  unfold m at t
  exact ⟨i,by unfold limit78; omega,by omega⟩

end Collatz

-- 单向越界/First89.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

structure Boundary89 (x t : Nat) : Prop where
  pos : 0<t
  prior : ∀ n, 0<n → n<t → Inside89 x n
  out : ¬Inside89 x t

theorem Track89.real (p : Track89 x n) (e : 2<x) (l : 0<n) (r : n≤limit78 x) :
    run x n<x ∧ x<3*run x n := by
  have z := p n l (Nat.le_refl _)
  refine ⟨(fits89 (p.cut (by omega)) e l r).1 z.1,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  calc
    _ < 3^(grade x n+1)*x := Nat.mul_lt_mul_of_pos_right z.2 (by omega)
    _ = 3*(x*3^grade x n) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ 3*(2^n*run x n) := Nat.mul_le_mul_left _ (slope_lower x n)
    _ = _ := by ac_rfl

theorem first89 (e : 2<x) : ∃ t≤limit78 x, Boundary89 x t := by
  obtain ⟨n,b,r⟩ := hit89 e
  have f : ∃ j≤n, 0<j ∧ ¬Inside89 x j := by
    apply Classical.byContradiction
    intro h
    have l : 0<n := by
      by_cases a : n=0
      · rw [a,show run x 0=x by rfl] at r
        omega
      omega
    have t : Track89 x n := fun j g a => Classical.byContradiction (fun v => h ⟨j,a,g,v⟩)
    have := t.real e l b
    omega
  obtain ⟨j,g,y⟩ := f
  obtain ⟨w,z,⟨a,d⟩,v⟩ := first_bounded (P:=fun w => 0<w ∧ ¬Inside89 x w) (N:=j) y
  exact ⟨w,by omega,a,fun k l p => Classical.byContradiction (fun h => v k p ⟨l,h⟩),d⟩

theorem Boundary89.unique (p : Boundary89 x t) (q : Boundary89 x n) : t=n := by
  rcases Nat.lt_trichotomy t n with a|a|a
  · exact False.elim (p.out (q.prior t p.pos a))
  · exact a
  exact False.elim (q.out (p.prior n q.pos a))

theorem Boundary89.real (p : Boundary89 x t) (e : 2<x) :
    t≤limit78 x ∧ (∀ n, 0<n → n<t → run x n<x ∧ x<3*run x n) ∧
    ((2^t<3^grade x t ∧ x<run x t) ∨ (3^(grade x t+1)<2^t ∧ 3*run x t<x)) := by
  obtain ⟨j,l,q⟩ := first89 e
  have v : t≤limit78 x := by rwa [p.unique q]
  refine ⟨v,?_,?_⟩
  · intro n g f
    have r : Track89 x n := fun i a d => p.prior i a (by omega)
    exact r.real e g (by omega)
  rcases not_two_three (g:=grade x t) p.pos with h|h
  · have u := (not_two_three (g:=grade x t+1) p.pos).resolve_right (fun b => p.out ⟨h,b⟩)
    have r : Track89 x (t-1) := fun i a d => p.prior i a (by have := p.pos; omega)
    exact Or.inr ⟨u,(fits89 r e p.pos v).2 u⟩
  have b := slope73 x 0 t h (by change 0<x; omega)
  rw [Nat.zero_add] at b
  exact Or.inl ⟨h,b⟩

end Collatz

-- 单向越界/Safe89.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem Safe83.lower89 (p : Safe83 x n) (e : 2<x) : 2^n<3^(grade x n+1) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨t,_,q⟩ := first89 e
    by_cases l : n<t
    · by_cases g : n=0
      · simp [g,grade]
      exact (q.prior n (by omega) l).2
    have y := p 0 t (Nat.zero_le _) (by omega)
    change x≤3*run x t at y
    obtain ⟨f,a⟩ := (q.real e).2.2.resolve_right (fun g => Nat.not_le_of_gt g.2 y)
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show t≤n by omega)
    have r := ih w (by have := q.pos; omega) (p.cut (i:=t) (by omega)) (by omega)
    rw [grade_add,Nat.add_assoc,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt f r

theorem Safe83.prefix89 (p : Safe83 x n) (e : 2<x) (l : w≤n) :
    2^w<3^(grade x w+1) :=
  Safe83.lower89 (fun i j a b => p i j a (by omega)) e

end Collatz

-- 方向判定/Transfer90.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Same90 (x i y j w : Nat) :=
  ∀ k<w, run x (i+k)%2=run y (j+k)%2

theorem same_iff90 :
    Same90 x i y j w ↔ run x i%2^w=run y j%2^w := by
  constructor
  · intro v
    have h : ∀ k<w, run (run x i) k%2=run (run y j) k%2 := by
      intro k l
      rw [←run_add,←run_add]
      exact v k l
    have f {a b : Nat} (r : a≤b) (t : ∀ k<w, run a k%2=run b k%2) : a%2^w=b%2^w := by
      obtain ⟨d,e⟩ := parity_distance r t
      rw [show b=a+2^w*d by omega,Nat.add_mul_mod_self_left]
    rcases Nat.le_total (run x i) (run y j) with g|g
    · exact f g h
    exact (f g (fun k l => (h k l).symm)).symm
  intro z k l
  rw [window_base x i w k l,window_base y j w k l,z]

end Collatz

-- 全间距判序/Short119.lean
namespace Collatz

variable {x y i j w d r a b u v n m k l t s M N P Q : Nat}

variable {o o₀ h h₀ real real₀ : Bool}

variable {F G : Nat → Nat} {bs cs : List Bool}

variable {A B C D E H K L R S U V X Y Z : Nat}

theorem affine119 (h : ∀ k<n, 2^k<3^(grade x k+1)) :
    2^n*run x n≤3^grade x n*(x+n) := by
  induction n with
  | zero => simp [run,grade]
  | succ n ih =>
    have a := Nat.le_of_lt (h n (by omega))
    have b := ih (fun k t => h k (by omega))
    rw [Nat.pow_succ] at a
    rw [Nat.pow_succ,run,grade,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (run x n) with f|f
    · rw [even_twice f,f,Nat.add_zero]
      exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
    rw [odd_twice f,f,Nat.pow_succ,Nat.mul_add (2^n),Nat.mul_one,
      Nat.mul_left_comm (2^n) 3,Nat.mul_comm (3^grade x n) 3,Nat.mul_assoc,
      ←Nat.add_assoc x n 1,Nat.mul_add (3^grade x n) (x+n),Nat.mul_one,Nat.mul_add 3]
    omega

end Collatz

-- 全间距判序/Segment119.lean
namespace Collatz

variable {x y i j w d r a b u v n m k l t s M N P Q : Nat}

variable {o o₀ h h₀ real real₀ : Bool}

variable {F G : Nat → Nat} {bs cs : List Bool}

variable {A B C D E H K L R S U V X Y Z : Nat}

def WordSafe119 (x n : Nat) :=
  ∀ i d, i+d≤n → 2^d<3^(grade (run x i) d+1)

end Collatz

-- 最小代表/Bound120.lean
namespace Collatz

variable {x y i j w d r a b u v n m k l t s M N P Q : Nat}

variable {o o₀ h h₀ real real₀ : Bool}

variable {F G : Nat → Nat} {bs cs : List Bool}

variable {A B C D E H K L R S U V X Y Z : Nat}

theorem safeLoss120 (p : Safe83 x n) (a : 2<x) (h : 3^grade x n<2^n)
    (v : 0<n) (b : 3^grade x n+n≤2^n) (t : 2^n≤x) : run x n<x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  calc
    _ ≤ 3^grade x n*(x+n) := affine119 (fun k r => p.prefix89 a (by omega))
    _ = 3^grade x n*x+3^grade x n*n := Nat.mul_add _ _ _
    _ < 3^grade x n*x+n*x := by
      have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h t) v
      rw [Nat.mul_comm x n] at this
      omega
    _ ≤ _ := by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ b

theorem smallLoss120 (h : 3≤n) (b : n≤11) (g : m≤n) (r : 3^m<2^n) :
    3^m+n≤2^n := by
  have q : ∀ a b : Fin 12, 3≤b.val → 3^a.val<2^b.val → 3^a.val+b.val≤2^b.val :=
    by decide +kernel
  exact q ⟨m,by omega⟩ ⟨n,by omega⟩ h r

theorem budget120 (h : 12≤n) (a : m≤n) (t : 3^m<2^n) :
    ∃ D, Spread D (3^m) (2^n) ∧ D*n<2^n := by
  by_cases b : n≤40
  · refine ⟨4*53,((medium_frame.trim b) m a n).1 t,?_⟩
    rcases Nat.lt_or_ge n 14 with g|g
    · have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) g
    omega
  by_cases b : n≤4096
  · refine ⟨4*15601,((large_frame.trim b) m a n).1 t,?_⟩
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 41≤n by omega)
    omega
  refine ⟨n^164,slope_down (by omega) (Nat.le_refl n) t,?_⟩
  rw [←Nat.pow_succ]
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : n<2*n)
    (by decide)) (eventual_budget (by omega))

end Collatz

-- 最小代表/Small120.lean
namespace Collatz

variable {x y i j w d r a b u v n m k l t s M N P Q : Nat}

variable {o o₀ h h₀ real real₀ : Bool}

variable {F G : Nat → Nat} {bs cs : List Bool}

variable {A B C D E H K L R S U V X Y Z : Nat}

theorem longLoss120 (p : Safe83 x n) (a : 2<x) (h : 3^grade x n<2^n)
    (u : 12≤n) (t : 2^n≤x) : run x n<x := by
  obtain ⟨D,f,l⟩ := budget120 u (grade_le x n) h
  have q : D*(x+n)<(D+1)*x := by rw [Nat.mul_add,Nat.succ_mul]; omega
  apply Nat.lt_of_mul_lt_mul_left (a:=D*2^n)
  calc
    _ = D*(2^n*run x n) := Nat.mul_assoc _ _ _
    _ ≤ D*(3^grade x n*(x+n)) :=
      Nat.mul_le_mul_left _ (affine119 (fun k w => p.prefix89 a (by omega)))
    _ = 3^grade x n*(D*(x+n)) := by ac_rfl
    _ < 3^grade x n*((D+1)*x) := Nat.mul_lt_mul_of_pos_left q (Nat.pow_pos (by decide))
    _ = (D+1)*3^grade x n*x := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ f

theorem twoLoss120 (a : 2<x) (h : 3^grade x 2<2^2) : run x 2<x := by
  have y : grade x 2=x%2+run x 1%2 := by simp [grade,run]
  rw [y] at h
  have b : run x 1=T x := rfl
  change T (run x 1)<x
  rcases Nat.mod_two_eq_zero_or_one x with f|f <;>
    rcases Nat.mod_two_eq_zero_or_one (run x 1) with g|g
  · have := even_twice f
    have := even_twice g
    omega
  · have := even_twice f
    have := odd_twice g
    omega
  · have := odd_twice f
    have := even_twice g
    omega
  rw [f,g] at h
  exact False.elim (by revert h; decide)

theorem Safe83.large120 (p : Safe83 x n) (a : 2<x) (h : 3^grade x n<2^n)
    (t : 2^n≤x) : run x n<x := by
  by_cases u : 12≤n
  · exact longLoss120 p a h u t
  by_cases v : 3≤n
  · exact safeLoss120 p a h (by omega) (smallLoss120 v (by omega) (grade_le x n) h) t
  have c : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases c with rfl|rfl|rfl
  · simp [grade] at h
  · have y : grade x 1=x%2 := by simp [grade,run]
    rw [y] at h
    rcases Nat.mod_two_eq_zero_or_one x with f|f
    · change T x<x
      have := even_twice f
      omega
    rw [f] at h
    exact False.elim (by revert h; decide)
  exact twoLoss120 a h

end Collatz

-- 最小代表/Unique120.lean
namespace Collatz

variable {x y i j w d r a b u v n m k l t s M N P Q : Nat}

variable {o o₀ h h₀ real real₀ : Bool}

variable {F G : Nat → Nat} {bs cs : List Bool}

variable {A B C D E H K L R S U V X Y Z : Nat}

def Miss120 (x n : Nat) :=
  0<x ∧ Safe83 x n ∧ 3^grade x n<2^n ∧ x≤run x n

theorem Miss120.least (h : Miss120 x n) : x<2^n := by
  obtain ⟨q,p,g,r⟩ := h
  apply Nat.lt_of_not_ge
  intro l
  by_cases v : 2<x
  · exact Nat.not_le_of_gt (p.large120 v g l) r
  by_cases b : 2≤n
  · have := Nat.pow_le_pow_right (by decide : 0<2) b
    omega
  by_cases a : n=0
  · simp [a,grade] at g
  rw [show n=1 by omega] at l r
  rw [show x=2 by omega,show run 2 1=1 by decide] at r
  omega

end Collatz

-- 悖论回落/Loss170.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem cancel170 (a : 0<A) (p : x≤y) (g : (B+1)*A≤B*M)
    (b : M*y≤A*(x+D*n)) : y≤D*(B*n) := by
  have s : (B+1)*y ≤ B*(x+D*n) := by
    apply Nat.le_of_mul_le_mul_left _ a
    calc
      _ = (B+1)*A*y := by ac_rfl
      _ ≤ B*M*y := Nat.mul_le_mul_right y g
      _ ≤ A*(B*(x+D*n)) := by rw [Nat.mul_assoc,Nat.mul_left_comm A]; exact Nat.mul_le_mul_left _ b
  rw [Nat.succ_mul,Nat.mul_add B x,Nat.mul_left_comm B D] at s
  have := Nat.mul_le_mul_left B p
  omega

end Collatz

-- 悖论回落/Top170.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Paradox170 (x n : Nat) := 2<x ∧ 3^grade x n<2^n ∧ x≤run x n

theorem Paradox170.high (h : Paradox170 x n) : 2<run x n :=
  Nat.lt_of_lt_of_le h.1 h.2.2

end Collatz

-- 两例筛选/Tree171.lean
namespace Collatz

def certified171 (r y s h : Nat) : Bool :=
  decide (r ≤ 2 ∨ y < r ∨ h ≤ s ∨ ((r = 9 ∨ r = 18) ∧ h = 256))

def test171 (b r h s m : Nat) : Bool :=
  decide (b < r ∨ 3*h ≤ m ∨ 3*s ≤ m)

def step171 (f : Nat → Nat → Nat → Nat → Nat → Bool)
    (r y h s m : Nat) : Bool :=
  if y%2=0 then f r (y/2) (2*h) s (max (2*m) s)
  else f r ((3*y+1)/2) (2*h) (3*s) (max (2*m) (3*s))

def search171 (b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, r, _, h, s, m => test171 b r h s m
  | k+1, r, y, h, s, m =>
    test171 b r h s m || (certified171 r y s h &&
      step171 (search171 b k) r y h s m &&
      step171 (search171 b k) (r+h) (y+s) h s m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem tree171 : search171 41040145504 57 0 0 1 1 1 = true := by decide +kernel

end Collatz

-- 两例筛选/Path171.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Peak171 (x i m : Nat) := ∃ j d, i=j+d ∧ m=3^grade x j*2^d

theorem Peak171.next (q : Peak171 x i m) :
    Peak171 x (i+1) (max (2*m) (3^grade x (i+1))) := by
  rcases Nat.le_total (2*m) (3^grade x (i+1)) with p|p
  · exact ⟨i+1,0,rfl,by rw [Nat.max_eq_right p,Nat.pow_zero,Nat.mul_one]⟩
  obtain ⟨j,d,e,f⟩ := q
  exact ⟨j,d+1,by omega,by rw [Nat.max_eq_left p,f,Nat.pow_succ];ac_rfl⟩

theorem Peak171.inside (q : Peak171 x i m) (w : WordSafe119 x n) (l : i≤n) :
    m<3*3^grade x i := by
  obtain ⟨j,d,rfl,rfl⟩ := q
  have h := w j d l
  rw [Nat.pow_succ] at h
  rw [grade_add,Nat.pow_add]
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))) (by ac_rfl)

theorem Peak171.below (q : Peak171 x i m) (w : WordSafe119 x n) (l : i≤n)
    (a : 3^grade x n<2^n) : m<3*2^i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have r : Peak171 x (i+t) (m*2^t) := by
    obtain ⟨j,d,e,f⟩ := q
    exact ⟨j,d+t,by omega,by rw [f,Nat.pow_add,Nat.mul_assoc]⟩
  have b := Nat.lt_trans (r.inside w (Nat.le_refl _)) (Nat.mul_lt_mul_of_pos_left a (by decide))
  rw [Nat.pow_add,←Nat.mul_assoc] at b
  exact Nat.lt_of_mul_lt_mul_right b

theorem carry171 (y v : Nat) (e : run x i=y+3^grade x i*(2*v)) :
    run x (i+1)=T y+3^grade x (i+1)*v ∧
    3^grade x (i+1)=(if y%2=0 then 3^grade x i else 3*3^grade x i) := by
  have f : run x i=y+2*(3^grade x i*v) := by rw [e];ac_rfl
  rw [grade,run,f]
  rcases Nat.mod_two_eq_zero_or_one y with z|z
  · have h : (y+2*(3^grade x i*v))%2=0 := by omega
    rw [h,Nat.add_zero,ite_eq_left z]
    unfold T
    rw [ite_eq_left z,ite_eq_left h]
    omega
  have h : (y+2*(3^grade x i*v))%2=1 := by omega
  rw [h,Nat.pow_succ',ite_eq_right (by omega : ¬y%2=0),Nat.mul_assoc 3 (3^grade x i)]
  unfold T
  split <;> split <;> omega

end Collatz

-- 两例筛选/Pass171.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem branch171 (e : run x i=y+3^grade x i*(2*v))
    (a : step171 (search171 b k) r y (2^i) (3^grade x i) m=true) :
    run x (i+1)=T y+3^grade x (i+1)*v ∧
    search171 b k r (T y) (2^(i+1)) (3^grade x (i+1))
      (max (2*m) (3^grade x (i+1)))=true := by
  obtain ⟨c,d⟩ := carry171 y v e
  refine ⟨c,?_⟩
  rw [d,Nat.pow_succ']
  unfold T
  unfold step171 at a
  split <;> rename_i p
  · rw [ite_eq_left p] at a
    exact a
  rw [ite_eq_right p] at a
  exact a

theorem take171 (w : WordSafe119 x n) (l : i≤n) (a : 3^grade x n<2^n)
    (z : x≤b) (p : Peak171 x i m) (j : x=r+2^i*d) :
    test171 b r (2^i) (3^grade x i) m=false := by
  have f := p.below w l a
  have g := p.inside w l
  unfold test171
  exact decide_eq_false (by omega)

theorem walk171 (w : WordSafe119 x n) (a : 3^grade x n<2^n) (z : x≤b)
    (u : 2<x) (t : x≤run x n) (c : x<2^n)
    (l : i≤n) (p : Peak171 x i m) (j : x=r+2^i*d) (e : run x i=y+3^grade x i*d)
    (s : search171 b k r y (2^i) (3^grade x i) m=true) :
    (x=9 ∨ x=18) ∧ n=8 := by
  induction k generalizing i m r y d with
  | zero =>
    rw [search171,take171 w l a z p j] at s
    contradiction
  | succ k ih =>
    rw [search171,take171 w l a z p j,Bool.false_or,Bool.and_eq_true,Bool.and_eq_true] at s
    obtain ⟨⟨cert,left⟩,right⟩ := s
    rcases Nat.eq_or_lt_of_le l with last|more
    · subst i
      have dd : d=0 := by
        by_cases h : d=0
        · exact h
        have := Nat.le_mul_of_pos_right (2^n) (by omega : 0<d)
        omega
      rw [dd,Nat.mul_zero,Nat.add_zero] at e j
      rw [←e,←j,certified171] at cert
      obtain ⟨f,g⟩ := ((of_decide_eq_true cert).resolve_left (by omega)).resolve_left
        (by omega) |>.resolve_left (by omega)
      have v : 2^n=2^8 := g
      exact ⟨f,Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq v))
        ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq v.symm))⟩
    let v := d/2
    rcases Nat.mod_two_eq_zero_or_one d with h|h
    · have f : d=2*v := by unfold v;omega
      rw [f] at j e
      obtain ⟨g,q⟩ := branch171 e left
      apply ih more p.next _ g q
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact j
    have f : d=1+2*v := by unfold v;omega
    rw [f,Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at j e
    obtain ⟨g,q⟩ := branch171 e right
    apply ih more p.next _ g q
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact j

end Collatz

-- 两例筛选/Two171.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem Paradox170.word171 (h : Paradox170 x n) (p : Safe83 x n) :
    WordSafe119 x n := by
  intro i d b
  exact (p.cut b).lower89 (before84 h.high (by omega))

theorem Paradox170.two171 (h : Paradox170 x n) (p : Safe83 x n) (z : x≤41040145504) :
    (x=9 ∨ x=18) ∧ n=8 := by
  have m : Miss120 x n := ⟨Nat.zero_lt_of_lt h.1,p,h.2⟩
  exact walk171 (h.word171 p) h.2.1 z h.1 h.2.2 m.least
    (Nat.zero_le _) (m:=1) ⟨0,0,rfl,rfl⟩ (d:=x) (r:=0) (by simp)
    (y:=0) (by simp [grade,run]) tree171

theorem example171 (a : x=9 ∨ x=18) :
    Paradox170 x 8 ∧ Safe83 x 8 := by
  have p : Paradox170 x 8 ∧
      ∀ i j : Fin 9, i.val≤j.val → run x i.val≤3*run x j.val := by
    unfold Paradox170
    rcases a with rfl|rfl <;> decide +kernel
  exact ⟨p.1,fun i j h l => p.2 ⟨i,by omega⟩ ⟨j,by omega⟩ h⟩

end Collatz

-- 跃升计数/Block172.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Separate172 (x n : Nat) :=
  ∀ i j, i<n → j<n → run x i=run x j → i=j

theorem over172 (p : WordSafe119 x n) (s : Separate172 x n)
    (h : ∀ i<n, run x i<2^w) (l : a+(2*w+1)<n) :
    ∃ i d, a≤i ∧ i+d≤a+(2*w+1) ∧ d≤w ∧ 3*2^d<3^grade (run x i) d := by
  apply Classical.byContradiction
  intro e
  let U := List.range' a (w+2)
  have loc : ∀ i∈U, a≤i ∧ i≤a+w+1 := by
    intro i t
    obtain ⟨k,b,f⟩ := List.mem_range'.mp t
    omega
  have z : Distinct66 x w U := by
    refine ⟨List.nodup_range',?_⟩
    intro i v j u f
    have bi := loc i v
    have bj := loc j u
    have b : i<n := by omega
    have c : j<n := by omega
    have g : run x i%2^w=run x j%2^w := same_iff90.mp f
    rw [Nat.mod_eq_of_lt (h _ b),Nat.mod_eq_of_lt (h _ c)] at g
    exact s i j b c g
  have y : Compatible68 x w U := by
    intro i v j u t d b
    have bi := loc i v
    have bj := loc j u
    have f : 3^grade (run x (i+t)) d≤3*2^d :=
      Nat.le_of_not_gt (fun q => e ⟨i+t,d,by omega,by omega,by omega,q⟩)
    have g := Nat.lt_of_le_of_lt f (Nat.mul_lt_mul_of_pos_left
      (p (j+t) d (by omega)) (by decide))
    rw [←Nat.pow_succ'] at g
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp g)
  have f := y.population z
  unfold U at f
  rw [List.length_range'] at f
  omega

end Collatz

-- 跃升计数/Jump172.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Above172 (w D : Nat) := ∀ a d, a≤d → d≤w → 2^d<3^a → Spread D (2^d) (3^a)

theorem triple172 (b : Above172 w D) (t : d≤w)
    (u : 3*2^d<3^grade x d) :
    (D+1)*2^d*3≤D*3^grade x d := by
  have a := grade_le x d
  cases g : grade x d with
  | zero =>
    rw [g,Nat.pow_zero] at u
    have := Nat.two_pow_pos d
    omega
  | succ j =>
    rw [g,Nat.pow_succ'] at u
    rw [Nat.pow_succ,←Nat.mul_assoc D]
    exact Nat.mul_le_mul_right _ (b j d (by omega) t (Nat.lt_of_mul_lt_mul_left u))

theorem rise172 (b : Above172 w D) (p : WordSafe119 x n)
    (l : j≤i) (v : i+d≤n) (t : d≤w) (u : 3*2^d<3^grade (run x i) d) :
    (D+1)*3^grade x j*2^(i+d)≤D*3^grade x (i+d)*2^j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  have z := Nat.le_of_lt (p j s (by omega))
  rw [Nat.pow_succ] at z
  have f := Nat.mul_le_mul (triple172 b t u) z
  have g : (D+1)*2^d*2^s≤D*3^grade (run x (j+s)) d*3^grade (run x j) s := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0<3)
    rw [Nat.mul_assoc ((D+1)*2^d),Nat.mul_comm (2^s) 3,←Nat.mul_assoc,
      Nat.mul_assoc (D*3^grade (run x (j+s)) d)]
    exact f
  rw [grade_add x (j+s),grade_add x j,Nat.pow_add 2 (j+s),Nat.pow_add 2 j,
    Nat.pow_add 3, Nat.pow_add 3]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ =
    (D+1)*2^d*2^s*(3^grade x j*2^j))) (Nat.le_trans (Nat.mul_le_mul_right _ g)
      (Nat.le_of_eq (by ac_rfl)))

theorem boost172 {q : Nat} (g : (D+q)*2^j≤D*3^grade x j)
    (a : (D+1)*3^grade x j*2^i≤D*3^grade x i*2^j) (h : 0<D) :
    (D+(q+1))*2^i≤D*3^grade x i := by
  have b : (D+(q+1))*D≤(D+q)*(D+1) := by
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.succ_mul];omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h (Nat.two_pow_pos j))
  calc
    _ = (D+(q+1))*D*2^j*2^i := by ac_rfl
    _ ≤ (D+q)*(D+1)*2^j*2^i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
    _ = (D+q)*2^j*((D+1)*2^i) := by ac_rfl
    _ ≤ D*3^grade x j*((D+1)*2^i) := Nat.mul_le_mul_right _ g
    _ = D*((D+1)*3^grade x j*2^i) := by ac_rfl
    _ ≤ D*(D*3^grade x i*2^j) := Nat.mul_le_mul_left D a
    _ = _ := by ac_rfl

variable {q : Nat}

theorem repeat172 (b : Above172 w D) (p : WordSafe119 x n)
    (s : Separate172 x n) (h : ∀ i<n, run x i<2^w) (a : 0<D)
    (v : q*(2*w+1)<n) :
    ∃ j≤q*(2*w+1), (D+q)*2^j≤D*3^grade x j := by
  induction q with
  | zero => exact ⟨0,Nat.zero_le _,by simp [grade]⟩
  | succ q ih =>
    rw [Nat.succ_mul] at v ⊢
    obtain ⟨j,l,g⟩ := ih (by omega)
    obtain ⟨i,d,f,u,t,r⟩ := over172 p s h v
    exact ⟨i+d,u,boost172 g (rise172 b p (by omega) (by omega) t r) a⟩

theorem count172 (b : Above172 w D) (p : WordSafe119 x n)
    (s : Separate172 x n) (h : ∀ i<n, run x i<2^w)
    (a : 0<D) (l : 3^grade x n<2^n) : n≤2*D*(2*w+1) := by
  apply Nat.le_of_not_gt
  intro f
  obtain ⟨j,r,g⟩ := repeat172 b p s h a f
  have u : 3^grade x j<3*2^j :=
    Peak171.below (m:=3^grade x j) ⟨j,0,rfl,by simp⟩ p (by omega) l
  have c := Nat.lt_of_le_of_lt g (Nat.mul_lt_mul_of_pos_left u a)
  rw [show D+2*D=D*3 by omega,Nat.mul_assoc] at c
  exact Nat.lt_irrefl _ c

end Collatz

-- 跃升计数/Trap172.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

def Other172 (x n : Nat) := Paradox170 x n ∧ Safe83 x n ∧ ¬((x=9 ∨ x=18) ∧ n=8)

structure Trap172 (x n : Nat) : Prop where
  h : Paradox170 x n
  p : Safe83 x n
  s : Separate172 x n

theorem unique172 (h : Paradox170 x n) (p : Safe83 x n)
    (a : ∀ d<n, ¬∃ y, Other172 y d) (i j : Nat) (l : i<j) (v : j<n) :
    run x i≠run x j := by
  intro e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have b := before84 h.high (show i≤n by omega)
  rcases not_two_three (g:=grade (run x i) d) (by omega : 0<d) with u|u
  · have q : 2<run x i := b
    rw [run_add] at e
    refine a d (by omega) ⟨run x i,⟨q,u,Nat.le_of_eq e⟩,p.cut (by omega),?_⟩
    rintro ⟨c,rfl⟩
    generalize run x i=y at e c
    rcases c with rfl|rfl
    · exact (by decide : 9≠run 9 8) e
    exact (by decide : 18≠run 18 8) e
  exact Nat.ne_of_lt (slope73 x i d u (by omega)) e

theorem restrict172 (a : Other172 x n) :
    ∃ y d, Trap172 y d ∧ 41040145504<y := by
  obtain ⟨d,_,⟨y,h,p,e⟩,f⟩ := first_bounded (P:=fun d => ∃ y, Other172 y d) (N:=n) ⟨x,a⟩
  have z : 41040145504<y := Nat.lt_of_not_ge (fun b => e (h.two171 p b))
  refine ⟨y,d,⟨h,p,?s⟩,z⟩
  intro i j l r g
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun w => unique172 h p f _ _ w l g.symm))
    (Nat.le_of_not_gt (fun w => unique172 h p f _ _ w r g))

theorem Trap172.long (r : Trap172 x n) : 2≤n := by
  have a := r.h.1
  have b := r.h.2.1
  have z := r.h.2.2
  by_cases m : n=0
  · simp [m,grade] at b
  by_cases m' : n=1
  · rw [m',grade,grade,run,Nat.zero_add] at b
    rw [m',run,run] at z
    rcases Nat.mod_two_eq_zero_or_one x with f|f
    · have := even_twice f
      omega
    rw [f] at b
    exact False.elim ((by decide : ¬(3^1<2^1)) b)
  omega

theorem Trap172.affine (r : Trap172 x n) :
    2^n*run x n≤3^grade x n*(x+n) :=
  affine119 (fun _ l => r.p.prefix89 r.h.1 (Nat.le_of_lt l))

theorem Trap172.height (r : Trap172 x n) (g : Spread D (3^grade x n) (2^n)) :
    x≤D*n := by
  have f := cancel170 (A:=3^grade x n) (M:=2^n) (D:=1) (B:=D) (n:=n)
    (Nat.pow_pos (by decide)) r.h.2.2 g (by simpa only [Nat.one_mul] using r.affine)
  rw [Nat.one_mul] at f
  exact Nat.le_trans r.h.2.2 f

theorem Trap172.error (r : Trap172 x n) :
    x*(2^n-3^grade x n)≤n*2^n := by
  have q := Nat.le_trans (Nat.mul_le_mul_left (2^n) r.h.2.2) r.affine
  have t := Nat.mul_le_mul_right n (Nat.le_of_lt r.h.2.1)
  rw [Nat.mul_add] at q
  rw [Nat.mul_sub,Nat.mul_comm x,Nat.mul_comm x,Nat.mul_comm n]
  omega

theorem Trap172.count (r : Trap172 x n) (b : Above172 w D)
    (u : 0<D) (v : 3*(x+n)≤2^w) : n≤2*D*(2*w+1) := by
  have q : run x n<x+n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
    exact Nat.lt_of_le_of_lt r.affine (Nat.mul_lt_mul_of_pos_right r.h.2.1
      (by have := r.h.1;omega))
  apply count172 b (r.h.word171 r.p) r.s _ u r.h.2.1
  intro i t
  have := r.p i n (by omega) (Nat.le_refl n)
  omega

end Collatz

-- 跃升计数/Big172.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

theorem width172 (p : 0<n) (q : n<2^b) (u : x≤n^165) :
    3*(x+n)≤2^(165*b+3) := by
  have t : n^165≤2^(165*b) := by
    rw [Nat.mul_comm 165,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt q) _
  have l : n≤n^165 := by
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
      (Nat.pow_le_pow_right p (by decide))
  rw [Nat.pow_add]
  omega

theorem log172 (a : 16≤t) : 256*(t+1)≤2^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  induction k with
  | zero => decide
  | succ k ih =>
    rw [←Nat.add_assoc 16 k 1,Nat.pow_succ]
    omega

theorem power172 (w : Nat) (l : 0<w) : 2*w^164*(2*w+1)≤6*w^165 := by
  rw [show w^165=w^164*w from Nat.pow_succ _ _]
  calc
    _ ≤ 2*w^164*(3*w) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [show 6=2*3 by decide]; ac_rfl

theorem contradiction172 (h : 4096≤b) (z : 2^(b-1)≤n)
    (v : n≤2*(165*b+3)^164*(2*(165*b+3)+1)) : False := by
  let t := b/256
  have u := log172 (show 16≤t by unfold t;omega)
  have f : 165*b+3≤2^(8+t) := by
    rw [Nat.pow_add]
    unfold t at *
    omega
  have a := Nat.le_trans v (power172 _ (by omega))
  have c : n<2^(3+(8+t)*165) := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_lt_of_le (by decide)
      (Nat.pow_le_pow_left f _) (Nat.pow_pos (Nat.two_pow_pos _)))
  have e : 3+(8+t)*165≤b-1 := by unfold t;omega
  exact Nat.not_le_of_gt c (Nat.le_trans (Nat.pow_le_pow_right (by decide) e) z)

theorem Trap172.start (r : Trap172 x n) : x≤n^165 := by
  rw [show n^165=n^164*n from Nat.pow_succ _ _]
  exact r.height (slope_down r.long (Nat.le_refl n) r.h.2.1)

theorem Trap172.small (r : Trap172 x n) : n<2^4096 := by
  apply Nat.lt_of_not_ge
  intro f
  let b := n.log2+1
  have e : 4096<b :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt f Nat.lt_log2_self)
  clear f
  have a := r.long
  have z : 2^(b-1)≤n := by
    unfold b
    rw [Nat.add_sub_cancel]
    exact Nat.log2_self_le (by omega)
  apply contradiction172 (Nat.le_of_lt e) z
  have v : Above172 (165*b+3) ((165*b+3)^164) :=
    fun _ _ _ l p => slope_up (by omega) l p
  exact r.count v (Nat.pow_pos (by omega)) (width172 (by omega) Nat.lt_log2_self r.start)

end Collatz

-- 跃升计数/Classify172.lean
namespace Collatz

variable {x i j n w m k s t a b c d u v r H L D B M A C P Q : Nat}

variable {y : Nat}

variable {p q U : Nat}

theorem upper172 (l : 4*H+1≤L) (f : y≤x) (s : x*L≤y*L+x*1) :
    4*H*x≤(4*H+1)*y := by
  have a := Nat.mul_le_mul_right (x-y) l
  rw [Nat.mul_sub,Nat.mul_sub,Nat.succ_mul (4*H) x] at a
  have b := Nat.mul_le_mul_left (4*H+1) f
  rw [Nat.succ_mul (4*H) x] at b
  rw [Nat.mul_comm x,Nat.mul_comm y,Nat.mul_one] at s
  omega

theorem PowerBracket.frame172 (f : PowerBracket q p L U)
    (a : 0<H) (b : H<q) (c : q.Coprime p) (d : 4*H+1≤L) : GradeGap H (4*q) := by
  apply gap_by_frame a b c (upper172 d f.order f.upper)
  exact Nat.le_trans (Nat.mul_le_mul_left _ f.order) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem GradeGap.above172 (h : GradeGap w D) : Above172 w D :=
  fun _ _ b l u => (h _ (Nat.le_trans b l) _).2 u

theorem first172 : Above172 675843 (4*397573379) :=
  (wide_bracket.frame172 (H:=675843) (by decide) (by decide) (by decide +kernel) (by decide)).above172

set_option exponentiation.threshold 30000 in
theorem second172 : Above172 8583 (4*15601) :=
  (gap_by_frame (H:=8583) (p:=24727) (q:=15601) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).above172

set_option exponentiation.threshold 500 in
theorem third172 : Above172 96 (4*306) :=
  (gap_by_frame (H:=96) (p:=485) (q:=306) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).above172

theorem fourth172 : Above172 63 (4*53) := by
  intro a d _ l u
  by_cases h : a≤40
  · exact (medium_frame _ h _).2 u
  apply Nat.le_trans (Nat.mul_le_mul_left (4*53+1) (Nat.pow_le_pow_right (by decide) l))
  exact Nat.le_trans (by decide +kernel : (4*53+1)*2^63≤4*53*3^41)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem finalGap172 : GradeGap 53848 (4*190537) :=
  long_bracket.frame172 (by decide) (by decide) (by decide +kernel) (by decide)

theorem Trap172.first (r : Trap172 x n) : n<2^52 := by
  have b := width172 (by have := r.long; omega : 0<n) r.small r.start
  rw [show 165*4096+3=675843 by decide] at b
  have c := r.count first172 (by decide) b
  exact Nat.lt_of_le_of_lt c (by decide +kernel)

theorem Trap172.second (r : Trap172 x n) : n≤2142578936 := by
  have b := width172 (by have := r.long; omega : 0<n) r.first r.start
  rw [show 165*52+3=8583 by decide] at b
  exact r.count second172 (by decide) b

theorem Trap172.third (r : Trap172 x n) : n≤472464 := by
  have h := r.second
  have a := r.long
  have q := wide_bracket.limit (by omega : 0<n) (by omega) r.h.2.1 r.error
  have t : 3*(x+n)≤2^96 := by omega
  exact r.count third172 (by decide) t

theorem Trap172.fourth (r : Trap172 x n) : n≤53848 := by
  have h := r.third
  have a := r.long
  have q := long_bracket.limit (by omega : 0<n) (by omega) r.h.2.1 r.error
  have t : 3*(x+n)≤2^63 := by omega
  exact r.count fourth172 (by decide) t

theorem Trap172.seed (r : Trap172 x n) : x≤41040145504 := by
  have h := r.fourth
  have q := finalGap172 _ (Nat.le_trans (grade_le x n) h) n
  exact Nat.le_trans (r.height (q.1 r.h.2.1)) (Nat.mul_le_mul_left _ h)

theorem complete172 (x n : Nat) :
    (Paradox170 x n ∧ Safe83 x n) ↔ ((x=9 ∨ x=18) ∧ n=8) := by
  constructor
  · rintro ⟨h,p⟩
    apply Classical.byContradiction
    intro e
    obtain ⟨y,d,r,f⟩ := restrict172 (x:=x) (n:=n) ⟨h,p,e⟩
    exact Nat.not_le_of_gt f r.seed
  rintro ⟨a,rfl⟩
  exact example171 a

theorem drops172 (h : Paradox170 x n) (p : ¬((x=9 ∨ x=18) ∧ n=8)) :
    ∃ i j, i<j ∧ j≤n ∧ 3*run x j<run x i := by
  apply Classical.byContradiction
  intro f
  apply p
  refine (complete172 x n).mp ⟨h,?_⟩
  intro i j b a
  rcases Nat.eq_or_lt_of_le b with rfl|d
  · omega
  exact Nat.le_of_not_gt (fun e => f ⟨i,j,d,a,e⟩)

end Collatz

namespace Collatz

variable {x n a b : Nat}

/-- A strict drop contains a first lower exit, possibly after restarting. -/
theorem lowerExitV2 (a : 2<x) (h : 3*run x n<x) :
    ∃ i t, i+t≤n ∧ 2<run x i ∧ Boundary89 (run x i) t ∧
      t≤limit78 (run x i) ∧ 3^(grade (run x i) t+1)<2^t ∧
      3*run x (i+t)<run x i := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨t,r,q⟩ := first89 a
    obtain ⟨_,inside,out⟩ := q.real a
    have hn : 0<n := by
      by_cases e : n=0
      · rw [e,run] at h
        omega
      omega
    have le : t≤n := Nat.le_of_not_gt (fun g => Nat.not_le_of_gt (inside n hn g).2 (by omega))
    rcases out with up|down
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [run_add] at h
      have v := up.2
      obtain ⟨i,d,u,w,c,l,f,g⟩ := ih m (by have := q.pos; omega) (x:=run x t)
        (by omega) (by omega)
      refine ⟨t+i,d,by omega,?_,?_,?_,?_,?_⟩
      · rwa [run_add]
      · rwa [run_add]
      · rwa [run_add]
      · rwa [run_add]
      · rwa [Nat.add_assoc,run_add x t (i+d),run_add x t i]
    · exact ⟨0,t,by omega,a,q,r,down.1,by rw [Nat.zero_add]; exact down.2⟩

theorem Paradox170.localDropV2 (h : Paradox170 x n)
    (e : ¬((x=9 ∨ x=18) ∧ n=8)) :
    ∃ i t, i+t≤n ∧ 0<t ∧ t≤2*(run x i).log2+6 ∧
      (∀ j, 0<j → j<t → Inside89 (run x i) j) ∧
      3^(grade (run x i) t+1)<2^t ∧ 3*run x (i+t)<run x i := by
  obtain ⟨k,j,w,r,g⟩ := drops172 h e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt w)
  rw [run_add] at g
  obtain ⟨i,t,s,_,q,l,f,v⟩ := lowerExitV2 (before84 h.high (i:=k) (by omega)) g
  refine ⟨k+i,t,by omega,q.pos,?_,?_,?_,?_⟩
  · rwa [run_add]
  · rw [run_add]; exact q.prior
  · rwa [run_add]
  · rwa [Nat.add_assoc,run_add x k (i+t),run_add x k i]

def SafeRatioV2 (x n a b : Nat) :=
  ∀ i j, i≤j → j≤n → b*run x i≤a*run x j

theorem SafeRatioV2.weaken {c d : Nat} (h : SafeRatioV2 x n c d)
    (z : 0<d) (l : b*c≤a*d) : SafeRatioV2 x n a b := by
  intro i j u v
  apply Nat.le_of_mul_le_mul_left _ z
  calc
    _ = b*(d*run x i) := by ac_rfl
    _ ≤ b*(c*run x j) := Nat.mul_le_mul_left _ (h i j u v)
    _ = (b*c)*run x j := by ac_rfl
    _ ≤ (a*d)*run x j := Nat.mul_le_mul_right _ l
    _ = _ := by ac_rfl

theorem thresholdsV2 (pos : 0<b) (cap : a≤3*b) :
    (Paradox170 x n ∧ SafeRatioV2 x n a b) ↔
      n=8 ∧ ((x=9 ∧ 13*b≤5*a) ∨ (x=18 ∧ 18*b≤7*a)) := by
  constructor
  · rintro ⟨h,s⟩
    have v := s.weaken (a:=3) (b:=1) pos (by omega)
    have p : Safe83 x n := by
      intro i j u t
      simpa using v i j u t
    obtain ⟨e,rfl⟩ := (complete172 x n).mp ⟨h,p⟩
    refine ⟨rfl,?_⟩
    rcases e with rfl|rfl
    · have m := s 5 8 (by decide) (by decide)
      change b*26≤a*10 at m
      exact Or.inl ⟨rfl,by omega⟩
    · have m := s 0 3 (by decide) (by decide)
      change b*18≤a*7 at m
      exact Or.inr ⟨rfl,by omega⟩
  · rintro ⟨rfl,⟨rfl,l⟩|⟨rfl,l⟩⟩
    · have q : ∀ i j : Fin 9, i.val≤j.val → 5*run 9 i.val≤13*run 9 j.val := by decide +kernel
      have p : SafeRatioV2 9 8 13 5 := fun i j u v => q ⟨i,by omega⟩ ⟨j,by omega⟩ u
      exact ⟨(example171 (Or.inl rfl)).1,p.weaken (by decide) (by omega)⟩
    · have q : ∀ i j : Fin 9, i.val≤j.val → 7*run 18 i.val≤18*run 18 j.val := by decide +kernel
      have p : SafeRatioV2 18 8 18 7 := fun i j u v => q ⟨i,by omega⟩ ⟨j,by omega⟩ u
      exact ⟨(example171 (Or.inr rfl)).1,p.weaken (by decide) (by omega)⟩

end Collatz

end TwoCases
