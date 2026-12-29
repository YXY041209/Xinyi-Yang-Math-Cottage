module

@[expose] public section
namespace OrbitRank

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

-- 有限子式验证/FiniteMinor.lean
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

namespace Collatz

theorem grade_add (w i j : Nat) :
    grade w (i+j) = grade w i + grade (run w i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,grade,ih,run_add,grade,Nat.add_assoc]

end Collatz

namespace Collatz

theorem grade_le (x k : Nat) : grade x k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => rw [grade]; omega

end Collatz

namespace Collatz

theorem growth (x k : Nat) : run x k ≤ 2^(grade x k)*x := by
  induction k with
  | zero => simp [grade,run]
  | succ k ih =>
    rw [run,grade]
    rcases Nat.mod_two_eq_zero_or_one (run x k) with e|e
    · rw [T,ite_eq_left e,e,Nat.add_zero]; omega
    · rw [T,ite_eq_right (by omega : run x k % 2 ≠ 0),e,Nat.pow_succ,
        Nat.mul_comm (2^(grade x k)),Nat.mul_assoc]
      omega

end Collatz

namespace Collatz

theorem repeated_cycle {r p : Nat} (e : run r p = r) (n : Nat) :
    run r (p*n) = r ∧ grade r (p*n) = grade r p*n := by
  induction n with
  | zero => simp [run,grade]
  | succ n ih =>
    rw [Nat.mul_succ,grade_add,run_add,ih.1,ih.2,Nat.mul_succ]
    exact ⟨e,rfl⟩

end Collatz

namespace Collatz

def sites (x : Nat) : Nat → List Nat
  | 0 => []
  | i+1 => run x i :: sites x i

theorem sites_mem {x k u : Nat} (h : u ∈ sites x k) :
    ∃ i < k, u = run x i := by
  induction k with
  | zero => simp [sites] at h
  | succ k ih =>
    rw [sites,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨k,by omega,h⟩
    obtain ⟨i,hi,e⟩ := ih h
    exact ⟨i,by omega,e⟩

end Collatz

namespace Collatz

theorem escape_distinct {x : Nat} (escape : ∀ C, ∃ k, C < run x k) (n : Nat) :
    (sites x n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [sites,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro mem
    obtain ⟨i,hi,back⟩ := sites_mem mem
    obtain ⟨p,cut⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
    have period : run (run x i) p = run x i := by rw [←run_add,←cut,back]
    obtain ⟨k,high⟩ := escape (2^n*x)
    have low : ∀ j ≤ n, run x j ≤ 2^n*x := by
      intro j hj
      exact Nat.le_trans (growth x j) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans (grade_le x j) hj)))
    by_cases hk : k ≤ n
    · exact Nat.not_le_of_gt high (low k hk)
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ k)
    have eq : run x k = run x (i+a%p) := by
      have mul := (repeated_cycle period (a/p)).1
      have comp : a = p*(a/p)+a%p := by have := Nat.mod_add_div a p; omega
      rw [ea,run_add,run_add]
      exact (congrArg (run (run x i)) comp).trans (by rw [run_add,mul])
    rw [eq] at high
    have small := Nat.mod_lt a (by omega : 0 < p)
    exact Nat.not_le_of_gt high (low _ (by omega))

end Collatz

namespace Collatz

def SimplePrefix (x U : Nat) := ∀ i j, i<j → j≤U → run x i≠run x j

end Collatz

namespace Collatz

theorem escape_simple {x : Nat} (esc : ∀ C, ∃ k, C < run x k) (U : Nat) : SimplePrefix x U := by
  intro i j lt _ same
  have sub : ∀ a b, a<b → run x a ∈ sites x b := by
    intro a b
    induction b with
    | zero => intro h; omega
    | succ b ih =>
      intro h
      rw [sites,List.mem_cons]
      rcases Nat.eq_or_lt_of_le (by omega : a≤b) with eq|less
      · exact Or.inl (by rw [eq])
      exact Or.inr (ih less)
  have nd := escape_distinct esc (j+1)
  rw [sites,List.nodup_cons] at nd
  exact nd.1 (same ▸ sub i j lt)

end Collatz

namespace Collatz

def Escapes (x : Nat) := ∀ C, ∃ k, C<run x k

theorem Escapes.inj {x i j : Nat} (esc : Escapes x) (eq : run x i=run x j) : i=j := by
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · exact False.elim (escape_simple esc j i j lt (Nat.le_refl _) eq)
  · exact e
  exact False.elim (escape_simple esc i j i gt (Nat.le_refl _) eq.symm)

end Collatz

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

theorem Agree.equal {x i j L : Nat} (a : Agree x i j L)
    (small : run x i < 2^L) (low : run x j < 2^L) : run x i=run x j := by
  have eq : ∀ k<L, run (run x i) k%2=run (run x j) k%2 :=
    fun k hk => by rw [←run_add,←run_add]; exact a k hk
  rcases Nat.lt_trichotomy (run x i) (run x j) with h|h|h
  · have := Nat.le_of_dvd (by omega : 0<run x j-run x i) (parity_distance (Nat.le_of_lt h) eq)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0<run x i-run x j)
    (parity_distance (Nat.le_of_lt h) (fun k hk => (eq k hk).symm))
  omega

end Collatz

namespace Collatz

theorem pigeon138 (m : Nat) (F : Nat → Nat) (w : ∀ i≤m, F i<m)
    (v : ∀ i≤m, ∀ j≤m, F i=F j → i=j) : False := by
  induction m generalizing F with
  | zero => exact Nat.not_lt_zero _ (w 0 (Nat.le_refl _))
  | succ m ih =>
    let G := fun i => if F i=m then F (m+1) else F i
    have y (j : Nat) (u : j≤m) : F j≠F (m+1) := by
      intro s₁
      have := v j (by omega) (m+1) (by omega) s₁
      omega
    apply ih G
    · intro i l
      have := w i (by omega)
      have := w (m+1) (by omega)
      have := y i l
      unfold G
      split <;> omega
    intro i a₁ j b₁ s₁
    apply v i (by omega) j (by omega)
    have := y i a₁
    have := y j b₁
    unfold G at s₁
    split at s₁ <;> split at s₁ <;> omega

end Collatz

namespace Collatz

theorem mask_decode {a b u v M : Nat} (ha : a < M) (hb : b < M)
    (eq : M*u+a=M*v+b) : a=b ∧ u=v := by
  have rem := congrArg (fun j => j%M) eq
  change (M*u+a)%M=(M*v+b)%M at rem
  rw [Nat.add_comm,Nat.add_comm (M*v),Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at rem
  exact ⟨rem,Nat.eq_of_mul_eq_mul_left (by omega : 0<M) (by omega : M*u=M*v)⟩

end Collatz

namespace Collatz

def form242 (c : Nat → Int) (a b : Int) (f : Nat → Int) (n : Nat) : Nat → Int
  | 0 => c 0*f n
  | p+1 => c (p+1)*a^(p+1)*f (n+(p+1))+b*form242 c a b f n p

def act242 (c : Nat → Int) (p : Nat) (a b : Int) (f : Nat → Int) (n : Nat) :=
  form242 c a b f n p

variable {A B : Int} {p L R : Nat} {c f g y : Nat → Int}

theorem act242.linear (c : Nat → Int) (p : Nat) (a b r s : Int) (f g : Nat → Int) (t n : Nat) :
    act242 c p a b (fun i => r*f (i+t)+s*g i) n =
      r*act242 c p a b f (n+t)+s*act242 c p a b g n := by
  unfold act242
  induction p with
  | zero => simp only [form242];grind
  | succ p ih =>
    rw [form242,form242,form242,ih]
    rw [Nat.add_right_comm n (p+1) t]
    grind

theorem act242.swap (c d : Nat → Int) (p q : Nat) (a b r s : Int) (f : Nat → Int) :
    act242 c p a b (act242 d q r s f)=act242 d q r s (act242 c p a b f) := by
  induction q with
  | zero =>
    funext n
    have u := act242.linear c p a b (d 0) 0 f f 0 n
    simp only [Int.zero_mul,Int.add_zero,Nat.add_zero] at u
    exact u
  | succ q ih =>
    funext n
    have u := act242.linear c p a b (d (q+1)*r^(q+1)) s f (act242 d q r s f) (q+1) n
    rw [ih] at u
    exact u

end Collatz

namespace Collatz

def join245 (c : Nat → Int) (r : Int) : Nat → Int
  | 0 => -r*c 0
  | j+1 => c j-r*c (j+1)

def next245 (c : Nat → Int) (p : Nat) (r : Int) (j : Nat) :=
  if j≤p then join245 c r j else c p

theorem form242.agree {c d : Nat → Int} {p : Nat} (f : Nat → Int) (n : Nat)
    (h : ∀ j≤p, c j=d j) :
    form242 c 1 1 f n p=form242 d 1 1 f n p := by
  induction p with
  | zero => rw [form242,form242,h 0 (Nat.le_refl _)]
  | succ p ih =>
    rw [form242,form242,h _ (Nat.le_refl _),ih (fun j a => h j (by omega))]

theorem join245.eval (c : Nat → Int) (f : Nat → Int) (n p : Nat) (r : Int) :
    form242 (join245 c r) 1 1 f n p + c p*f (n+(p+1)) =
    form242 c 1 1 (fun i => f (i+1)-r*f i) n p := by
  induction p with
  | zero => simp only [form242,join245,Nat.zero_add];grind
  | succ p ih =>
    rw [form242,form242,join245,Int.one_pow,Int.one_mul,Int.one_mul,Nat.add_assoc n (p+1) 1]
    grind

theorem next245.eval (c : Nat → Int) (f : Nat → Int) (n p : Nat) (r : Int) :
    act242 (next245 c p r) (p+1) 1 1 f n =
    act242 c p 1 1 (fun i => f (i+1)-r*f i) n := by
  unfold act242
  have a : next245 c p r (p+1)=c p := ite_eq_right (by omega)
  have b : ∀ j≤p, next245 c p r j=join245 c r j := fun j h => ite_eq_left h
  rw [form242,a,Int.one_pow,Int.mul_one,Int.one_mul,form242.agree f n b,Int.add_comm,
    join245.eval]

end Collatz

namespace Collatz

theorem act242.shift (c f : Nat → Int) (p : Nat) (a b : Int) (n t : Nat) :
    act242 c p a b (fun i => f (i+t)) n=act242 c p a b f (n+t) := by
  have u := act242.linear c p a b 1 0 f f t n
  simpa only [Int.one_mul,Int.zero_mul,Int.add_zero] using u

end Collatz

namespace Collatz

def norm246 (c : Nat → Int) : Nat → Nat
  | 0 => (c 0).natAbs
  | i+1 => (c (i+1)).natAbs+norm246 c i

theorem norm246.entry (z : Nat → Int) {i n : Nat} (h : i≤n) :
    (z i).natAbs≤norm246 z n := by
  induction n with
  | zero => rw [show i=0 by omega,norm246];exact Nat.le_refl _
  | succ n ih =>
    rw [norm246]
    by_cases e : i=n+1
    · rw [e];exact Nat.le_add_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_left _ _)

end Collatz

namespace Collatz

def digits249 (M k : Nat) : Nat → Nat
  | 0 => k%M
  | i+1 => digits249 M (k/M) i

def pack249 (M : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => M*pack249 M f i+f i

variable {M k j p : Nat} {f g : Nat → Nat}

theorem digits249.lt (w : 0<M) (k i : Nat) : digits249 M k i<M := by
  induction i generalizing k with
  | zero => exact Nat.mod_lt _ w
  | succ i ih => rw [digits249];exact ih _

theorem digits249.inj (w : 0<M) (a : k<M^p) (b : j<M^p)
    (h : ∀ i<p, digits249 M k i=digits249 M j i) : k=j := by
  induction p generalizing k j with
  | zero => rw [Nat.pow_zero] at a b;omega
  | succ p ih =>
    rw [Nat.pow_succ] at a b
    have e := ih ((Nat.div_lt_iff_lt_mul w).mpr a) ((Nat.div_lt_iff_lt_mul w).mpr b)
      (fun i q => h (i+1) (by omega))
    have z : k%M=j%M := h 0 (by omega)
    have u := Nat.mod_add_div k M
    rw [z,e,Nat.mod_add_div] at u
    exact u.symm

theorem pack249.lt (h : ∀ i<p, f i<M) : pack249 M f p<M^p := by
  induction p with
  | zero => simp [pack249]
  | succ p ih =>
    have t := Nat.mul_le_mul_left M (ih (fun i q => h i (by omega)))
    rw [Nat.mul_succ] at t
    rw [pack249,Nat.pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h p (by omega)) _) t

theorem pack249.eq (a : ∀ i<p, f i<M) (b : ∀ i<p, g i<M)
    (h : pack249 M f p=pack249 M g p) : ∀ i<p, f i=g i := by
  induction p with
  | zero => intro i t;omega
  | succ p ih =>
    rw [pack249,pack249] at h
    obtain ⟨k,l⟩ := mask_decode (a p (by omega)) (b p (by omega)) h
    intro i t
    by_cases e : i=p
    · rw [e,k]
    exact ih (fun j v => a j (by omega)) (fun j v => b j (by omega)) l i (by omega)

end Collatz

namespace Collatz

def dot249 (f z : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => f 0*z n
  | p+1 => f (p+1)*z (n+(p+1))+dot249 f z n p

variable {n p M U S L : Nat} {f z : Nat → Nat}

theorem dot249.le (a : ∀ i≤p, f i≤M) (b : ∀ i≤p, z (n+i)≤U) :
    dot249 f z n p≤(p+1)*U*M := by
  induction p with
  | zero =>
    rw [dot249,Nat.one_mul,Nat.mul_comm U]
    exact Nat.mul_le_mul (a _ (Nat.le_refl _)) (b _ (Nat.le_refl _))
  | succ p ih =>
    have e := ih (fun i t => a i (by omega)) (fun i t => b i (by omega))
    rw [dot249,Nat.succ_mul (p+1),Nat.add_mul,Nat.add_comm (_*U*M),Nat.mul_comm U M]
    exact Nat.add_le_add (Nat.mul_le_mul (a _ (Nat.le_refl _)) (b _ (Nat.le_refl _))) e

theorem dot249.sub (f g z : Nat → Nat) (p n : Nat) :
    act242 (fun i => ↑(f i)-↑(g i)) p 1 1 (fun i => ↑(z i)) n=
      ↑(dot249 f z n p)-↑(dot249 g z n p) := by
  unfold act242
  induction p with
  | zero =>
    rw [form242,dot249,dot249,Int.natCast_mul,Int.natCast_mul,Int.sub_mul]
  | succ p ih =>
    rw [form242,Int.one_pow,Int.mul_one,Int.one_mul,ih,dot249,dot249]
    simp only [Int.natCast_add,Int.natCast_mul]
    grind

theorem box249 (p S : Nat) (F : (Nat → Nat) → Nat → Nat)
    (h : ∀ f, (∀ i, f i<(S+1)^p+1) → ∀ j<p, F f j≤S*((S+1)^p+1)) :
    ∃ f g : Nat → Nat, (∀ i, f i<(S+1)^p+1) ∧ (∀ i, g i<(S+1)^p+1) ∧
    (∃ i≤p, f i≠g i) ∧ ∀ j<p, F f j=F g j := by
  let M := (S+1)^p+1
  let H := (S+1)*M
  have m : 0<M := Nat.succ_pos _
  have u : H^p<M^(p+1) := by
    unfold H
    rw [Nat.mul_pow,Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos m)
  have a : ∀ i, ∀ j<p, F (digits249 M i) j<H := by
    intro i j t
    have v := h _ (digits249.lt m i) j t
    change F (digits249 M i) j≤S*M at v
    rw [show H=S*M+M by unfold H;rw [Nat.succ_mul]]
    omega
  apply Classical.byContradiction
  intro fail
  apply pigeon138 (H^p) (fun i => pack249 H (F (digits249 M i)) p)
    (fun i _ => pack249.lt (a i))
  intro i b j c e
  apply digits249.inj m (Nat.lt_of_le_of_lt b u) (Nat.lt_of_le_of_lt c u)
  intro k t
  apply Classical.byContradiction
  intro l
  exact fail ⟨_,_,digits249.lt m i,digits249.lt m j,⟨k,by omega,l⟩,pack249.eq (a i) (a j) e⟩

end Collatz

namespace Collatz

variable {p L R n : Nat} {c d z : Nat → Int}

theorem act242.zero249 (c : Nat → Int) (h : ∀ i≤p, z (n+i)=0) :
    act242 c p 1 1 z n=0 := by
  unfold act242
  induction p with
  | zero => rw [form242,show z n=0 from h 0 (by omega),Int.mul_zero]
  | succ p ih =>
    rw [form242,h _ (Nat.le_refl _),ih (fun _ t => h _ (by omega)),Int.mul_zero,
      Int.mul_zero,Int.add_zero]

theorem act242.last249 (e : c p≠0) (h : act242 c p 1 1 z n=0)
    (k : ∀ i<p, z (n+i)=0) : z (n+p)=0 := by
  cases p with
  | zero => exact (Int.mul_eq_zero.mp h).resolve_left e
  | succ p =>
    have y := act242.zero249 c (z:=z) (n:=n) (p:=p) (fun i t => k i (by omega))
    unfold act242 at h y
    rw [form242,Int.one_pow,Int.mul_one,y,Int.mul_zero,Int.add_zero] at h
    exact (Int.mul_eq_zero.mp h).resolve_left e

theorem act242.fill249 (e : c p≠0) (h : ∀ n≥L, n+p<R → act242 c p 1 1 z n=0)
    (f : ∀ j<p, z (L+j)=0) : ∀ n≥L, n<R → z n=0 := by
  intro n t u
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n<L+p
    · simpa only [Nat.add_sub_of_le t] using f (n-L) (by omega)
    have w := act242.last249 e (h (n-p) (by omega) (by omega))
      (fun i b => ih (n-p+i) (by omega) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at w
    exact w

theorem act242.trim249 (h : ∃ i≤p, c i≠0) :
    ∃ q≤p, c q≠0 ∧ ∀ (z : Nat → Int) n, act242 c p 1 1 z n=act242 c q 1 1 z n := by
  induction p with
  | zero =>
    obtain ⟨i,t,v⟩ := h
    exact ⟨0,by omega,by rwa [show i=0 by omega] at v,fun _ _ => rfl⟩
  | succ p ih =>
    by_cases e : c (p+1)=0
    · obtain ⟨i,t,v⟩ := h
      have a : i≠p+1 := by intro k;rw [k,e] at v;exact v rfl
      obtain ⟨q,b,d,k⟩ := ih ⟨i,by omega,v⟩
      refine ⟨q,by omega,d,?_⟩
      intro z n
      rw [←k z n]
      unfold act242
      rw [form242,e,Int.zero_mul,Int.zero_mul,Int.zero_add,Int.one_mul]
    exact ⟨p+1,by omega,e,fun _ _ => rfl⟩

end Collatz

namespace Collatz

variable {L R p U : Nat} {z : Nat → Nat} {c : Nat → Int}

theorem act242.pad249 (c : Nat → Int) (q k : Nat) :
    ∃ d : Nat → Int, d (q+k)=c q ∧ ∀ (y : Nat → Int) n,
      act242 d (q+k) 1 1 y n=act242 c q 1 1 y (n+k) := by
  induction k with
  | zero => exact ⟨c,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨d,f,h⟩ := ih
    refine ⟨next245 d (q+k) 0,?_,?_⟩
    · rw [←Nat.add_assoc,next245,ite_eq_right (by omega),f]
    intro y n
    rw [←Nat.add_assoc,next245.eval]
    simp only [Int.zero_mul,Int.sub_zero]
    rw [act242.shift,h,show n+1+k=n+(k+1) by omega]

theorem act242.lead249 {y : Nat → Int} (v : ∃ i≤p, c i≠0)
    (h : ∀ n≥L, n+p<R → act242 c p 1 1 y n=0) :
    ∃ d : Nat → Int, (∃ q≤p, d p=c q) ∧ d p≠0 ∧
      ∀ n≥L, n+p<R-p → act242 d p 1 1 y n=0 := by
  obtain ⟨q,t,e,f⟩ := act242.trim249 v
  obtain ⟨d,b,a⟩ := act242.pad249 c q (p-q)
  rw [Nat.add_sub_of_le t] at b a
  refine ⟨d,⟨q,t,b⟩,by rwa [b],?_⟩
  intro n l r
  rw [a,←f,h _ (by omega) (by omega)]

end Collatz

namespace Collatz

variable {L p : Nat}

theorem act242.same250 {f g c : Nat → Int} {n R : Nat}
    (h : ∀ i≥L, i<R → f i=g i) (u : L≤n) (v : n+p<R) :
    act242 c p 1 1 f n=act242 c p 1 1 g n := by
  unfold act242
  induction p with
  | zero => rw [form242,form242,h _ u (by omega)]
  | succ p ih => rw [form242,form242,h _ (by omega) (by omega),ih (by omega)]

end Collatz

namespace Collatz

def indep250 (z : Nat → Nat) (p L R : Nat) :=
  ∀ c : Nat → Int, (∀ n≥L, n+p<R → act242 c p 1 1 (fun i => ↑(z i)) n=0) →
    ∀ i≤p, c i=0

end Collatz

namespace Collatz

variable {D W : Int} {p n : Nat} {y : Nat → Int}

theorem act242.div251 (c : Nat → Int) (h : ∀ i≤p, D∣W*y (n+i)) :
    D∣W*act242 c p 1 1 y n := by
  unfold act242
  induction p with
  | zero =>
    rw [form242,Int.mul_left_comm]
    exact Int.dvd_mul_of_dvd_right (h 0 (by omega))
  | succ p ih =>
    rw [form242,Int.one_pow,Int.mul_one,Int.one_mul,Int.mul_add,Int.mul_left_comm W]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (h _ (Nat.le_refl _)))
      (ih (fun i u => h _ (by omega)))

end Collatz

namespace Collatz

theorem run256 (x n : Nat) : run x n≤2^n*x := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,Nat.pow_succ',Nat.mul_assoc]
    have f : T (run x n)≤2*run x n := by unfold T;split <;> omega
    exact Nat.le_trans f (Nat.mul_le_mul_left _ ih)

end Collatz

namespace Collatz

variable {p t : Nat}

theorem sparse257 (F : Nat → Nat → Nat) (q : Nat) :
    ∃ d : Nat → Int, (∃ i≤q, d i≠0) ∧
      ∀ j<q, act242 d q 1 1 (fun i => ↑(F j i)) 0=0 := by
  let h := fun j => norm246 (fun i => ↑(F j i)) q
  let H := norm246 (fun j => ↑(h j)) q
  have w : ∀ j<q, ∀ i≤q, F j i≤H := by
    intro j t i v
    have a := norm246.entry (fun i => ↑(F j i)) v
    have b := norm246.entry (fun j => ↑(h j)) (Nat.le_of_lt t)
    rw [Int.natAbs_natCast] at a b
    exact Nat.le_trans a b
  obtain ⟨f,g,_,_,⟨i,l,e⟩,s⟩ := box249 q ((q+1)*H)
    (fun z j => dot249 z (F j) 0 q)
    (fun _ r j u => dot249.le (fun i _ => Nat.le_of_lt (r i))
      (fun i b => by rw [Nat.zero_add];exact w j u i b))
  refine ⟨fun i => ↑(f i)-↑(g i),⟨i,l,by dsimp;omega⟩,?_⟩
  intro j v
  rw [dot249.sub,s j v,Int.sub_self]

end Collatz

namespace Collatz

variable {p q L R : Nat} {c d : Nat → Int} {x y : Nat → Nat}

theorem act242.carry257 {z : Nat → Int} (e : c p≠0)
    (h : ∀ n≥L, n+p<R → act242 c p 1 1 z n=0)
    (f : ∀ i<p, act242 d q 1 1 z (L+i)=0) :
    ∀ n≥L, n+q<R → act242 d q 1 1 z n=0 := by
  have k : ∀ n≥L, n+p<R-q → act242 c p 1 1 (act242 d q 1 1 z) n=0 := by
    intro n t v
    rw [act242.swap]
    exact act242.zero249 d (fun i b => h (n+i) (by omega) (by omega))
  intro n t u
  exact act242.fill249 e k f n t (by omega)

end Collatz

namespace Collatz

def sq259 (z : Nat → Nat) (p n : Nat) :=
  ∀ c : Nat → Int, (∀ m≥n, m≤n+p → act242 c p 1 1 (fun i => ↑(z i)) m=0) →
    ∀ i≤p, c i=0

variable {z : Nat → Nat} {p n m L R : Nat} {c d f : Nat → Int}

theorem act242.front259 (c f : Nat → Int) (n p : Nat) :
    act242 c (p+1) 1 1 f n=act242 (fun i => c (i+1)) p 1 1 f (n+1)+c 0*f n := by
  unfold act242
  induction p with
  | zero => simp [form242,Int.one_pow]
  | succ p ih =>
    rw [form242,ih,form242,show n+(p+1+1)=n+1+(p+1) by omega,
      Int.one_pow,Int.one_pow,Int.one_mul,Int.one_mul,Int.add_assoc]

theorem act242.end259 (c f : Nat → Int) (n p : Nat) :
    act242 c (p+1) 1 1 f n=c (p+1)*f (n+(p+1))+act242 c p 1 1 f n := by
  rw [act242,form242,Int.one_pow,Int.mul_one,Int.one_mul,act242]

theorem act242.first259 (e : c 0≠0) (h : act242 c (p+1) 1 1 f n=0)
    (g : ∀ i≤p, f (n+1+i)=0) : f n=0 := by
  rw [act242.front259,act242.zero249 _ g,Int.zero_add] at h
  exact (Int.mul_eq_zero.mp h).resolve_left e

theorem sq259.head (a : sq259 z p (n+1)) (e : ∃ i≤p+1, c i≠0)
    (h : ∀ m≥n, m≤n+p → act242 c (p+1) 1 1 (fun i => ↑(z i)) m=0) :
    c 0≠0 := by
  intro b
  have g := a (fun i => c (i+1)) (by
    intro m u v
    have k := h (m-1) (by omega) (by omega)
    rw [act242.front259,b,Int.zero_mul,Int.add_zero,show m-1+1=m by omega] at k
    exact k)
  obtain ⟨i,t,l⟩ := e
  cases i with
  | zero => exact l b
  | succ i => exact l (g i (by omega))

theorem sq259.last (a : sq259 z p n) (e : ∃ i≤p+1, c i≠0)
    (h : ∀ m≥n, m≤n+p → act242 c (p+1) 1 1 (fun i => ↑(z i)) m=0) :
    c (p+1)≠0 := by
  intro b
  obtain ⟨i,t,l⟩ := e
  by_cases w : i=p+1
  · exact l (w.symm ▸ b)
  apply l
  apply a c _ i (by omega)
  intro m u v
  have g := h m u v
  rw [act242.end259,b,Int.zero_mul,Int.zero_add] at g
  exact g

end Collatz

namespace Collatz

def rows259 (z : Nat → Nat) (p n : Nat) (c : Nat → Int) :=
  ∀ m≥n, m≤n+p → act242 c (p+1) 1 1 (fun i => ↑(z i)) m=0

variable {z : Nat → Nat} {p n : Nat} {c d : Nat → Int}

theorem sq259.fail (a : ¬sq259 z p n) :
    ∃ d : Nat → Int, (∃ i≤p, d i≠0) ∧
      ∀ m≥n, m≤n+p → act242 d p 1 1 (fun i => ↑(z i)) m=0 := by
  apply Classical.byContradiction
  intro f
  apply a
  intro c h i v
  exact Classical.byContradiction (fun g => f ⟨c,⟨i,v,g⟩,h⟩)

theorem sq259.right (a : sq259 z p n) (e : c 0≠0) (h : rows259 z p n c) :
    sq259 z p (n+1) := by
  intro d f
  apply a
  intro m u v
  by_cases b : n<m
  · exact f m b (by omega)
  rw [show m=n by omega]
  apply act242.first259 (p:=p) e
  · rw [act242.swap]
    exact act242.zero249 _ (fun i s => h _ (by omega) (by omega))
  exact fun i s => f _ (by omega) (by omega)

theorem sq259.left (a : sq259 z p (n+1)) (e : c (p+1)≠0) (h : rows259 z p n c) :
    sq259 z p n := by
  intro d f
  apply a
  intro m u v
  by_cases b : m≤n+p
  · exact f m (by omega) b
  rw [show m=n+(p+1) by omega]
  apply act242.last249 e
  · rw [act242.swap]
    exact act242.zero249 _ (fun i s => h _ (by omega) (by omega))
  exact fun i s => f _ (by omega) (by omega)

theorem rows259.right (a : sq259 z p n) (h : rows259 z p n c)
    (b : ¬sq259 z (p+1) n) : rows259 z p (n+1) c := by
  obtain ⟨d,g,f⟩ := sq259.fail b
  have e := a.last g (fun m u v => f m u (by omega))
  intro m u v
  by_cases w : m≤n+p
  · exact h m (by omega) w
  rw [show m=n+(p+1) by omega]
  apply act242.last249 e
  · rw [act242.swap]
    exact act242.zero249 _ (fun i s => f _ (by omega) (by omega))
  exact fun i s => h _ (by omega) (by omega)

theorem rows259.left (a : sq259 z p (n+1)) (h : rows259 z p (n+1) c)
    (b : ¬sq259 z (p+1) n) : rows259 z p n c := by
  obtain ⟨d,g,f⟩ := sq259.fail b
  have e := a.head g (fun m u v => f m u (by omega))
  intro m u v
  by_cases w : n<m
  · exact h m w (by omega)
  rw [show m=n by omega]
  apply act242.first259 (p:=p) e
  · rw [act242.swap]
    exact act242.zero249 _ (fun i s => f _ (by omega) (by omega))
  exact fun i s => h _ (by omega) (by omega)

end Collatz

namespace Collatz

variable {z : Nat → Nat} {p n L R : Nat} {c : Nat → Int}

theorem rows259.band (a : sq259 z p n) (h : rows259 z p n c)
    (u : c 0≠0) (v : c (p+1)≠0) (l : L≤n) (r : n≤R)
    (bad : ∀ j≥L, j<R → ¬sq259 z (p+1) j) :
    ∀ m≥L, m≤R → rows259 z p m c := by
  have up : ∀ d, n+d≤R → sq259 z p (n+d) ∧ rows259 z p (n+d) c := by
    intro d w
    induction d with
    | zero => exact ⟨a,h⟩
    | succ d ih =>
      obtain ⟨s,f⟩ := ih (by omega)
      rw [Nat.add_succ]
      exact ⟨s.right u f,rows259.right s f (bad _ (by omega) (by omega))⟩
  have down : ∀ d, L+d≤n → sq259 z p (n-d) ∧ rows259 z p (n-d) c := by
    intro d w
    induction d with
    | zero => exact ⟨a,h⟩
    | succ d ih =>
      obtain ⟨s,f⟩ := ih (by omega)
      rw [show n-d=n-(d+1)+1 by omega] at s f
      have g := rows259.left s f (bad _ (by omega) (by omega))
      exact ⟨s.left v g,g⟩
  intro m j k
  by_cases t : n≤m
  · have b := (up (m-n) (by omega)).2
    rwa [show n+(m-n)=m by omega] at b
  have b := (down (n-m) (by omega)).2
  rwa [show n-(n-m)=m by omega] at b

theorem sq259.extend (a : sq259 z p (n+1)) (l : L≤n) (r : n+1≤R)
    (bad : ∀ j≥L, j<R → ¬sq259 z (p+1) j) :
    ∃ c : Nat → Int, c 0≠0 ∧ ∀ m≥L, m≤R → rows259 z p m c := by
  obtain ⟨c,g,f⟩ := sq259.fail (bad n l r)
  have d : rows259 z p n c := fun i u v => f i u (by omega)
  have h : rows259 z p (n+1) c := fun i u v => f i (by omega) (by omega)
  have u := a.head g d
  exact ⟨c,u,rows259.band a h u (a.last g h) (by omega) r bad⟩

end Collatz

namespace Collatz

variable {z : Nat → Nat} {p L R : Nat}

theorem indep250.lower259 (h : indep250 z (p+1) L R) : indep250 z p L R := by
  intro c g i v
  let d := fun j => if j≤p then c j else 0
  have f : ∀ j≤p, d j=c j := fun j k => ite_eq_left k
  rw [←f i v]
  apply h d _ i (by omega)
  intro n t b
  have e : d (p+1)=0 := ite_eq_right (by omega)
  rw [act242.end259,e,Int.zero_mul,Int.zero_add,act242,form242.agree _ _ f]
  exact g n t (by omega)

theorem indep250.point259 (h : indep250 z 0 L R) :
    ∃ n≥L, n<R ∧ sq259 z 0 n := by
  apply Classical.byContradiction
  intro e
  have g : ∀ m≥L, m+0<R → act242 (fun _ => 1) 0 1 1 (fun i => ↑(z i)) m=0 := by
    intro m l r
    have u : ¬sq259 z 0 m := fun f => e ⟨m,l,r,f⟩
    obtain ⟨c,⟨i,v,k⟩,f⟩ := sq259.fail u
    rw [show i=0 by omega] at k
    have w := f m (Nat.le_refl _) (Nat.le_refl _)
    rw [act242,form242] at w ⊢
    rw [(Int.mul_eq_zero.mp w).resolve_left k,Int.mul_zero]
  have t := h _ g 0 (Nat.le_refl _)
  exact (by decide : (1 : Int)≠0) t

theorem indep250.square259 (h : indep250 z p (L+p) (R-p)) :
    ∃ n≥L, n+2*p<R ∧ sq259 z p n := by
  induction p generalizing L R with
  | zero => exact h.point259
  | succ p ih =>
    have k := h.lower259
    rw [show L+(p+1)=L+1+p by omega,show R-(p+1)=R-1-p by omega] at k
    obtain ⟨n,l,r,a⟩ := ih k
    apply Classical.byContradiction
    intro e
    have bad : ∀ j≥L, j<R-2*(p+1) → ¬sq259 z (p+1) j :=
      fun j b t f => e ⟨j,b,by omega,f⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨c,u,g⟩ := sq259.extend a (by omega) (by omega) bad
      apply u
      apply h c _ 0 (by omega)
      intro m s t
      exact g m (by omega) (by omega) m (by omega) (by omega)

end Collatz

namespace Collatz

def cross260 (d : Nat → Int) (q : Nat) (x y : Nat → Int) (s t : Nat) :=
  act242 d q 1 1 (fun i => x (s+i)*y (t+i)) 0

variable {p t : Nat}

theorem sparse260 (F : Nat → Nat → Int) (q : Nat) :
    ∃ d : Nat → Int, (∃ i≤2*q, d i≠0) ∧
      ∀ j<q, act242 d (2*q) 1 1 (F j) 0=0 := by
  let G := fun j i => if j<q then (F j i).toNat else (-F (j-q) i).toNat
  obtain ⟨d,e,h⟩ := sparse257 G (2*q)
  refine ⟨d,e,?_⟩
  intro j a
  have f : F j=fun i => 1*(↑(G j (i+0)) : Int)+(-1)*↑(G (j+q) i) := by
    funext i
    unfold G
    rw [ite_eq_left a,ite_eq_right (by omega),Nat.add_sub_cancel,Nat.add_zero]
    omega
  rw [f,act242.linear _ _ _ _ 1 (-1) (fun i => ↑(G j i)) (fun i => ↑(G (j+q) i)) 0 0,
    h j (by omega),h (j+q) (by omega),Int.mul_zero,Int.mul_zero,Int.add_zero]

theorem rectangle260 (x y : Nat → Int) (p : Nat) (u : 0<t) :
    ∃ q≤2*(p*t), ∃ d : Nat → Int, d q≠0 ∧
    ∀ i<p, ∀ j<t, cross260 d q x y i j=0 := by
  obtain ⟨d,e,h⟩ := sparse260 (fun k r => x (k/t+r)*y (k%t+r)) (p*t)
  obtain ⟨q,v,l,f⟩ := act242.trim249 e
  refine ⟨q,v,d,l,?_⟩
  intro i a j b
  have w : j+t*i<p*t := by
    have z := Nat.mul_le_mul_left t (show i+1≤p by omega)
    rw [Nat.mul_succ,Nat.mul_comm t p] at z
    omega
  have s := h _ w
  rw [Nat.add_mul_div_left _ _ u,Nat.div_eq_of_lt b,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,f] at s
  exact s

end Collatz

namespace Collatz

def rec260 (c : Nat → Int) (p N : Nat) (x : Nat → Int) :=
  ∀ n, n+p<N → act242 c p 1 1 x n=0

variable {p q t N : Nat} {c d b x y : Nat → Int}

theorem cross260.swap (d : Nat → Int) (q : Nat) (x y : Nat → Int) (s t : Nat) :
    cross260 d q x y s t=cross260 d q y x t s := by
  unfold cross260
  congr 1
  funext i
  exact Int.mul_comm _ _

theorem cross260.one (d : Nat → Int) (q : Nat) (x y : Nat → Int) (s t : Nat) :
    cross260 d q x y s t=act242 (fun i => d i*y (t+i)) q 1 1 x s := by
  unfold cross260 act242
  induction q with
  | zero => simp only [form242,Nat.add_zero];grind
  | succ q ih =>
    rw [form242,form242,ih,Nat.zero_add]
    grind

theorem cross260.diagonal (d : Nat → Int) (q : Nat) (x y : Nat → Int) (n : Nat) :
    cross260 d q x y n n=act242 d q 1 1 (fun i => x i*y i) n := by
  unfold cross260 act242
  induction q with
  | zero => simp [form242]
  | succ q ih => rw [form242,form242,ih,Nat.zero_add]

theorem cross260.spread {j : Nat} (e : c p≠0) (h : rec260 c p N x)
    (f : ∀ i<p, cross260 d q x y i j=0) :
    ∀ n, n+q<N → cross260 d q x y n j=0 := by
  simp only [cross260.one] at f ⊢
  intro n v
  exact act242.carry257 (L:=0) e (fun i _ u => h i u)
    (fun i a => by rw [Nat.zero_add];exact f i a) n (Nat.zero_le _) v

theorem rec260.product (a : 0<t) (e : c p≠0) (f : b t≠0)
    (h : rec260 c p N x) (g : rec260 b t N y)
    (z : ∀ i<2*(p*t), x i*y i=0) : ∀ i<N, x i*y i=0 := by
  obtain ⟨q,w,d,r,k⟩ := rectangle260 x y p a
  have u : rec260 d q N (fun i => x i*y i) := by
    intro n v
    have m : ∀ j<t, cross260 d q y x j n=0 := by
      intro j l
      rw [cross260.swap]
      exact cross260.spread e h (fun i s => k i s j l) n v
    rw [←cross260.diagonal,cross260.swap]
    exact cross260.spread f g m n v
  intro i l
  exact act242.fill249 (L:=0) (R:=N) (z:=fun j => x j*y j) r (fun n _ b => u n b)
    (fun j a => z _ (by omega)) i (Nat.zero_le _) l

end Collatz

namespace Collatz

def side260 (c : Nat → Int) (p : Nat) (y : Nat → Int) (a : Int) (n : Nat) :=
  a*y (n+p)+act242 c p 1 1 y n

def odd260 (c : Nat → Int) (p : Nat) (y : Nat → Int) (n : Nat) :=
  side260 c p y (3*c (p+1)) n+c (p+1)*2^(n+p)

variable {N p : Nat} {c y : Nat → Int}

theorem rec260.side (h : rec260 c (p+1) N y) (a : Int) :
    rec260 c (p+1) (N-p) (side260 c p y a) := by
  intro n t
  have w := act242.linear c (p+1) 1 1 a 1 y (act242 c p 1 1 y) p n
  simp only [Int.one_mul] at w
  unfold side260
  rw [w,act242.swap c c (p+1) p,h _ (by omega),act242.zero249 c
    (z:=act242 c (p+1) 1 1 y) (n:=n) (p:=p) (fun i u => h _ (by omega)),
    Int.mul_zero,Int.add_zero]

theorem rec260.addPower (h : rec260 c p N y) (a : Int) (r : Nat) :
    rec260 (next245 c p 2) (p+1) N (fun i => y i+a*2^(i+r)) := by
  intro n u
  rw [next245.eval]
  have e : (fun i => (y (i+1)+a*2^(i+1+r))-2*(y i+a*2^(i+r)))=
      fun i => 1*y (i+1)+(-2)*y i := by
    funext i
    rw [Nat.add_right_comm,Int.pow_succ]
    grind
  rw [e,act242.linear _ _ _ _ 1 (-2) y y 1 n,h _ (by omega),h _ (by omega),
    Int.mul_zero,Int.mul_zero,Int.add_zero]

theorem rec260.guess (h : rec260 c (p+1) N y) (e : c (p+1)≠0)
    (s : 2*((p+1)*(p+2))+p<N)
    (b : ∀ i, i+1<N → y (i+1)=y i ∨ y (i+1)=3*y i+2^i) :
    ∀ n, n+p<N → side260 c p y (c (p+1)) n=0 ∨ odd260 c p y n=0 := by
  have v : next245 c (p+1) 2 (p+2)≠0 := by
    rw [next245,ite_eq_right (by omega)]
    exact e
  have d : ∀ i<2*((p+1)*(p+2)), side260 c p y (c (p+1)) i * odd260 c p y i=0 := by
    intro i w
    have g := h i (by omega)
    rw [act242.end259,←Nat.add_assoc] at g
    rcases b (i+p) (by omega) with l|l
    · rw [l] at g
      exact Int.mul_eq_zero.mpr (Or.inl g)
    · rw [l] at g
      apply Int.mul_eq_zero.mpr
      right
      unfold odd260 side260
      grind
  intro n t
  exact Int.mul_eq_zero.mp (rec260.product (by omega : 0<p+2) e v (h.side _)
    ((h.side _).addPower _ _) d n (by omega))

end Collatz

namespace Collatz

def fork260 (y : Nat → Nat) (N : Nat) :=
  ∀ i<N, y (i+1)=y i ∨ y (i+1)=3*y i+2^i

def asInt260 (y : Nat → Nat) (i : Nat) : Int := y i

variable {N M p : Nat} {y z : Nat → Nat} {c : Nat → Int}

theorem fork260.grow (h : rec260 c (p+1) (N+1) (asInt260 y)) (e : c (p+1)≠0)
    (s : 2*((p+1)*(p+2))+p≤N) (b : fork260 y N) :
    ∃ z, (∀ i≤N, z i=y i) ∧ fork260 z (N+1) ∧ rec260 c (p+1) (N+2) (asInt260 z) := by
  have l : ∀ i, i+1<N+1 → asInt260 y (i+1)=asInt260 y i ∨
      asInt260 y (i+1)=3*asInt260 y i+2^i := by
    intro i t
    rcases b i (by omega) with g|g
    · left;unfold asInt260;rw [g]
    right
    simp only [asInt260,g,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    rfl
  have j := h.guess e (by omega) l (N-p) (by omega)
  have k : ∃ v : Nat, (v=y N ∨ v=3*y N+2^N) ∧
      c (p+1)*↑v+act242 c p 1 1 (asInt260 y) (N-p)=0 := by
    rcases j with f|f
    · refine ⟨y N,Or.inl rfl,?_⟩
      rw [side260,Nat.sub_add_cancel (by omega)] at f
      exact f
    refine ⟨3*y N+2^N,Or.inr rfl,?_⟩
    rw [odd260,side260,Nat.sub_add_cancel (by omega)] at f
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    change c (p+1)*(3*asInt260 y N+2^N)+_=0
    grind
  obtain ⟨v,d,j₁⟩ := k
  let z := fun i => if i=N+1 then v else y i
  have a : ∀ i≤N, z i=y i := fun i u => ite_eq_right (by omega)
  have r : z (N+1)=v := ite_eq_left rfl
  have w : ∀ i≥0, i<N+1 → asInt260 z i=asInt260 y i := by
    intro i _ g
    unfold asInt260
    rw [a i (by omega)]
  refine ⟨z,a,?_,?_⟩
  · intro i u
    by_cases g : i=N
    · rw [g,r,a N (Nat.le_refl _)]
      exact d
    rw [a _ (by omega),a _ (by omega)]
    exact b i (by omega)
  intro n u
  by_cases g : n+(p+1)<N+1
  · rw [act242.same250 w (Nat.zero_le _) g]
    exact h n g
  rw [act242.end259,act242.same250 w (Nat.zero_le _) (by omega),
    show n+(p+1)=N+1 by omega,show n=N-p by omega]
  change c (p+1)*↑(z (N+1))+_=0
  rwa [r]

end Collatz

namespace Collatz

variable {N M p : Nat} {y z : Nat → Nat} {c : Nat → Int}

theorem tower260 (P : Nat → (Nat → Nat) → Prop) (h : P M y)
    (step : ∀ N≥M, ∀ f, P N f → ∃ g, (∀ i≤N, g i=f i) ∧ P (N+1) g) :
    ∃ z : Nat → Nat, (∀ i≤M, z i=y i) ∧ ∀ k, ∃ f, (∀ i≤M+k, z i=f i) ∧ P (M+k) f := by
  let next : ∀ k, {f // P (M+k) f} → {f // P (M+(k+1)) f} :=
    fun k f => ⟨(step (M+k) (by omega) f.val f.property).choose,
      (step (M+k) (by omega) f.val f.property).choose_spec.2⟩
  let seq : (k : Nat) → {f // P (M+k) f} := Nat.rec ⟨y,h⟩ next
  have b : ∀ k, ∀ i≤M+k, (seq (k+1)).val i=(seq k).val i := by
    intro k i v
    exact (step (M+k) (by omega) (seq k).val (seq k).property).choose_spec.1 i v
  have d : ∀ i k, i≤M+k → ∀ m≥k, (seq m).val i=(seq k).val i := by
    intro i k v m a
    induction m with
    | zero => rw [show k=0 by omega]
    | succ m ih =>
      by_cases j : m<k
      · rw [show k=m+1 by omega]
      rw [b m i (by omega),ih (by omega)]
  let z := fun i => (seq i).val i
  have r : ∀ k, ∀ i≤M+k, z i=(seq k).val i := by
    intro k i t
    by_cases v : i≤k
    · exact (d i i (by omega) k v).symm
    exact d i k t i (by omega)
  exact ⟨z,r 0,fun k => ⟨_,r k,(seq k).property⟩⟩

theorem fork260.full (h : rec260 c (p+1) (M+1) (asInt260 y)) (e : c (p+1)≠0)
    (s : 2*((p+1)*(p+2))+p≤M) (b : fork260 y M) :
    ∃ z : Nat → Nat, (∀ i≤M, z i=y i) ∧ (∀ i, z (i+1)=z i ∨ z (i+1)=3*z i+2^i) ∧
      ∀ n, act242 c (p+1) 1 1 (asInt260 z) n=0 := by
  obtain ⟨z,t,k⟩ := tower260 (fun N f => fork260 f N ∧ rec260 c (p+1) (N+1) (asInt260 f))
    (M:=M) (y:=y) ⟨b,h⟩ (fun N l f g => fork260.grow g.2 e (by omega) g.1)
  refine ⟨z,t,?_,?_⟩
  · intro i
    obtain ⟨f,l,g,_⟩ := k (i+1)
    rw [l _ (by omega),l _ (by omega)]
    exact g i (by omega)
  intro n
  obtain ⟨f,l,_,w⟩ := k (n+(p+1))
  have j : ∀ i≥0, i<M+(n+(p+1))+1 → asInt260 z i=asInt260 f i := by
    intro i _ u
    unfold asInt260
    rw [l _ (by omega)]
  rw [act242.same250 j (Nat.zero_le _) (by omega)]
  exact w n (by omega)

end Collatz

namespace Collatz

def split262 (y : Nat → Nat) := ∀ i, y (i+1)=y i ∨ y (i+1)=3*y i+2^i

variable {y : Nat → Nat} {M z d b k i : Nat}

theorem split262.fixed (h : split262 y) (u : k≤i) :
    2^k ∣ y i ↔ 2^k ∣ y (i+1) := by
  rcases h i with e|e
  · rw [e]
  rw [e,←Nat.dvd_add_iff_left (Nat.pow_dvd_pow 2 u)]
  exact ⟨fun v => Nat.dvd_mul_left_of_dvd v 3,
    (Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left⟩

theorem split262.tail (h : split262 y) (u : k≤i) :
    2^k ∣ y k ↔ 2^k ∣ y i := by
  induction i with
  | zero => rw [show k=0 by omega]
  | succ i ih =>
    by_cases w : k=i+1
    · rw [w]
    exact Iff.trans (ih (by omega)) (h.fixed (by omega))

end Collatz

namespace Collatz

def rise262 (x i : Nat) := 2^i*run x i

variable {y : Nat → Nat} {x i p N M K : Nat} {c d : Nat → Int}

theorem rise262.split (x : Nat) : split262 (rise262 x) := by
  intro i
  rw [rise262,run,Nat.pow_succ,Nat.mul_assoc,rise262]
  rcases Nat.mod_two_eq_zero_or_one (run x i) with h|h
  · left
    rw [T,ite_eq_left h,show 2*(run x i/2)=run x i by omega]
  right
  rw [T,ite_eq_right (by omega : run x i%2≠0),
    show 2*((3*run x i+1)/2)=3*run x i+1 by omega,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

theorem split262.true (h : split262 y) (w : ∀ k, 2^k ∣ y k) (z : y 0=x) :
    y=rise262 x := by
  funext i
  unfold rise262
  induction i with
  | zero => simpa [run] using z
  | succ i ih =>
    have v := w (i+1)
    rw [Nat.pow_succ] at v
    rw [run,Nat.pow_succ,Nat.mul_assoc]
    rcases h i with f|f
    · rw [f,ih] at v ⊢
      have a := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos i) v
      rw [T,ite_eq_left (by omega : run x i%2=0),show 2*(run x i/2)=run x i by omega]
    rw [f,ih,Nat.mul_left_comm 3,←Nat.mul_succ] at v ⊢
    have a := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos i) v
    rw [T,ite_eq_right (by omega : run x i%2≠0),
      show 2*((3*run x i+1)/2)=3*run x i+1 by omega]

end Collatz

namespace Collatz

def scaled262 (c : Nat → Int) (p i : Nat) := c i*(2:Int)^(p-i)

variable {x p r n : Nat} {c d : Nat → Int}

theorem act242.weight262 (h : ∀ i≤r, d i*(2:Int)^i=c i*(2:Int)^p) :
    act242 d r 1 1 (asInt260 (rise262 x)) n=
      (2:Int)^(n+p)*act242 c r 1 1 (asInt260 (run x)) n := by
  induction r with
  | zero =>
    have w := h 0 (by omega)
    rw [Int.pow_zero,Int.mul_one] at w
    simp only [act242,form242,asInt260,rise262,w,Int.natCast_mul,Int.natCast_pow,Int.pow_add]
    change _*((2:Int)^n*_) = _
    ac_rfl
  | succ r ih =>
    rw [act242.end259,act242.end259,ih (fun i u => h i (by omega)),Int.mul_add]
    congr 1
    simp only [asInt260,rise262,Int.natCast_mul,Int.natCast_pow]
    change d (r+1)*((2:Int)^(n+(r+1))*_) = _
    rw [Int.pow_add 2 n (r+1),Int.pow_add 2 n p]
    have z := h (r+1) (Nat.le_refl _)
    rw [←Int.mul_assoc,←Int.mul_assoc (d (r+1)),Int.mul_right_comm (d (r+1)),z]
    ac_rfl

theorem scaled262.value (c : Nat → Int) (p x n : Nat) :
    act242 (scaled262 c p) p 1 1 (asInt260 (rise262 x)) n=
      (2:Int)^(n+p)*act242 c p 1 1 (asInt260 (run x)) n := by
  apply act242.weight262
  intro i v
  rw [scaled262,Int.mul_assoc,←Int.pow_add,Nat.sub_add_cancel v]

end Collatz

namespace Collatz

variable {p n : Nat} {c z : Nat → Int}

theorem act242.half263 (z : Nat → Int) (n : Nat) (h : ∀ i≤p, c i%2=0) :
    act242 c p 1 1 z n=2*act242 (fun i => c i/2) p 1 1 z n := by
  induction p with
  | zero =>
    have s : c 0=2*(c 0/2) := by have := h 0 (by omega);omega
    rw [act242,act242,form242,form242,←Int.mul_assoc,←s]
  | succ p ih =>
    have s : c (p+1)=2*(c (p+1)/2) := by have := h (p+1) (by omega);omega
    rw [act242.end259,act242.end259,ih (fun i u => h i (by omega)),Int.mul_add,←Int.mul_assoc,←s]

theorem act242.primitive263 (e : c p≠0) (g : ∀ n, act242 c p 1 1 z n=0) :
    ∃ b : Nat → Int, (∃ i≤p, b i%2≠0) ∧ ∀ n, act242 b p 1 1 z n=0 := by
  generalize h : (c p).natAbs = k
  induction k using Nat.strongRecOn generalizing c with
  | ind k ih =>
    by_cases v : ∃ i≤p, c i%2≠0
    · exact ⟨c,v,g⟩
    have y : ∀ i≤p, c i%2=0 := fun i u => Classical.byContradiction (fun l => v ⟨i,u,l⟩)
    have w := y p (Nat.le_refl _)
    apply ih (c p/2).natAbs (by omega) (c:=fun i => c i/2) (by dsimp;omega) _ rfl
    intro n
    have d := g n
    rw [act242.half263 z n y] at d
    omega

theorem act242.reduce263 (c z : Nat → Int) (n p : Nat) :
    act242 c p 1 1 z n%2=act242 (fun i => c i%2) p 1 1 z n%2 := by
  induction p with
  | zero => rw [act242,act242,form242,form242,Int.mul_emod,Int.mul_emod (c 0%2) (z n),Int.emod_emod]
  | succ p ih =>
    rw [act242.end259,act242.end259,Int.add_emod,Int.add_emod (c (p+1)%2*_),
      ih,Int.mul_emod,Int.mul_emod (c (p+1)%2) (z (n+(p+1))),Int.emod_emod]

end Collatz

namespace Collatz

variable {x : Nat → Nat} {p i j n m : Nat} {c : Nat → Int}

theorem act242.like263 (c : Nat → Int) (h : ∀ k≤p, x (n+k)%2=x (m+k)%2) :
    act242 c p 1 1 (fun i => ↑(x i)) n%2=act242 c p 1 1 (fun i => ↑(x i)) m%2 := by
  induction p with
  | zero =>
    have w := h 0 (by omega)
    simp only [Nat.add_zero] at w
    have z : (↑(x n):Int)%2=↑(x m)%2 := by omega
    rw [act242,act242,form242,form242,Int.mul_emod,Int.mul_emod (c 0) (↑(x m)),z]
  | succ p ih =>
    have w := h (p+1) (by omega)
    have z : (↑(x (n+(p+1))):Int)%2=↑(x (m+(p+1)))%2 := by omega
    rw [act242.end259,act242.end259,Int.add_emod,Int.add_emod (_*↑(x (m+(p+1)))),
      Int.mul_emod,Int.mul_emod (c (p+1)) (↑(x (m+(p+1)))),z,ih (fun k b => h _ (by omega))]

theorem act242.bit263 (e : c p=1)
    (a : ∀ k, act242 c p 1 1 (fun i => ↑(x i)) k%2=0)
    (h : ∀ k<p, x (i+k)%2=x (j+k)%2) :
    ∀ n, x (i+n)%2=x (j+n)%2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n<p
    · exact h n b
    have u := a (i+(n-p))
    have v := a (j+(n-p))
    cases p with
    | zero =>
      rw [act242,form242,e,Int.one_mul,Nat.sub_zero] at u v
      omega
    | succ p =>
      have g := act242.like263 (p:=p) (x:=x) (n:=i+(n-(p+1))) (m:=j+(n-(p+1))) c
        (fun k w => by rw [Nat.add_assoc,Nat.add_assoc j];exact ih _ (by omega))
      rw [act242.end259,e,Int.one_mul,Nat.add_assoc,Nat.sub_add_cancel (by omega)] at u v
      omega

theorem act242.agree263 (e : c p≠0)
    (a : ∀ k, act242 c p 1 1 (fun i => ↑(x i)) k=0)
    (h : ∀ k<p, x (i+k)%2=x (j+k)%2) :
    ∀ n, x (i+n)%2=x (j+n)%2 := by
  obtain ⟨b,⟨k,w,l⟩,g⟩ := act242.primitive263 e a
  obtain ⟨q,t,r,f⟩ := act242.trim249 (c:=fun i => b i%2) ⟨k,w,l⟩
  have u : b q%2=1 := by dsimp at r;omega
  apply act242.bit263 (c:=fun i => b i%2) (p:=q) u _ (fun k d => h _ (by omega))
  intro n
  rw [←f,←act242.reduce263,g]
  rfl

end Collatz

namespace Collatz

variable {x p M K : Nat} {c : Nat → Int}

theorem pairBits263 (x p : Nat) : ∃ i≤2^p, ∃ j≤2^p, i≠j ∧ Agree x i j p := by
  let b := fun (i k : Nat) => run x (i+k)%2
  have z : ∀ i k, b i k<2 := fun _ _ => Nat.mod_lt _ (by decide)
  apply Classical.byContradiction
  intro e
  apply pigeon138 (2^p) (fun i => pack249 2 (b i) p)
    (fun i _ => pack249.lt (fun k _ => z i k))
  intro i l j t h
  have f := pack249.eq (fun k _ => z i k) (fun k _ => z j k) (p:=p) h
  exact Classical.byContradiction (fun w => e ⟨i,l,j,t,w,f⟩)

theorem act242.repeat263 (e : c p≠0) (h : ∀ n, act242 c p 1 1 (asInt260 (run x)) n=0) :
    ∃ i≤2^p, ∃ j≤2^p, i≠j ∧ run x i=run x j := by
  obtain ⟨i,l,j,t,w,g⟩ := pairBits263 x p
  let N := run x i+run x j
  have a : Agree x i j N := fun k _ => act242.agree263 (x:=run x) (i:=i) (j:=j) e h g k
  have b := (show N<2^N from Nat.lt_two_pow_self)
  exact ⟨i,l,j,t,w,a.equal (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) b)⟩

end Collatz

namespace Collatz

theorem act242.mul246 (c y : Nat → Int) (p : Nat) (z : Int) (n : Nat) :
    act242 c p 1 1 (fun i => z*y i) n=z*act242 c p 1 1 y n := by
  have a := act242.linear c p 1 1 z 0 y y 0 n
  simpa only [Int.zero_mul,Int.add_zero,Nat.add_zero] using a

end Collatz

namespace Collatz

variable {D W : Int} {p n : Nat} {c y : Nat → Int}

theorem act242.end251 (h : act242 c p 1 1 y n=0)
    (v : ∀ i<p, D∣W*y (n+i)) : D∣c p*(W*y (n+p)) := by
  cases p with
  | zero =>
    rw [act242,form242] at h
    rw [Nat.add_zero,Int.mul_left_comm,h,Int.mul_zero]
    exact Int.dvd_zero _
  | succ p =>
    have f := act242.div251 c (D:=D) (W:=W) (n:=n) (p:=p) (y:=y)
      (fun _ t => v _ (by omega))
    rw [act242,form242,Int.one_pow,Int.mul_one,Int.one_mul] at h
    rw [act242] at f
    have g : c (p+1)*y (n+(p+1)) = -form242 c 1 1 y n p := by omega
    rw [Int.mul_left_comm,g,Int.mul_neg]
    exact Int.dvd_neg.mpr f

end Collatz

namespace Collatz

variable {α β : Type}

def pick231 (w : α → Int) : (List α → Int) → List α → Int
  | _, [] => 0
  | f, a::l => w a*f l-pick231 w (fun s => f (a::s)) l

theorem pick231.value (w : α → Int) (f g : List α → Int) (h : List α → Int)
    (x y : Int) (e : ∀ t, h t=x*f t+y*g t) (l : List α) :
    pick231 w h l=x*pick231 w f l+y*pick231 w g l := by
  induction l generalizing f g h with
  | nil => simp [pick231]
  | cons a l ih =>
    have z := ih (fun t => f (a::t)) (fun t => g (a::t)) (fun t => h (a::t)) (fun t => e (a::t))
    rw [pick231,pick231,pick231,e l,z]
    grind

theorem pick231.weights (w u v : α → Int) (f : List α → Int) (x y : Int)
    (e : ∀ t, w t=x*u t+y*v t) (l : List α) :
    pick231 w f l=x*pick231 u f l+y*pick231 v f l := by
  induction l generalizing f with
  | nil => simp [pick231]
  | cons a l ih =>
    rw [pick231,pick231,pick231,ih,e a]
    grind

theorem pick231.zero (w : α → Int) (l : List α) :
    pick231 w (fun _ => 0) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pick231,ih]

theorem pick231.exchange (w : α → Int) (v : β → Int) (f : List α → List β → Int)
    (l : List α) (r : List β) :
    pick231 w (fun s => pick231 v (f s) r) l =
      pick231 v (fun t => pick231 w (fun s => f s t) l) r := by
  induction l generalizing f with
  | nil => simp [pick231,pick231.zero]
  | cons a l ih =>
    have g := ih (fun s => f (a::s))
    rw [pick231,g]
    have z := pick231.value v (f l) (fun t => pick231 w (fun s => f (a::s) t) l)
      (fun t => pick231 w (fun s => f s t) (a::l)) (w a) (-1)
      (by intro t;rw [pick231];grind) r
    rw [z]
    grind

theorem pick231.swap (w u : α → Int) (f : List α → Int) (l : List α) :
    pick231 w (pick231 u f) l = -pick231 u (pick231 w f) l := by
  induction l generalizing f with
  | nil => simp [pick231]
  | cons a l ih =>
    have g := ih (fun s => f (a::s))
    have h : ∀ v z : α → Int, pick231 v (fun t => pick231 z f (a::t)) l =
        z a*pick231 v f l+(-1)*pick231 v (pick231 z (fun s => f (a::s))) l :=
      fun v z => pick231.value _ _ _ _ _ _ (by intro t;rw [pick231];grind) _
    rw [pick231,pick231,h,h]
    grind

end Collatz

namespace Collatz

variable {α β : Type}

def det231 (M : α → β → Int) : List α → List β → Int
  | [], [] => 1
  | [], _::_ => 0
  | a::l, r => pick231 (M a) (det231 M l) r

theorem det231.col (M : α → β → Int) (l : List α) (b : β) (r : List β) :
    det231 M l (b::r)=pick231 (fun a => M a b) (fun s => det231 M s r) l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    have t := pick231.exchange (M a) (fun i => M i b) (fun x y => det231 M y x) r l
    have s : (fun x => det231 M l (b::x)) =
        (fun x => pick231 (fun i => M i b) (fun y => det231 M y x) l) := funext ih
    rw [det231,pick231,s,t]
    rfl

theorem det231.transpose (M : α → β → Int) (l : List α) (r : List β) :
    det231 M l r=det231 (fun b a => M a b) r l := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    rw [det231,det231.col _ r a]
    exact congrArg (fun f => pick231 (M a) f r) (funext ih)

theorem det231.swap (M : α → β → Int) (u : List α) (a b : α) (l : List α) (r : List β) :
    det231 M (u++a::b::l) r= -det231 M (u++b::a::l) r := by
  induction u generalizing r with
  | nil => exact pick231.swap (M a) (M b) (det231 M l) r
  | cons d u ih =>
    simp only [List.cons_append,det231]
    have g := pick231.value (M d) (det231 M (u++b::a::l)) (fun _ => 0)
      (det231 M (u++a::b::l)) (-1) 0 (by intro t;simpa using ih t) r
    simpa using g

theorem det231.dup (M : α → β → Int) (a : α) (u v l : List α) (r : List β) :
    det231 M (u++a::(v++a::l)) r=0 := by
  induction v generalizing u with
  | nil =>
    have h := det231.swap M u a a l r
    simp only [List.nil_append]
    omega
  | cons b v ih =>
    have h := ih (u++[b])
    simp only [List.append_assoc,List.singleton_append] at h
    rw [List.cons_append,det231.swap,h,Int.neg_zero]

theorem det231.lin (M : α → β → Int) (a b c : α) (x y : Int)
    (s : ∀ j, M a j=x*M b j+y*M c j) (u l : List α) (r : List β) :
    det231 M (u++a::l) r=x*det231 M (u++b::l) r+y*det231 M (u++c::l) r := by
  induction u generalizing r with
  | nil => exact pick231.weights _ _ _ _ _ _ s _
  | cons d u ih =>
    simp only [List.cons_append,det231]
    exact pick231.value _ _ _ _ _ _ ih _

end Collatz

namespace Collatz

variable {α β : Type}

theorem det231.map (f : α → β) (M : β → Nat → Int) (l : List α) (r : List Nat) :
    det231 M (l.map f) r=det231 (fun a => M (f a)) l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    rw [List.map_cons,det231,det231]
    exact congrArg (fun g => pick231 (M (f a)) g r) (funext ih)

def frame231 (l : List (Nat → Int)) (r : List Nat) := det231 (fun f => f) l r

end Collatz

namespace Collatz

def jump264 (t : Nat) (u : Nat → Int) (n : Nat) := u (n+t)-u n

def diff264 (t : Nat) (u : Nat → Int) : Nat → Nat → Int
  | 0 => u
  | k+1 => jump264 t (diff264 t u k)

def tight264 (D b : Nat) (u : Nat → Int) :=
  ∀ j n, (↑D : Int)^(b+2*j) ∣ diff264 1 u j n

variable {u : Nat → Int} {D b : Nat} {m : Int}

theorem jump264.swap (t s : Nat) (u : Nat → Int) :
    jump264 t (jump264 s u)=jump264 s (jump264 t u) := by
  funext n
  unfold jump264
  rw [Nat.add_right_comm n t s]
  omega

theorem diff264.step (t : Nat) (u : Nat → Int) (j s : Nat) :
    diff264 t (jump264 s u) j=jump264 s (diff264 t u j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diff264,ih,jump264.swap,diff264]

theorem jump264.long (h : ∀ n, m ∣ jump264 1 u n) (t n : Nat) :
    m ∣ jump264 t u n := by
  induction t with
  | zero => rw [jump264,Nat.add_zero,Int.sub_self];exact Int.dvd_zero _
  | succ t ih =>
    have a := Int.dvd_add (h (n+t)) ih
    unfold jump264 at a ⊢
    rw [show u (n+t+1)-u (n+t)+(u (n+t)-u n)=u (n+t+1)-u n by omega] at a
    exact a

theorem jump264.first (h : ∀ n, m ∣ jump264 1 (jump264 1 u) n) (t n : Nat) :
    m ∣ jump264 t u n-↑t*jump264 1 u n := by
  induction t with
  | zero => simp [jump264]
  | succ t ih =>
    have a := Int.dvd_add (jump264.long h t n) ih
    have w : jump264 (t+1) u n=jump264 1 u (n+t)+jump264 t u n := by
      unfold jump264
      rw [←Nat.add_assoc]
      omega
    rw [w,Int.natCast_succ,Int.add_mul,Int.one_mul]
    change m ∣ jump264 1 u (n+t)-jump264 1 u n+(jump264 t u n-↑t*jump264 1 u n) at a
    exact (show jump264 1 u (n+t)-jump264 1 u n+(jump264 t u n-↑t*jump264 1 u n)=
      jump264 1 u (n+t)+jump264 t u n-(↑t*jump264 1 u n+jump264 1 u n) by omega) ▸ a

end Collatz

namespace Collatz

variable {u : Nat → Int} {D b : Nat}

theorem tight264.first (h : tight264 D b u) (j n : Nat) :
    (↑D:Int)^(b+2*j+4) ∣ diff264 1 (jump264 D u) j n-↑D*diff264 1 u (j+1) n := by
  rw [diff264.step,diff264]
  apply jump264.first
  intro i
  have s := h (j+2) i
  rw [show b+2*(j+2)=b+2*j+4 by omega,diff264,diff264] at s
  exact s

theorem tight264.next (h : tight264 D b u) : tight264 D (b+3) (jump264 D u) := by
  intro j n
  have e := h.first j n
  have f := Int.mul_dvd_mul (Int.dvd_refl (↑D:Int)) (h (j+1) n)
  rw [←Int.pow_succ',show b+2*(j+1)+1=b+3+2*j by omega] at f
  rw [show b+2*j+4=b+3+2*j+1 by omega,Int.pow_succ] at e
  have g := Int.dvd_add (Int.dvd_trans (Int.dvd_mul_right _ _) e) f
  rwa [Int.sub_add_cancel] at g

theorem tight264.coarse (h : tight264 D b u) (k n : Nat) :
    (↑D:Int)^(b+3*k+1) ∣ diff264 D u k n-(↑D:Int)^k*diff264 1 u k n := by
  induction k generalizing b u with
  | zero => simp [diff264]
  | succ k ih =>
    have g := ih h.next
    have w := Int.mul_dvd_mul (Int.dvd_refl ((↑D:Int)^k)) (h.first k n)
    rw [←Int.pow_add,show k+(b+2*k+4)=b+3*(k+1)+1 by omega,Int.mul_sub,
      ←Int.mul_assoc,←Int.pow_succ] at w
    rw [show b+3+3*k+1=b+3*(k+1)+1 by omega,diff264.step] at g
    have z := Int.dvd_add g w
    rw [show ∀ a b c : Int, a-b+(b-c)=a-c by intros;omega] at z
    exact z

end Collatz

namespace Collatz

variable {u : Nat → Int} {D b : Nat}

theorem tight264.up (h : tight264 D b u) (a : 2≤D) (v : ∀ n, u (D*n)=0) :
    tight264 D (b+1) u := by
  have z : ∀ k n, diff264 D u k (D*n)=0 := by
    intro k
    induction k with
    | zero => exact v
    | succ k ih =>
      intro n
      rw [diff264,jump264,←Nat.mul_succ,ih,ih,Int.sub_zero]
  have e : ∀ n j, (↑D:Int)^(b+1+2*j) ∣ diff264 1 u j n := by
    intro n
    induction n with
    | zero =>
      intro j
      have b₀ := z j 0
      rw [Nat.mul_zero] at b₀
      have l := h.coarse j 0
      rw [b₀,Int.zero_sub,Int.dvd_neg,show b+3*j+1=j+(b+1+2*j) by omega,
        Int.pow_add] at l
      exact Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by omega)) l
    | succ n ih =>
      intro j
      have g := ih (j+1)
      rw [show b+1+2*(j+1)=b+1+2*j+2 by omega,Int.pow_add,diff264,jump264] at g
      have w := Int.dvd_add (Int.dvd_trans (Int.dvd_mul_right _ _) g) (ih j)
      rwa [Int.sub_add_cancel] at w
  exact fun j n => e n j

theorem tight264.zero (h : tight264 D 0 u) (a : 2≤D) (v : ∀ n, u (D*n)=0) :
    ∀ n, u n=0 := by
  have g : ∀ b, tight264 D b u := by
    intro b
    induction b with
    | zero => exact h
    | succ b ih => exact ih.up a v
  intro n
  have j := g (u n).natAbs 0 n
  rw [Nat.mul_zero,Nat.add_zero,diff264] at j
  have k := Int.natAbs_dvd_natAbs.mpr j
  rw [Int.natAbs_pow,Int.natAbs_natCast] at k
  apply Classical.byContradiction
  intro z
  exact Nat.not_le_of_lt (Nat.lt_pow_self a) (Nat.le_of_dvd (Int.natAbs_pos.mpr z) k)

end Collatz

namespace Collatz

def sample264 (t : Nat) (u : Nat → Int) (n : Nat) := u (t*n)

variable {u v : Nat → Int} {D b : Nat}

theorem diff264.sample (t : Nat) (u : Nat → Int) (j : Nat) :
    diff264 1 (sample264 t u) j=sample264 t (diff264 t u j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diff264,ih,diff264]
    funext n
    rw [jump264,sample264,sample264,sample264,jump264,Nat.mul_succ]

theorem tight264.sample (h : tight264 D b u) (k j n : Nat) :
    (↑D:Int)^(b+(2+k)*j) ∣ diff264 1 (sample264 (D^k) u) j n := by
  induction k generalizing j n with
  | zero =>
    rw [Nat.pow_zero,show sample264 1 u=u by funext i;rw [sample264,Nat.one_mul]]
    exact h j n
  | succ k ih =>
    have f : sample264 (D^(k+1)) u=sample264 D (sample264 (D^k) u) := by
      funext i
      unfold sample264
      rw [Nat.pow_succ,Nat.mul_assoc]
    rw [f,diff264.sample,sample264]
    have g : ∀ l i, (↑D:Int)^(b+(2+k)*(j+l)+j) ∣
        diff264 D (diff264 1 (sample264 (D^k) u) l) j i := by
      induction j with
      | zero =>
        intro l i
        rw [Nat.zero_add,Nat.add_zero,diff264]
        exact ih l i
      | succ j prev =>
        intro l i
        rw [diff264]
        have q := prev (l+1)
        have a := prev (l+2)
        have m := jump264.first (u:=diff264 D (diff264 1 (sample264 (D^k) u) l) j)
          (m:=(↑D:Int)^(b+(2+k)*(j+(l+2))+j)) (fun r => by
            rw [←diff264.step,←diff264.step]
            exact a r) D i
        have w := Int.mul_dvd_mul (Int.dvd_refl (↑D:Int)) (q i)
        rw [←Int.pow_succ',show j+(l+1)=j+1+l by omega] at w
        rw [←diff264.step D _ j 1] at m
        rw [show b+(2+k)*(j+(l+2))+j=b+(2+k)*(j+1+l)+(j+1)+(k+1) by grind,
          Int.pow_add] at m
        have y := Int.dvd_add (Int.dvd_trans (Int.dvd_mul_right _ _) m) w
        simp only [diff264,Int.sub_add_cancel] at y
        exact y
    rw [show b+(2+(k+1))*j=b+(2+k)*(j+0)+j by grind]
    exact g 0 _

end Collatz

namespace Collatz

variable {u v : Nat → Int} {D k : Nat}

theorem tight264.powZero (h : tight264 D 0 u) (a : 2≤D)
    (v : ∀ n, u (D^k*n)=0) : ∀ n, u n=0 := by
  induction k with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using v
  | succ k ih =>
    apply ih
    have g : tight264 D 0 (sample264 (D^k) u) := by
      intro j n
      have e := h.sample k j n
      rw [Nat.add_mul,←Nat.add_assoc,Int.pow_add] at e
      exact Int.dvd_trans (Int.dvd_mul_right _ _) e
    apply g.zero a
    intro n
    rw [sample264,←Nat.mul_assoc,←Nat.pow_succ,v]

theorem tight264.near (h : tight264 D 0 u) (k n : Nat) :
    (↑D:Int)^(2+k) ∣ u (D^k*n)-u 0 := by
  have f : ∀ i, (↑D:Int)^(2+k) ∣ jump264 1 (sample264 (D^k) u) i := by
    intro i
    have g := h.sample k 1 i
    rw [Nat.mul_one,Nat.zero_add] at g
    exact g
  have z := jump264.long f n 0
  rwa [jump264,sample264,sample264,Nat.zero_add,Nat.mul_zero] at z

theorem tight264.choose (h : tight264 D 0 u) (g : tight264 D 0 v) (a : 2≤D)
    (w : u 0≠0) (e : ∀ n, u n*v n=0) : ∀ n, v n=0 := by
  let k := (u 0).natAbs
  apply g.powZero (k:=k) a
  intro n
  apply (Int.mul_eq_zero.mp (e _)).resolve_left
  intro z
  have l := h.near k n
  rw [z,Int.zero_sub,Int.dvd_neg] at l
  have m := Int.natAbs_dvd_natAbs.mpr l
  rw [Int.natAbs_pow,Int.natAbs_natCast] at m
  have j : k<D^(2+k) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_pow_self a)
  exact Nat.not_le_of_lt j (Nat.le_of_dvd (Int.natAbs_pos.mpr w) m)

end Collatz

namespace Collatz

def law265 (c : Nat → Int) (p : Nat) (z : Nat → Int) :=
  ∀ i, act242 c p 1 1 z i=0

variable {c z : Nat → Int} {p M n t : Nat} {x y : Int}

theorem cop265 (v : c 0≠0) (e : c p≠0) :
    ∃ D≥2, (D^2).Coprime (c 0).natAbs ∧ (D^2).Coprime (c p).natAbs := by
  let H := (c 0).natAbs*(c p).natAbs
  have h : 0<H := Nat.mul_pos (Int.natAbs_pos.mpr v) (Int.natAbs_pos.mpr e)
  have f : (H+1).Coprime H := by
    apply Nat.eq_one_of_dvd_one
    have d := Nat.dvd_sub (Nat.gcd_dvd_left (H+1) H) (Nat.gcd_dvd_right (H+1) H)
    rwa [Nat.add_sub_cancel_left] at d
  exact ⟨H+1,by omega,Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) (f.pow_left 2),
    Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) (f.pow_left 2)⟩

theorem cancel265 (a : M.Coprime x.natAbs) (h : (↑M:Int) ∣ x*y) : (↑M:Int) ∣ y := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at h
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact a.dvd_of_dvd_mul_left h

theorem law265.jump (h : law265 c p z) (t : Nat) : law265 c p (jump264 t z) := by
  intro n
  have v := act242.linear c p 1 1 1 (-1) z z t n
  rw [h,h] at v
  unfold jump264
  simpa only [Int.one_mul,Int.neg_mul,Int.mul_zero,Int.add_zero,Int.sub_eq_add_neg]
    using v

theorem law265.toEnd (h : law265 c p z) (e : M.Coprime (c p).natAbs)
    (a : ∀ i<p, (↑M:Int) ∣ z (n+i)) : (↑M:Int) ∣ z (n+p) := by
  have g := act242.end251 (D:=↑M) (W:=1) (h n)
    (fun i w => by rw [Int.one_mul];exact a _ w)
  rw [Int.one_mul] at g
  exact cancel265 e g

theorem law265.toStart (h : law265 c p z) (e : M.Coprime (c 0).natAbs)
    (a : ∀ i<p, (↑M:Int) ∣ z (n+1+i)) : (↑M:Int) ∣ z n := by
  have b := h n
  apply cancel265 e
  cases p with
  | zero => rw [act242,form242] at b;rw [b];exact Int.dvd_zero _
  | succ p =>
    have g := act242.div251 (fun i => c (i+1)) (D:=↑M) (W:=1) (n:=n+1) (p:=p)
      (y:=z) (fun i w => by rw [Int.one_mul];exact a _ (by omega))
    rw [Int.one_mul] at g
    rw [act242.front259] at b
    rw [show c 0*z n= -act242 (fun i => c (i+1)) p 1 1 z (n+1) by omega]
    exact Int.dvd_neg.mpr g

end Collatz

namespace Collatz

variable {c z : Nat → Int} {p M n : Nat}

theorem law265.band (h : law265 c p z) (v : M.Coprime (c 0).natAbs)
    (e : M.Coprime (c p).natAbs) (a : ∀ i<p, (↑M:Int) ∣ z (n+i)) :
    ∀ i, (↑M:Int) ∣ z i := by
  have f : ∀ i, n≤i → (↑M:Int) ∣ z i := by
    intro i l
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases g : i<n+p
      · have j := a (i-n) (by omega)
        rwa [Nat.add_sub_of_le l] at j
      have b := h.toEnd e (n:=i-p) (fun j u => ih _ (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at b
  have r : ∀ k i, n≤i+k → (↑M:Int) ∣ z i := by
    intro k
    induction k with
    | zero => exact f
    | succ k ih => exact fun i l => h.toStart v (fun j _ => ih _ (by omega))
  exact fun i => r n i (by omega)

theorem copies265 (z : Nat → Int) (p : Nat) (a : 0<M) :
    ∃ i, ∃ t≤M^p, 0<t ∧ ∀ k<p, (↑M:Int) ∣ jump264 t z (i+k) := by
  let F := fun i j => (z (i+j)%↑M).toNat
  have l : ∀ i j, F i j<M := by
    intro i j
    have w := Int.emod_lt_of_pos (z (i+j)) (show 0<(↑M:Int) by omega)
    unfold F
    omega
  have g : ∀ i≤M^p, ∀ j≤M^p, i<j →
      pack249 M (F i) p=pack249 M (F j) p →
      ∀ k<p, (↑M:Int) ∣ jump264 (j-i) z (i+k) := by
    intro i _ j _ u e k t
    have b := pack249.eq (fun k _ => l i k) (fun k _ => l j k) e k t
    have y := Int.emod_nonneg (z (i+k)) (show (↑M:Int)≠0 by omega)
    have w := Int.emod_nonneg (z (j+k)) (show (↑M:Int)≠0 by omega)
    unfold F at b
    rw [jump264,show i+k+(j-i)=j+k by omega]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by omega))
  apply Classical.byContradiction
  intro b
  apply pigeon138 (M^p) (fun i => pack249 M (F i) p)
    (fun i _ => pack249.lt (fun j _ => l i j))
  intro i t j u e
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (b ⟨i,j-i,by omega,by omega,g i t j u v e⟩)
  · exact v
  exact False.elim (b ⟨j,i-j,by omega,by omega,g j u i t v e.symm⟩)

end Collatz

namespace Collatz

def common265 : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*common265 n

def shared265 (c : Nat → Int) (p M t : Nat) :=
  ∀ z, law265 c p z → ∀ i, (↑M:Int) ∣ jump264 t z i

variable {c z : Nat → Int} {p M t n : Nat}

theorem common265.pos (n : Nat) : 0<common265 n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem common265.dvd (h : 0<t) (a : t≤n) : t ∣ common265 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [common265]
    by_cases g : t=n+1
    · rw [g];exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem jump264.mult265 (h : ∀ i, (↑M:Int) ∣ jump264 t z i) (k i : Nat) :
    (↑M:Int) ∣ jump264 (t*k) z i := by
  induction k with
  | zero => simp [jump264]
  | succ k ih =>
    have w := Int.dvd_add (h (i+t*k)) ih
    unfold jump264 at w ⊢
    rw [Nat.mul_succ,←Nat.add_assoc]
    rwa [show z (i+t*k+t)-z (i+t*k)+(z (i+t*k)-z i)=z (i+t*k+t)-z i by omega] at w

theorem shared265.build (u : 0<M) (v : M.Coprime (c 0).natAbs)
    (e : M.Coprime (c p).natAbs) : shared265 c p M (common265 (M^p)) := by
  intro z h i
  obtain ⟨n,t,b,a,f⟩ := copies265 z p u
  obtain ⟨k,g⟩ := common265.dvd a b
  rw [g]
  exact jump264.mult265 ((h.jump t).band v e f) k i

theorem shared265.divide (a : shared265 c p M t) (u : 0<M) (h : law265 c p z) :
    ∃ w, law265 c p w ∧ ∀ i, jump264 t z i=↑M*w i := by
  let w := fun i => jump264 t z i/↑M
  have f : jump264 t z=fun i => ↑M*w i := funext (fun i => (Int.mul_ediv_cancel' (a z h i)).symm)
  refine ⟨w,?_,fun i => congrFun f i⟩
  intro n
  have b := h.jump t n
  rw [f,act242.mul246] at b
  exact (Int.mul_eq_zero.mp b).resolve_left (by omega)

end Collatz

namespace Collatz

def phase265 (z : Nat → Int) (n t i : Nat) := z (n+t*i)

variable {c z : Nat → Int} {p D t : Nat}

theorem diff264.scale265 (a : Int) (z : Nat → Int) (j n : Nat) :
    diff264 1 (fun i => a*z i) j n=a*diff264 1 z j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [diff264,jump264,ih,ih,diff264,jump264,Int.mul_sub]

theorem shared265.tight (a : shared265 c p (D^2) t) (u : 2≤D) (h : law265 c p z) (n : Nat) :
    tight264 D 0 (phase265 z n t) := by
  intro j
  induction j generalizing z with
  | zero => intro i;rw [Nat.mul_zero,Nat.add_zero,Int.pow_zero];exact Int.one_dvd _
  | succ j ih =>
    obtain ⟨w,l,f⟩ := a.divide (Nat.pow_pos (by omega)) h
    have e : jump264 1 (phase265 z n t)=fun i => (↑D:Int)^2*phase265 w n t i := by
      funext i
      have b := f (n+t*i)
      rw [jump264,Int.natCast_pow] at b
      rw [jump264,phase265,phase265,Nat.mul_succ,←Nat.add_assoc]
      exact b
    intro i
    rw [diff264,←diff264.step,e,diff264.scale265,Nat.mul_succ,
      show 0+(2*j+2)=2+(0+2*j) by omega,Int.pow_add]
    exact Int.mul_dvd_mul (Int.dvd_refl _) (ih l i)

theorem law265.uniform (v : c 0≠0) (e : c p≠0) :
    ∃ D≥2, ∃ t>0, ∀ z, law265 c p z → ∀ n, tight264 D 0 (phase265 z n t) := by
  obtain ⟨D,h,a,b⟩ := cop265 v e
  have k := shared265.build (Nat.pow_pos (by omega : 0<D) (n:=2)) a b
  exact ⟨D,h,_,common265.pos _,fun _ l => k.tight h l⟩

end Collatz

namespace Collatz

variable {c u v : Nat → Int} {p : Nat}

theorem law265.now266 (h : law265 c p u) (g : law265 c p v)
    (a : c 0≠0) (e : c p≠0) (b : ∀ n, u n=0 ↔ v n≠0) :
    ∃ t>0, ∀ n, u n=0 ↔ u (n+t)=0 := by
  obtain ⟨D,d,t,w,f⟩ := law265.uniform a e
  refine ⟨t,w,?_⟩
  intro n
  have k : ∀ i, phase265 u n t i*phase265 v n t i=0 := by
    intro i
    apply Int.mul_eq_zero.mpr
    by_cases l : phase265 v n t i=0
    · exact Or.inr l
    exact Or.inl ((b _).mpr l)
  have l : ∀ z : Nat → Int, phase265 z n t 0=z n ∧ phase265 z n t 1=z (n+t) := by
    intro z
    simp [phase265]
  constructor
  · intro r
    have s := (b n).mp r
    have z := tight264.choose (f v g n) (f u h n) d
      (by rw [(l v).1];exact s) (fun i => by rw [Int.mul_comm];exact k i) 1
    rwa [(l u).2] at z
  intro r
  apply Classical.byContradiction
  intro z
  have s := tight264.choose (f u h n) (f v g n) d (by rw [(l u).1];exact z) k 1
  rw [(l v).2] at s
  exact (b _).mp r s

theorem law265.drop266 (h : law265 c (p+1) u) (b : c 0=0) :
    law265 (fun i => c (i+1)) p (fun i => u (i+1)) := by
  intro n
  have f := h n
  rw [act242.front259,b,Int.zero_mul,Int.add_zero] at f
  rw [act242.shift]
  exact f

theorem law265.late266 (h : law265 c p u) (g : law265 c p v)
    (e : c p≠0) (b : ∀ n, u n=0 ↔ v n≠0) :
    ∃ t>0, ∀ n≥p, u n=0 ↔ u (n+t)=0 := by
  induction p generalizing c u v with
  | zero =>
    obtain ⟨t,l,k⟩ := h.now266 g e e b
    exact ⟨t,l,fun n _ => k n⟩
  | succ p ih =>
    by_cases w : c 0=0
    · obtain ⟨t,l,k⟩ := ih (h.drop266 w) (g.drop266 w) e (fun n => b (n+1))
      refine ⟨t,l,?_⟩
      intro n a
      have z := k (n-1) (by omega)
      rwa [show n-1+1=n by omega,show n-1+t+1=n+t by omega] at z
    obtain ⟨t,l,k⟩ := h.now266 g w e b
    exact ⟨t,l,fun n _ => k n⟩

end Collatz

namespace Collatz

def test266 (z : Nat → Int) (a b : Int) (n : Nat) :=
  (z (n+1)+a*z n)+b*2^n

variable {c z : Nat → Int} {y : Nat → Nat} {p : Nat}

theorem law265.test266 (h : law265 c p z) (a b : Int) :
    law265 (next245 c p 2) (p+1) (Collatz.test266 z a b) := by
  intro n
  have f : rec260 c p (n+p+2) (fun i => z (i+1)+a*z i) := by
    intro i _
    have w := act242.linear c p 1 1 1 a z z 1 i
    rw [h,h] at w
    simp only [Int.one_mul,Int.mul_zero,Int.add_zero] at w
    exact w
  exact f.addPower b 0 n (by omega)

theorem split262.test266 (h : split262 y) (n : Nat) :
    test266 (asInt260 y) (-1) 0 n=0 ↔ test266 (asInt260 y) (-3) (-1) n≠0 := by
  have t : 0<(2:Int)^n := Int.pow_pos (by decide)
  unfold Collatz.test266 asInt260
  rcases h n with e|e
  · rw [e]
    omega
  rw [e,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  change (3*(↑(y n):Int)+2^n+ -1*↑(y n))+0*2^n=0 ↔
    (3*(↑(y n):Int)+2^n+ -3*↑(y n))+ -1*2^n≠0
  omega

theorem split262.period266 (h : split262 y) (g : law265 c p (asInt260 y)) (e : c p≠0) :
    ∃ t>0, ∀ n≥p+1, y (n+1)=y n ↔ y (n+t+1)=y (n+t) := by
  have w : next245 c p 2 (p+1)≠0 := by
    rw [next245,ite_eq_right (by omega)]
    exact e
  obtain ⟨t,a,f⟩ := law265.late266 (g.test266 (-1) 0) (g.test266 (-3) (-1)) w h.test266
  refine ⟨t,a,?_⟩
  intro n l
  have b := f n l
  unfold Collatz.test266 asInt260 at b
  omega

end Collatz

namespace Collatz

def gap266 (y : Nat → Nat) (t n : Nat) : Int :=
  asInt260 y (n+t)-2^t*asInt260 y n

variable {c : Nat → Int} {y : Nat → Nat} {p t L : Nat}

end Collatz

namespace Collatz

def poly267 (c : Nat → Int) (x : Int) : Nat → Int
  | 0 => c 0
  | n+1 => c (n+1)+x*poly267 c x n

variable {a b : Int} {c d : Nat → Int} {p : Nat}

theorem poly267.eval (c : Nat → Int) (x : Int) (p : Nat) :
    act242 c p 1 1 (fun j => x^(p-j)) 0=poly267 c x p := by
  induction p with
  | zero => simp only [poly267,act242,form242,Nat.sub_zero,Int.pow_zero,Int.mul_one]
  | succ p ih =>
    have t : ∀ i≥0, i<p+1 → x^(p+1-i)=x*x^(p-i) := by
      intro i _ u
      rw [show p+1-i=p-i+1 by omega,Int.pow_succ']
    rw [act242.end259,poly267,Nat.zero_add,Nat.sub_self,Int.pow_zero,Int.mul_one,
      act242.same250 (f:=fun j => x^(p+1-j)) (g:=fun j => x*x^(p-j)) t
        (Nat.le_refl 0) (by omega),act242.mul246,ih]

theorem poly267.unique (h : ∀ x : Int, x>0 → a*poly267 c x p=b*poly267 d x p) :
    ∀ i≤p, a*c i=b*d i := by
  induction p with
  | zero =>
    intro i t
    rw [show i=0 by omega]
    exact h 1 (by decide)
  | succ p ih =>
    have k : ∀ x : Int, x>0 → a*c (p+1)-b*d (p+1)=
        x*(b*poly267 d x p-a*poly267 c x p) := by
      intro x w
      have g := h x w
      rw [poly267,poly267] at g
      grind
    have z : a*c (p+1)=b*d (p+1) := by
      let u := a*c (p+1)-b*d (p+1)
      have v : (↑(u.natAbs+1):Int) ∣ u := ⟨_,k _ (by omega)⟩
      have f := Int.natAbs_dvd_natAbs.mpr v
      rw [Int.natAbs_natCast] at f
      have w : u=0 := by
        apply Classical.byContradiction
        intro q
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr q) f
        omega
      exact Int.sub_eq_zero.mp w
    intro i t
    by_cases q : i=p+1
    · rw [q,z]
    apply ih _ i (by omega)
    intro x w
    have g := k x w
    rw [z,Int.sub_self] at g
    exact (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp g.symm).resolve_left (by omega))).symm

end Collatz

namespace Collatz

def prev267 (d : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => d i

def mix267 (p : Nat) (c d : Nat → Int) (i : Nat) :=
  prev267 c i - (if i≤p then d i else 0)

theorem poly267.sub (c d : Nat → Int) (x : Int) (p : Nat) :
    poly267 (fun i => c i-d i) x p=poly267 c x p-poly267 d x p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [poly267,poly267,poly267,ih];grind

theorem poly267.prev (c : Nat → Int) (x : Int) (p : Nat) :
    poly267 (prev267 c) x (p+1)=poly267 c x p := by
  induction p with
  | zero => simp [poly267,prev267]
  | succ p ih => rw [poly267,prev267,ih,poly267]

theorem poly267.pad (d : Nat → Int) (x : Int) (p : Nat) :
    poly267 (fun i => if i≤p then d i else 0) x p=poly267 d x p := by
  suffices ∀ q≤p, poly267 (fun i => if i≤p then d i else 0) x q=poly267 d x q from
    this p (Nat.le_refl _)
  intro q v
  induction q with
  | zero => rw [poly267,poly267,ite_eq_left (by omega)]
  | succ q ih => rw [poly267,poly267,ite_eq_left v,ih (by omega)]

theorem poly267.mix (c d : Nat → Int) (x : Int) (p : Nat) :
    poly267 (mix267 p c d) x (p+1)=poly267 c x p-x*poly267 d x p := by
  unfold mix267
  rw [poly267.sub,poly267.prev,poly267,ite_eq_right (by omega),Int.zero_add,poly267.pad]

theorem mix267.bound {c d : Nat → Int} {p U : Nat} {A : Int}
    (h : ∀ i≤p, A ∣ c i ∧ (c i).natAbs≤U)
    (g : ∀ i≤p, A ∣ d i ∧ (d i).natAbs≤U) :
    ∀ i≤p+1, A ∣ mix267 p c d i ∧ (mix267 p c d i).natAbs≤2*U := by
  intro i t
  have b : A ∣ prev267 c i ∧ (prev267 c i).natAbs≤U := by
    cases i with
    | zero => exact ⟨Int.dvd_zero _,Nat.zero_le _⟩
    | succ i => exact h i (by omega)
  have s : A ∣ (if i≤p then d i else 0) ∧ (if i≤p then d i else 0).natAbs≤U := by
    split
    · exact g _ (by omega)
    exact ⟨Int.dvd_zero _,Nat.zero_le _⟩
  exact ⟨Int.dvd_sub b.1 s.1,by unfold mix267;omega⟩

end Collatz

namespace Collatz

def row267 (w : Nat → Int) (i j : Nat) := w (i+j)

def col267 (w : Nat → Int) (x : Int) (i j : Nat) := w (i+j)-x*w (i+1+j)

variable {w : Nat → Int} {r : List Nat} {U : Nat} {A : Int}

theorem expand267 (u l : List Nat)
    (h : ∀ v : List Nat, v.length=u.length+l.length →
      A ∣ det231 (row267 w) v r ∧ (det231 (row267 w) v r).natAbs≤U) :
    ∃ c : Nat → Int, (∀ i≤l.length, A ∣ c i ∧ (c i).natAbs≤2^l.length*U) ∧
    ∀ x : Int, poly267 c x l.length=
      frame231 (u.map (row267 w)++l.map (col267 w x)) r := by
  induction l generalizing u with
  | nil =>
    have f := h u (by simp)
    refine ⟨fun _ => det231 (row267 w) u r,fun _ _ => ?_,?_⟩
    · simpa using f
    intro x
    simp only [List.length_nil,poly267,List.map_nil,List.append_nil,frame231,det231.map]
  | cons a l ih =>
    obtain ⟨c,b,s⟩ := ih (u++[a]) (fun v t => h v (by simp at t ⊢;omega))
    obtain ⟨d,g,t⟩ := ih (u++[a+1]) (fun v q => h v (by simp at q ⊢;omega))
    refine ⟨mix267 l.length c d,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      exact mix267.bound b g
    intro x
    rw [List.length_cons,poly267.mix,s,t]
    have e := det231.lin (fun f : Nat → Int => f) (col267 w x a) (row267 w a)
      (row267 w (a+1)) 1 (-x) (by intro j;unfold col267 row267;grind)
      (u.map (row267 w)) (l.map (col267 w x)) r
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,frame231]
    rw [e,Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg]

theorem expanded267 (l : List Nat)
    (h : ∀ v : List Nat, v.length=l.length →
      A ∣ det231 (row267 w) v r ∧ (det231 (row267 w) v r).natAbs≤U) :
    ∃ c : Nat → Int, (∀ i≤l.length, A ∣ c i ∧ (c i).natAbs≤2^l.length*U) ∧
    ∀ x : Int, poly267 c x l.length=det231 (col267 w x) l r := by
  obtain ⟨c,b,s⟩ := expand267 [] l (w:=w) (r:=r) (A:=A) (U:=U)
    (fun v t => h v (by simpa using t))
  refine ⟨c,b,fun x => ?_⟩
  rw [s,frame231,List.map_nil,List.nil_append,det231.map]

end Collatz

namespace Collatz

def tail267 (u : List (Nat → Int)) (l : List Nat) (z : Nat → Int) :=
  frame231 (u++[z]) l

variable {u : List (Nat → Int)} {l : List Nat} {x : Int} {w c : Nat → Int} {r : Nat}

theorem tail267.lin (u : List (Nat → Int)) (l : List Nat) (a b : Int) (z v : Nat → Int) :
    tail267 u l (fun i => a*z i+b*v i)=a*tail267 u l z+b*tail267 u l v :=
  det231.lin (fun f : Nat → Int => f) _ z v a b (by intro i;rfl) u [] l

theorem tail267.zero (u : List (Nat → Int)) (l : List Nat) :
    tail267 u l (fun _ => 0)=0 := by
  simpa only [Int.zero_mul,Int.add_zero] using tail267.lin u l 0 0 (fun _ => 0) (fun _ => 0)

theorem tail267.dup {z : Nat → Int} (a : z∈u) (l : List Nat) : tail267 u l z=0 := by
  obtain ⟨v,q,rfl⟩ := List.append_of_mem a
  unfold tail267 frame231
  rw [List.append_assoc,List.cons_append]
  exact det231.dup _ _ _ _ _ _

theorem tail267.diff (u : List (Nat → Int)) (l : List Nat) (w : Nat → Int) (x : Int) (j : Nat) :
    tail267 u l (col267 w x j)=tail267 u l (row267 w j)-x*tail267 u l (row267 w (j+1)) := by
  have h := tail267.lin u l 1 (-x) (row267 w j) (row267 w (j+1))
  unfold col267
  unfold row267 at h ⊢
  simpa only [Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg] using h

theorem tail267.act (u : List (Nat → Int)) (l : List Nat) (w c : Nat → Int) (r : Nat) :
    tail267 u l (act242 c r 1 1 w)=act242 c r 1 1 (fun i => tail267 u l (row267 w i)) 0 := by
  induction r with
  | zero =>
    have z := tail267.lin u l (c 0) 0 w w
    change tail267 u l (fun n => c 0*w n)=c 0*tail267 u l (row267 w 0)
    rw [show row267 w 0=w by funext i;rw [row267,Nat.zero_add]]
    simpa only [Int.zero_mul,Int.add_zero] using z
  | succ r ih =>
    have f : act242 c (r+1) 1 1 w=fun n =>
        c (r+1)*row267 w (r+1) n+1*act242 c r 1 1 w n := by
      funext n
      rw [act242.end259,row267,Nat.add_comm n,Int.one_mul]
    rw [f,tail267.lin,ih,act242.end259,Int.one_mul,Nat.zero_add]

theorem tail267.recur (h : ∀ n, act242 c (r+1) 1 1 w n=0)
    (q : ∀ j<r, col267 w x j∈u) (l : List Nat) :
    c (r+1)*tail267 u l (col267 w x r)=poly267 c x (r+1)*tail267 u l (row267 w r) := by
  let F := fun j => tail267 u l (row267 w j)
  have e : ∀ i≤r, F i=F r*x^(r-i) := by
    suffices ∀ k≤r, F (r-k)=F r*x^k from
      fun i v => by simpa only [Nat.sub_sub_self v] using this (r-i) (by omega)
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      have a := tail267.dup (q (r-(k+1)) (by omega)) l
      rw [tail267.diff,show r-(k+1)+1=r-k by omega] at a
      change F (r-(k+1))-x*F (r-k)=0 at a
      rw [Int.sub_eq_zero.mp a]
      change x*F (r-k)=_
      rw [ih (by omega),Int.pow_succ]
      ac_rfl
  have g : act242 c (r+1) 1 1 F 0=0 := by
    unfold F
    rw [←tail267.act,show act242 c (r+1) 1 1 w=(fun _ => 0) by exact funext h,tail267.zero]
  have d : act242 c r 1 1 F 0=F r*poly267 c x r := by
    rw [act242.same250 (g:=fun i => F r*x^(r-i)) (L:=0) (R:=r+1)
      (fun i _ b => e i (by omega)) (by omega) (by omega),act242.mul246,poly267.eval]
  rw [act242.end259,Nat.zero_add,d] at g
  rw [tail267.diff,poly267]
  change c (r+1)*(F r-x*F (r+1))=_*F r
  grind

end Collatz

namespace Collatz

variable {w c : Nat → Int} {x : Int} {p U : Nat} {A : Int}

theorem roll267 (w : Nat → Int) (x : Int) (p : Nat) (l : List Nat) (z : List (Nat → Int)) :
    frame231 ((List.range p).map (col267 w x)++row267 w p::z) l =
    frame231 ((List.range p).map (row267 w)++row267 w p::z) l := by
  induction p generalizing z with
  | zero => rfl
  | succ p ih =>
    let a := (List.range p).map (col267 w x)
    have e := det231.lin (fun f : Nat → Int => f) (col267 w x p) (row267 w p)
      (row267 w (p+1)) 1 (-x) (by intro j;unfold col267 row267;grind)
      a (row267 w (p+1)::z) l
    have b := det231.dup (fun f : Nat → Int => f) (row267 w (p+1)) a [] z l
    rw [List.nil_append] at b
    rw [b,Int.mul_zero,Int.one_mul,Int.add_zero] at e
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append]
    exact Eq.trans e (ih (row267 w (p+1)::z))

theorem move267 (h : ∀ n, act242 c (p+1) 1 1 w n=0) (x : Int) (l : List Nat) :
    c (p+1)*det231 (col267 w x) l (List.range (p+1))=
      poly267 c x (p+1)*det231 (row267 w) l (List.range (p+1)) := by
  have a : (fun i j => row267 w j i)=row267 w := by
    funext i j
    rw [row267,row267,Nat.add_comm]
  have b : (fun i j => col267 w x j i)=col267 w x := by
    funext i j
    rw [col267,col267,Nat.add_comm j i,show j+1+i=i+1+j by omega]
  have y := tail267.recur (u:=(List.range p).map (col267 w x)) h
    (fun j f => List.mem_map.mpr ⟨j,List.mem_range.mpr f,rfl⟩) l
  unfold tail267 at y
  rw [roll267 w x p l []] at y
  rw [det231.transpose,det231.transpose (row267 w),a,b]
  rw [←det231.map (col267 w x) (fun f : Nat → Int => f),
      ←det231.map (row267 w) (fun f : Nat → Int => f)]
  rw [List.range_succ,List.map_append,List.map_append]
  exact y

theorem weight267 (h : ∀ n, act242 c (p+1) 1 1 w n=0)
    (q : ∀ l : List Nat, l.length=p+1 → A ∣ det231 (row267 w) l (List.range (p+1)) ∧
      (det231 (row267 w) l (List.range (p+1))).natAbs≤U)
    (l : List Nat) (s : l.length=p+1) (i : Nat) (t : i≤p+1) :
    ∃ b : Int, A ∣ b ∧ b.natAbs≤2^(p+1)*U ∧
      c (p+1)*b=det231 (row267 w) l (List.range (p+1))*c i := by
  obtain ⟨d,e,f⟩ := expanded267 (w:=w) (r:=List.range (p+1)) (U:=U) (A:=A)
    l (fun v a => q v (a.trans s))
  rw [s] at e f
  refine ⟨d i,(e i t).1,(e i t).2,?_⟩
  apply poly267.unique _ i t
  intro x _
  rw [f,move267 h,Int.mul_comm]

end Collatz

namespace Collatz

theorem pick231.last268 (w : Nat → Int) (f : List Nat → Int) (l : List Nat) (b : Nat) :
    pick231 w f (l++[b])=
      pick231 w (fun s => f (s++[b])) l + (-1)^l.length*f l*w b := by
  induction l generalizing f with
  | nil => simp [pick231, Int.mul_comm]
  | cons a l ih =>
    rw [List.cons_append,pick231,pick231,ih,List.length_cons,Int.pow_succ]
    grind

theorem cofactor268 (r : Nat) (f : List Nat → Int) :
    ∃ c : Nat → Int, c r=(-1)^r*f (List.range r) ∧
      ∀ w n, act242 c r 1 1 w n=pick231 (row267 w n) f (List.range (r+1)) := by
  induction r generalizing f with
  | zero =>
    refine ⟨fun _ => f [],by simp,?_⟩
    intro w n
    simp [act242,form242,List.range_succ,pick231,row267,Int.mul_comm]
  | succ r ih =>
    obtain ⟨d,_,h⟩ := ih (fun s => f (s++[r+1]))
    let c := fun i => if i≤r then d i else (-1 : Int)^(r+1)*f (List.range (r+1))
    refine ⟨c,by simp [c,show ¬ r+1≤r by omega],?_⟩
    intro w n
    have a : ∀ i≤r, c i=d i := fun i b => ite_eq_left b
    have e := h w n
    unfold act242 at e ⊢
    rw [List.range_succ,pick231.last268,List.length_range,form242,
      form242.agree w n a,e,Int.one_pow,Int.mul_one,Int.one_mul]
    simp only [c,show ¬ r+1≤r by omega,ite_false,row267]
    exact Int.add_comm _ _

def minor268 (w : Nat → Int) (r : Nat) (l : List Nat) :=
  det231 (row267 w) l (List.range r)

def pivot268 (w : Nat → Int) (r : Nat) :=
  ∃ l : List Nat, l.length=r ∧ minor268 w r l≠0

theorem lower268 {w : Nat → Int} {p : Nat} (e : ¬pivot268 w p) :
    ∃ r, r<p ∧ pivot268 w r ∧ ¬pivot268 w (r+1) := by
  induction p with
  | zero => exact (e ⟨[],rfl,by change (1 : Int)≠0; decide⟩).elim
  | succ p ih =>
    by_cases h : pivot268 w p
    · exact ⟨p,Nat.lt_succ_self _,h,e⟩
    obtain ⟨r,a,b,d⟩ := ih h
    exact ⟨r,by omega,b,d⟩

theorem choose268 {w c : Nat → Int} {p : Nat} (e : c p≠0)
    (h : ∀ n, act242 c p 1 1 w n=0) :
    ∃ r≤p, pivot268 w r ∧ ∃ d : Nat → Int, d r≠0 ∧ ∀ n, act242 d r 1 1 w n=0 := by
  by_cases b : pivot268 w p
  · exact ⟨p,Nat.le_refl _,b,c,e,h⟩
  obtain ⟨r,a,⟨l,s,v⟩,z⟩ := lower268 b
  obtain ⟨d,q,u⟩ := cofactor268 r (det231 (row267 w) l)
  refine ⟨r,by omega,⟨l,s,v⟩,d,?_,?_⟩
  · rw [q]
    exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) v
  · intro n
    rw [u]
    exact Classical.byContradiction fun m => z ⟨n::l,by simp [s],m⟩

end Collatz

namespace Collatz

theorem pick231.bound268 {w : Nat → Int} {W U : Nat} (a : ∀ i, (w i).natAbs≤W)
    (l : List Nat) (f : List Nat → Int)
    (b : ∀ t : List Nat, t.length+1=l.length → (f t).natAbs≤U) :
    (pick231 w f l).natAbs≤l.length*(W*U) := by
  induction l generalizing f with
  | nil => simp [pick231]
  | cons i l ih =>
    rw [pick231,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    apply Nat.add_le_add
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (a i) (b l rfl)
    · exact ih _ (fun t v => b (i::t) (by simp only [List.length_cons];omega))

theorem det231.bound268 {w : Nat → Int} {W : Nat} (a : ∀ i, (w i).natAbs≤W)
    (r : Nat) : ∃ U, ∀ l t : List Nat, l.length=r → t.length=r →
      (det231 (row267 w) l t).natAbs≤U := by
  induction r with
  | zero =>
    refine ⟨1,?_⟩
    intro l t e h
    simp [List.eq_nil_of_length_eq_zero e,List.eq_nil_of_length_eq_zero h,det231]
  | succ r ih =>
    obtain ⟨U,b⟩ := ih
    refine ⟨(r+1)*(W*U),?_⟩
    intro l t e h
    cases l with
    | nil => simp at e
    | cons i l =>
      rw [det231,←h]
      exact pick231.bound268 (w:=row267 w i) (fun j => a (i+j)) _ _
        (fun v c => b l v (by simpa using e) (by omega))

variable {w : Nat → Int} {r W : Nat}

theorem max268 (a : ∀ i, (w i).natAbs≤W) (b : pivot268 w r) :
    ∃ l : List Nat, l.length=r ∧ minor268 w r l≠0 ∧
      ∀ v : List Nat, v.length=r → (minor268 w r v).natAbs≤(minor268 w r l).natAbs := by
  obtain ⟨U,h⟩ := det231.bound268 a r
  have e : ∀ v : List Nat, v.length=r → (minor268 w r v).natAbs≤U :=
    fun v s => h v _ s (List.length_range (n:=r))
  clear h
  induction U with
  | zero =>
    obtain ⟨l,s,t⟩ := b
    have z := e l s
    omega
  | succ U ih =>
    by_cases c : ∃ l : List Nat, l.length=r ∧ (minor268 w r l).natAbs=U+1
    · obtain ⟨l,s,t⟩ := c
      exact ⟨l,s,by omega,fun v k => t.symm ▸ e v k⟩
    apply ih
    intro l s
    have k := e l s
    have m : (minor268 w r l).natAbs≠U+1 := fun q => c ⟨l,s,q⟩
    omega

end Collatz

namespace Collatz

theorem clear268 {a e : Nat} {D : List Nat → Int} {r : Nat}
    (h : 0<a) (w : ∃ l : List Nat, l.length=r ∧ D l≠0)
    (s : ∀ A : Nat, (∀ l : List Nat, l.length=r → A ∣ (D l).natAbs) →
      ∀ l : List Nat, l.length=r → ∃ u : Nat, A ∣ u ∧ a*u=(D l).natAbs*e) :
    a ∣ e := by
  let g := a.gcd e
  let B := a/g
  let C := e/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left e h
  have ha : g*B=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a e)
  have he : g*C=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right a e)
  have co : B.Coprime C := Nat.coprime_div_gcd_div_gcd hg
  have main : ∀ k : Nat, ∀ l : List Nat, l.length=r → B^k ∣ (D l).natAbs := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro l hl
      obtain ⟨u,v,m⟩ := s _ ih l hl
      have t : B*u=(D l).natAbs*C := by
        apply Nat.eq_of_mul_eq_mul_left hg
        rw [←Nat.mul_assoc,ha,Nat.mul_left_comm g,he,m]
      apply (co.pow_left (k+1)).dvd_of_dvd_mul_right
      rw [←t,Nat.pow_succ,Nat.mul_comm (B^k)]
      exact Nat.mul_dvd_mul_left _ v
  obtain ⟨l,v,d⟩ := w
  have y := Nat.le_of_dvd (show 0<(D l).natAbs by omega) (main (D l).natAbs l v)
  have u : B≤1 := Nat.le_of_not_gt fun k => (Nat.not_lt_of_ge y) (Nat.lt_pow_self k)
  have hb : B≠0 := by intro q; rw [q,Nat.mul_zero] at ha;omega
  have hb1 : B=1 := Nat.le_antisymm u (Nat.pos_of_ne_zero hb)
  rw [hb1,Nat.mul_one] at ha
  exact ⟨C,by rw [←ha,he]⟩

theorem divide268 {w c : Nat → Int} {U p : Nat} (e : c (p+1)≠0)
    (h : ∀ n, act242 c (p+1) 1 1 w n=0) (v : pivot268 w (p+1))
    (q : ∀ l : List Nat, l.length=p+1 → (minor268 w (p+1) l).natAbs≤U)
    {i : Nat} (t : i≤p+1) : c (p+1) ∣ c i := by
  apply Int.natAbs_dvd_natAbs.mp
  apply clear268 (D:=minor268 w (p+1)) (by omega) v
  intro A u l a
  have y : ∀ j : List Nat, j.length=p+1 → (A : Int) ∣ minor268 w (p+1) j := by
    intro j m
    apply Int.natAbs_dvd_natAbs.mp
    exact u j m
  obtain ⟨b,f,_,z⟩ := weight267 (U:=U) (A:=A) h (fun j m => ⟨y j m,q j m⟩) l a i t
  refine ⟨b.natAbs,Int.natAbs_dvd_natAbs.mpr f,?_⟩
  rw [←Int.natAbs_mul,←Int.natAbs_mul,z]
  rfl

end Collatz

namespace Collatz

theorem reduce268 {w c : Nat → Int} {p : Nat} {a : Int} (e : a≠0)
    (h : ∀ n, act242 c p 1 1 w n=0) (v : ∀ i≤p, a ∣ c i) :
    ∀ n, act242 (fun i => c i/a) p 1 1 w n=0 := by
  intro n
  have m : ∀ r≤p, a*form242 (fun i => c i/a) 1 1 w n r=form242 c 1 1 w n r := by
    intro r
    induction r with
    | zero =>
      intro b
      rw [form242,form242,←Int.mul_assoc,Int.mul_ediv_cancel' (v _ b)]
    | succ r ih =>
      intro b
      rw [form242,form242,Int.one_mul,Int.one_mul,Int.mul_add,ih (by omega),
        ←Int.mul_assoc,←Int.mul_assoc,Int.mul_ediv_cancel' (v _ b)]
  apply Int.eq_of_mul_eq_mul_left e
  rw [Int.mul_zero,act242,m _ (Nat.le_refl _)]
  exact h n

theorem monic268 {w c : Nat → Int} {p W : Nat} (a : ∀ i, (w i).natAbs≤W)
    (e : c p≠0) (h : ∀ n, act242 c p 1 1 w n=0) :
    ∃ r≤p, ∃ d : Nat → Int, d r=1 ∧ (∀ i≤r, (d i).natAbs≤2^r) ∧
      ∀ n, act242 d r 1 1 w n=0 := by
  obtain ⟨r,u,b,f,k,g⟩ := choose268 e h
  refine ⟨r,u,fun i => f i/f r,Int.ediv_self k,?_⟩
  cases r with
  | zero =>
    exact ⟨fun i t => by simp only [Nat.eq_zero_of_le_zero t,Int.ediv_self k];decide,
      reduce268 k g (fun i t => by rw [Nat.eq_zero_of_le_zero t];exact Int.dvd_refl _)⟩
  | succ r =>
    obtain ⟨l,m,z,q⟩ := max268 a b
    have v : ∀ i≤r+1, f (r+1) ∣ f i := fun _ t => divide268 k g b q t
    refine ⟨?_,reduce268 k g v⟩
    intro i t
    let D := minor268 w (r+1) l
    obtain ⟨y,_,j,o⟩ := weight267 (U:=D.natAbs) (A:=1) g
      (fun x s => ⟨Int.one_dvd _,q x s⟩) l m i t
    have eq : y=(f i/f (r+1))*D := by
      apply Int.eq_of_mul_eq_mul_left k
      rw [o,←Int.mul_assoc,Int.mul_ediv_cancel' (v i t),Int.mul_comm]
      rfl
    rw [eq,Int.natAbs_mul] at j
    exact Nat.le_of_mul_le_mul_right j (show 0<D.natAbs from Int.natAbs_pos.mpr z)

end Collatz

namespace Collatz

def part269 (z : Nat → Int) (t g n : Nat) := z (n+t)-3^g*z n

variable {c z : Nat → Int} {p t L g : Nat} {y : Nat → Nat}

theorem split262.match269 (h : split262 y)
    (b : ∀ n≥L, y (n+1)=y n ↔ y (n+t+1)=y (n+t)) (n : Nat) (a : L≤n) :
    Collatz.gap266 y t (n+1)=(if y (n+1)=y n then 1 else 3)*Collatz.gap266 y t n := by
  unfold Collatz.gap266 asInt260
  rw [Nat.add_right_comm n 1 t]
  by_cases l : y (n+1)=y n
  · rw [ite_eq_left l,l,(b n a).mp l,Int.one_mul]
  have f := (h (n+t)).resolve_left (fun e => l ((b n a).mpr e))
  rw [ite_eq_right l,(h n).resolve_left l,f,Int.natCast_add,Int.natCast_add,Int.natCast_mul,
    Int.natCast_mul,Int.natCast_pow,Int.natCast_pow]
  change (3*(↑(y (n+t)):Int)+2^(n+t))-2^t*(3*↑(y n)+2^n)=_
  rw [Int.pow_add]
  grind

theorem split262.block269 (h : split262 y)
    (b : ∀ n≥L, y (n+1)=y n ↔ y (n+t+1)=y (n+t)) :
    ∃ g : Nat, ∀ n≥L, Collatz.gap266 y t (n+t)=3^g*Collatz.gap266 y t n := by
  have a : ∀ k : Nat, ∃ j : Nat, Collatz.gap266 y t (L+k)=3^j*Collatz.gap266 y t L := by
    intro k
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨j,f⟩ := ih
      rw [←Nat.add_assoc,h.match269 b _ (by omega),f]
      split
      · exact ⟨j,by rw [Int.one_mul]⟩
      · exact ⟨j+1,by rw [Int.pow_succ]; ac_rfl⟩
  obtain ⟨j,u⟩ := a t
  refine ⟨j,?_⟩
  intro n v
  induction n with
  | zero => rw [show 0=L by omega];exact u
  | succ n ih =>
    by_cases y0 : n+1=L
    · rw [y0];exact u
    have vn : L≤n := by omega
    rw [Nat.add_right_comm n 1 t,h.match269 b (n+t) (by omega),h.match269 b n vn,ih vn]
    simp only [←b n vn]
    exact Int.mul_left_comm _ _ _

theorem split262.part269 (h : split262 y) (a : law265 c p (asInt260 y)) (e : c p≠0) :
    ∃ t>0, ∃ g : Nat, ∀ n≥p+1, Collatz.part269 (asInt260 y) t g (n+t)=
      2^t*Collatz.part269 (asInt260 y) t g n := by
  obtain ⟨t,v,b⟩ := h.period266 a e
  obtain ⟨j,u⟩ := h.block269 b
  refine ⟨t,v,j,?_⟩
  intro n l
  have d := u n l
  unfold Collatz.gap266 at d
  unfold Collatz.part269
  grind

theorem law265.part269 (h : law265 c p z) (t g : Nat) :
    law265 c p (Collatz.part269 z t g) := by
  intro n
  have a := act242.linear c p 1 1 1 (-(3:Int)^g) z z t n
  rw [h,h] at a
  unfold Collatz.part269
  simpa only [Int.one_mul,Int.neg_mul,Int.mul_zero,Int.add_zero,Int.sub_eq_add_neg] using a

end Collatz

namespace Collatz

variable {z : Nat → Int} {t : Nat}

theorem wheel269 (v : 0<t) (h : ∀ n, z (n+t)=2^t*z n) :
    ∃ w : Nat → Int, (∃ U, ∀ i, (w i).natAbs≤U) ∧
      ∀ i, 2^i*w i=2^t*z i := by
  let a := fun j => (2:Int)^(t-j)*z j
  let w := fun i => a (i%t)
  have m : ∀ j, ∃ U, ∀ i<j, (a i).natAbs≤U := by
    intro j
    induction j with
    | zero => exact ⟨0,fun i k => by omega⟩
    | succ j ih =>
      obtain ⟨U,b⟩ := ih
      refine ⟨U+(a j).natAbs,?_⟩
      intro i l
      by_cases f : i=j
      · rw [f];omega
      have := b i (by omega)
      omega
  obtain ⟨U,b⟩ := m t
  refine ⟨w,⟨U,fun i => b _ (Nat.mod_lt _ v)⟩,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases r : i<t
    · unfold w a
      rw [Nat.mod_eq_of_lt r,←Int.mul_assoc,←Int.pow_add,Nat.add_sub_of_le (by omega)]
    let j := i-t
    have s : i=j+t := by unfold j;omega
    have u : w (j+t)=w j := by simp only [w,Nat.add_mod_right]
    have o := ih j (by omega)
    rw [s,h,u,Int.pow_add,Int.mul_comm ((2:Int)^j),Int.mul_assoc,o]

theorem act242.twist269 {w c d : Nat → Int} {p : Nat} {u v s : Int}
    (a : ∀ i, u^i*w i=v*z i)
    (b : ∀ i≤p, d i*s=c i*u^i) (n : Nat) :
    u^n*s*act242 d p 1 1 w n=v*act242 c p 1 1 z n := by
  have term : ∀ i≤p, u^n*s*(d i*w (n+i))=v*(c i*z (n+i)) := by
    intro i l
    calc
      _ = c i*(u^(n+i)*w (n+i)) := by
        rw [Int.pow_add]
        have h := b i l
        grind
      _ = _ := by rw [a,Int.mul_left_comm]
  induction p with
  | zero => simpa only [Nat.add_zero,act242,form242] using term 0 (Nat.le_refl _)
  | succ p ih =>
    rw [act242.end259,act242.end259,Int.mul_add,Int.mul_add,term _ (Nat.le_refl _),
      ih (fun i j => b i (by omega)) (fun i j => term i (by omega))]

end Collatz

namespace Collatz

variable {c z : Nat → Int} {t g r p L : Nat} {y : Nat → Nat}

theorem law265.small269 (h : law265 c p z) (e : c p≠0)
    (v : 0<t) (f : ∀ n, z (n+t)=2^t*z n) :
    ∃ r≤p, ∃ b : Nat → Int, b r=1 ∧ (∀ i≤r, (b i).natAbs≤2^r) ∧
      law265 (scaled262 b r) r z := by
  obtain ⟨w,⟨U,q⟩,a⟩ := wheel269 v f
  let d := fun i => c i*2^i
  have j : d p≠0 := Int.mul_ne_zero e (Int.pow_ne_zero (by decide))
  have k : law265 d p w := by
    intro n
    have m := act242.twist269 (p:=p) (c:=c) (d:=d) (s:=1) a
      (fun _ _ => Int.mul_one _) n
    rw [h n,Int.mul_zero,Int.mul_one] at m
    exact (Int.mul_eq_zero.mp m).resolve_left (Int.pow_ne_zero (by decide))
  obtain ⟨r,u,b,i,l,o⟩ := monic268 q j k
  refine ⟨r,u,b,i,l,?_⟩
  intro n
  have bq : ∀ i≤r, b i*(2:Int)^r=scaled262 b r i*2^i := by
    intro m b₀
    rw [scaled262,Int.mul_assoc,←Int.pow_add,Nat.sub_add_cancel b₀]
  have m := act242.twist269 a bq n
  rw [o,Int.mul_zero] at m
  exact (Int.mul_eq_zero.mp m.symm).resolve_left (Int.pow_ne_zero (by decide))

theorem act242.part269 (d z : Nat → Int) (r n t g : Nat) :
    act242 d r 1 1 (Collatz.part269 z t g) n=
      act242 d r 1 1 z (n+t)-3^g*act242 d r 1 1 z n := by
  have a := act242.linear d r 1 1 1 (-(3:Int)^g) z z t n
  unfold Collatz.part269
  simpa only [Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg] using a

theorem split262.cut269 (h : split262 y) (a : law265 c p (asInt260 y)) (e : c p≠0) :
    ∃ r≤p, ∃ b : Nat → Int, b r=1 ∧ (∀ i≤r, (b i).natAbs≤2^r) ∧
      ∃ t>0, ∃ g : Nat, ∀ n≥p+1,
        act242 (scaled262 b r) r 1 1 (asInt260 y) (n+t)=
          3^g*act242 (scaled262 b r) r 1 1 (asInt260 y) n := by
  obtain ⟨t,v,g,f⟩ := h.part269 a e
  let z := Collatz.part269 (asInt260 y) t g
  have w : law265 c p (fun i => z (i+(p+1))) := by
    intro n
    rw [act242.shift]
    exact a.part269 t g _
  have m : ∀ n, z (n+t+(p+1))=2^t*z (n+(p+1)) := by
    intro n
    rw [Nat.add_right_comm n t]
    exact f _ (by omega)
  obtain ⟨r,s,b,q,k,o⟩ := w.small269 e v m
  refine ⟨r,s,b,q,k,t,v,g,?_⟩
  intro n l
  have x := o (n-(p+1))
  rw [act242.shift,Nat.sub_add_cancel l] at x
  unfold z at x
  rw [act242.part269] at x
  exact Int.sub_eq_zero.mp x

end Collatz

namespace Collatz

variable {z d : Nat → Int} {y : Nat → Nat} {n g t M r L : Nat}

theorem odd270 (v : 0<t) (h : ∀ n≥L, z (n+t)=3^g*z n)
    (a : ∀ i≥M, 2^M ∣ (z i).natAbs) (b : L≤n) : 2^M ∣ (z n).natAbs := by
  have s : ∀ k i, L≤i → M≤i+k → 2^M ∣ (z i).natAbs := by
    intro k
    induction k with
    | zero => exact fun i _ e => a i e
    | succ k ih =>
      intro i l u
      have w := ih (i+t) (by omega) (by omega)
      rw [h i l,Int.natAbs_mul,Int.natAbs_pow] at w
      exact ((Nat.Coprime.pow_left M (by decide : Nat.Coprime 2 3)).pow_right g).dvd_of_dvd_mul_left w
  exact s M n b (by omega)

theorem split262.div270 (h : split262 y) (e : 2^M ∣ y M)
    (a : ∀ n≥L, act242 d r 1 1 (asInt260 y) (n+t)=3^g*act242 d r 1 1 (asInt260 y) n)
    (v : 0<t) (b : L≤n) : 2^M ∣ (act242 d r 1 1 (asInt260 y) n).natAbs := by
  apply odd270 v a _ b
  intro i l
  have w : ∀ j≤r, (↑(2^M : Nat) : Int) ∣ 1*asInt260 y (i+j) := by
    intro j _
    rw [Int.one_mul,asInt260,Int.ofNat_dvd]
    exact (h.tail (by omega : M≤i+j)).mp e
  have q := act242.div251 d w
  rw [Int.one_mul] at q
  exact Int.natAbs_dvd_natAbs.mpr q

end Collatz

namespace Collatz

variable {z d b : Nat → Int} {y : Nat → Nat} {n p K H x M r : Nat}

theorem act242.term270 (a : ∀ j≤r, (d j*z (n+j)).natAbs≤H) :
    (act242 d r 1 1 z n).natAbs≤(r+1)*H := by
  induction r with
  | zero => simpa [act242,form242] using a 0 (Nat.le_refl _)
  | succ r ih =>
    rw [act242.end259,Nat.succ_mul,Nat.add_comm ((r+1)*H) H]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (a _ (Nat.le_refl _))
      (ih (fun j v => a j (by omega))))

theorem rise262.size270 (a : x≤2^K) (i : Nat) : rise262 x i≤2^(K+2*i) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (run256 x i)
    (Nat.mul_le_mul_left _ a)))
  rw [←Nat.pow_add,←Nat.pow_add,show i+(i+K)=K+2*i by omega]
  exact Nat.le_refl _

theorem scaled262.size270 (a : x≤2^K) (u : r≤p) (v : n≤2*p)
    (e : ∀ j≤r, (b j).natAbs≤2^r) (f : ∀ i≤3*p, y i=rise262 x i) :
    (act242 (scaled262 b r) r 1 1 (asInt260 y) n).natAbs≤2^(K+8*p) := by
  apply Nat.le_trans (act242.term270 (H:=2^(K+7*p)) _)
  · have s : r+1≤2^p := Nat.le_trans (Nat.succ_le_succ u) Nat.lt_two_pow_self
    apply Nat.le_trans (Nat.mul_le_mul_right _ s)
    rw [←Nat.pow_add,show p+(K+7*p)=K+8*p by omega]
    exact Nat.le_refl _
  intro j l
  rw [scaled262,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,asInt260,Int.natAbs_natCast,
    f _ (by omega)]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (e j l))
    (rise262.size270 a (n+j)))
  change 2^r*2^(r-j)*2^(K+2*(n+j))≤_
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Collatz

namespace Collatz

variable {c : Nat → Int} {y : Nat → Nat} {p K x M : Nat}

theorem split262.vanish270 (h : split262 y) (a : law265 c p (asInt260 y)) (e : c p≠0)
    (u : x≤2^K) (v : K+8*p<M) (f : ∀ i≤M, y i=rise262 x i) :
    ∃ r≤p, ∃ b : Nat → Int, b r=1 ∧
      ∀ n≥p+1, act242 (scaled262 b r) r 1 1 (asInt260 y) n=0 := by
  obtain ⟨r,w,b,k,j,t,l,g,o⟩ := h.cut269 a e
  have m : 2^M ∣ y M := by
    rw [f _ (Nat.le_refl _),rise262]
    exact Nat.dvd_mul_right _ _
  have d : ∀ i<p, act242 (scaled262 b r) r 1 1 (asInt260 y) (p+1+i)=0 := by
    intro i q
    have z := h.div270 m o l (by omega : p+1≤p+1+i)
    have s := scaled262.size270 u w (show p+1+i≤2*p by omega) j
      (fun n y₀ => f n (by omega))
    have r₀ := Nat.lt_of_le_of_lt s (Nat.pow_lt_pow_right (by decide) v)
    apply Classical.byContradiction
    intro k₀
    exact Nat.not_le_of_lt r₀ (Nat.le_of_dvd (Int.natAbs_pos.mpr k₀) z)
  refine ⟨r,w,b,k,?_⟩
  intro n l₀
  exact act242.carry257 (R:=n+r+1) e (fun i _ _ => a i) d n l₀ (by omega)

end Collatz

namespace Collatz

variable {c z b : Nat → Int} {y : Nat → Nat} {n p r K x M : Nat} {D : Int}

theorem act242.div270 (h : ∀ i≤r, D ∣ c i*z (n+i)) :
    D ∣ act242 c r 1 1 z n := by
  induction r with
  | zero => exact h 0 (Nat.le_refl _)
  | succ r ih =>
    rw [act242.end259]
    exact Int.dvd_add (h _ (Nat.le_refl _)) (ih (fun i w => h i (by omega)))

theorem act242.last270 (e : c r=1) (f : act242 c r 1 1 z n=0)
    (h : ∀ i<r, D ∣ c i*z (n+i)) : D ∣ z (n+r) := by
  cases r with
  | zero =>
    rw [act242,form242,e,Int.one_mul] at f
    rw [Nat.add_zero,f]
    exact Int.dvd_zero _
  | succ r =>
    rw [act242.end259,e,Int.one_mul] at f
    rw [show z (n+(r+1))= -act242 c r 1 1 z n by omega,Int.dvd_neg]
    exact act242.div270 (fun i t => h i (by omega))

theorem scaled262.force270 (e : b r=1) (s : p+1+r≤M)
    (f : ∀ i≤M, y i=rise262 x i)
    (a : ∀ n≥p+1, act242 (scaled262 b r) r 1 1 (asInt260 y) n=0) :
    ∀ i, 2^i ∣ y i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i≤M
    · rw [f _ l,rise262]
      exact Nat.dvd_mul_right _ _
    let n := i-r
    have v : n+r=i := by unfold n;omega
    have w : scaled262 b r r=1 := by rw [scaled262,e,Nat.sub_self,Int.pow_zero,Int.mul_one]
    have q : ∀ j<r, (↑(2^i : Nat) : Int) ∣ scaled262 b r j*asInt260 y (n+j) := by
      intro j o
      have d := ih (n+j) (by omega)
      rw [scaled262,Int.mul_assoc]
      apply Int.dvd_mul_of_dvd_right
      have t : (2^i : Nat)=2^(r-j)*2^(n+j) := by
        rw [←Nat.pow_add,show r-j+(n+j)=i by omega]
      rw [t,Int.natCast_mul,Int.natCast_pow]
      exact Int.mul_dvd_mul_left _ (Int.ofNat_dvd.mpr d)
    have u := act242.last270 w (a n (by omega)) q
    rw [asInt260,v,Int.ofNat_dvd] at u
    exact u

theorem split262.true270 (h : split262 y) (a : law265 c p (asInt260 y)) (e : c p≠0)
    (u : x≤2^K) (v : K+8*p<M) (f : ∀ i≤M, y i=rise262 x i) :
    y=rise262 x := by
  obtain ⟨r,w,b,k,g⟩ := h.vanish270 a e u v f
  have z : y 0=x := by rw [f 0 (Nat.zero_le _),rise262,run,Nat.pow_zero,Nat.one_mul]
  exact h.true (scaled262.force270 k (by omega) f g) z

end Collatz

namespace Collatz

variable {x p M K : Nat} {c : Nat → Int}

theorem rec260.all271 (h : rec260 c p (M+1) (asInt260 (run x)))
    (v : 0<p) (b : x≤2^K) (s : 2*(p*(p+1))+p≤M+1) (u : K+8*p<M) (e : c p≠0) :
    ∀ n, act242 c p 1 1 (asInt260 (run x)) n=0 := by
  have l : rec260 (scaled262 c p) p (M+1) (asInt260 (rise262 x)) := by
    intro n i
    rw [scaled262.value,h n i,Int.mul_zero]
  have a : scaled262 c p p≠0 := by
    rw [scaled262,Nat.sub_self,Int.pow_zero,Int.mul_one]
    exact e
  cases p with
  | zero => omega
  | succ p =>
    change 2*((p+1)*(p+2))+(p+1)≤M+1 at s
    have w : 2*((p+1)*(p+2))+p≤M := by omega
    obtain ⟨y,j,f,g⟩ := fork260.full l a w (fun i _ => rise262.split x i)
    have y₀ := split262.true270 f g a b u j
    intro n
    have r := g n
    rw [y₀,scaled262.value] at r
    exact (Int.mul_eq_zero.mp r).resolve_left (Int.pow_ne_zero (by decide))

end Collatz

namespace Collatz

variable {x K M p : Nat}

theorem run.lower286 (x i : Nat) : x≤2^i*run x i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    have t : run x i≤2*run x (i+1) := by rw [run,T];split <;>omega
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ t)

end Collatz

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

end Collatz

namespace Collatz

theorem tight_affine (x m : Nat) :
    3^(grade x m)*(x+1) ≤ 2^m*run x m+2^(grade x m) ∧
    2^m*(run x m+1) ≤ 3^(grade x m)*(x+2^(m-grade x m)) := by
  induction m with
  | zero => simp [run,grade]
  | succ m ih =>
    obtain ⟨l,r⟩ := ih
    have le := grade_le x m
    rw [run,grade,Nat.pow_succ 2 m,Nat.mul_assoc,Nat.mul_assoc (2^m) 2]
    rw [Nat.left_distrib (2^m),Nat.mul_one] at r
    rcases Nat.mod_two_eq_zero_or_one (run x m) with h|h
    · have t : 2*T (run x m)=run x m := by unfold T; split <;> omega
      rw [h,Nat.add_zero,t,Nat.left_distrib 2,Nat.mul_one,t]
      refine ⟨l,?_⟩
      have s : 2^m≤3^(grade x m)*2^(m-grade x m) := by
        calc
          _ = 2^(grade x m)*2^(m-grade x m) := by rw [←Nat.pow_add,Nat.add_sub_of_le le]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      rw [show m+1-grade x m=m-grade x m+1 by omega,Nat.pow_succ,
        Nat.left_distrib,Nat.left_distrib (3^(grade x m)),←Nat.mul_assoc]
      rw [Nat.left_distrib] at r
      omega
    have t : 2*T (run x m)=3*run x m+1 := by unfold T; split <;> omega
    rw [h,t,Nat.left_distrib 2,Nat.mul_one,t,Nat.add_sub_add_right,
      Nat.pow_succ 3,Nat.pow_succ 2 (grade x m),Nat.mul_right_comm,Nat.mul_right_comm
        (3^(grade x m)) 3 (x+2^(m-grade x m))]
    have p := Nat.pow_le_pow_right (by decide : 0<2) le
    rw [Nat.left_distrib (2^m),Nat.mul_one,Nat.mul_left_comm (2^m) 3,
      Nat.left_distrib (2^m),Nat.left_distrib (2^m),Nat.mul_one,Nat.mul_left_comm (2^m) 3]
    omega

end Collatz

namespace Collatz

def multiplier229 (x i a : Nat) := 3^grade (run x i) a

def offset229 (x i a : Nat) := 2^a*run x (i+a)-multiplier229 x i a*run x i

end Collatz

namespace Collatz

theorem offset229.le287 (x i j : Nat) : offset229 x i j≤3^j := by
  let y := run x i
  have h := (tight_affine y j).2
  have w := Nat.mul_le_mul_left (3^grade y j) (Nat.pow_le_pow_left (by decide : 2≤3) (j-grade y j))
  rw [←Nat.pow_add,Nat.add_sub_of_le (grade_le y j)] at w
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [offset229,run_add,multiplier229]
  unfold y at *
  omega

theorem rise262.row287 (x n i : Nat) :
    rise262 x (n+i)=2^n*(run x n*multiplier229 x n i+offset229 x n i) := by
  have h := slope_lower (run x n) i
  rw [←run_add] at h
  rw [rise262,Nat.pow_add,Nat.mul_assoc,offset229,multiplier229,
    Nat.mul_comm (run x n),Nat.add_sub_of_le (by rwa [Nat.mul_comm (run x n)] at h)]

theorem rise262.form287 (x n r : Nat) (c : Nat → Int) :
    act242 c r 1 1 (asInt260 (rise262 x)) n=(2:Int)^n*(
      ↑(run x n)*act242 c r 1 1 (asInt260 (multiplier229 x n)) 0+
        act242 c r 1 1 (asInt260 (offset229 x n)) 0) := by
  induction r with
  | zero =>
    have a := rise262.row287 x n 0
    simp only [act242,form242,asInt260]
    rw [show rise262 x n= _ from a,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    change _*((2:Int)^n*_) = _
    grind
  | succ r ih =>
    rw [act242.end259,act242.end259,act242.end259,ih,Nat.zero_add]
    simp only [asInt260,rise262.row287 x n (r+1),Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
    grind

end Collatz

namespace Collatz

variable {p r x : Nat} {c : Nat → Int}

theorem multiplier229.odd293 (x n i : Nat) : (multiplier229 x n i:Int)%2=1 := by
  unfold multiplier229
  generalize grade (run x n) i=k
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Int.natCast_mul];omega

theorem act242.even293 {d z : Nat → Int} (w : ∀ i≤p, d i%2=0) :
    act242 d p 1 1 z 0%2=0 := by
  rw [act242.half263 z 0 w]
  omega

theorem scaled262.odd293 (x : Nat) (e : c p=1) :
    act242 (scaled262 c p) p 1 1 (asInt260 (multiplier229 x 0)) 0%2=1 := by
  have l : scaled262 c p p=1 := by rw [scaled262,e,Nat.sub_self,Int.pow_zero,Int.one_mul]
  cases p with
  | zero =>
    rw [act242,form242,l,Int.one_mul,asInt260]
    exact multiplier229.odd293 _ _ _
  | succ p =>
    have v : ∀ i≤p, scaled262 c (p+1) i%2=0 := by
      intro i t
      rw [scaled262,show p+1-i=p-i+1 by omega,Int.pow_succ,←Int.mul_assoc]
      omega
    have j := act242.even293 (z:=asInt260 (multiplier229 x 0)) v
    have k := multiplier229.odd293 x 0 (p+1)
    rw [act242.end259,l,Int.one_mul,Nat.zero_add,asInt260]
    omega

end Collatz

namespace Collatz

variable {p M K x : Nat} {c : Nat → Int}

theorem offset229.bound293 (x n : Nat) (b : ∀ i≤p, (c i).natAbs≤2^p) :
    (act242 (scaled262 c p) p 1 1 (asInt260 (offset229 x n)) 0).natAbs≤2^(4*p) := by
  have s : ∀ j≤p, ∀ i≤j, (scaled262 c p i).natAbs≤2^(2*p) := by
    intro j v i r
    rw [scaled262,Int.natAbs_mul,Int.natAbs_pow]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (b i (by omega)))
    change 2^p*2^(p-i)≤_
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : ∀ j≤p, (act242 (scaled262 c p) j 1 1 (asInt260 (offset229 x n)) 0).natAbs≤
      4^j*2^(2*p) := by
    intro j
    induction j with
    | zero =>
      intro v
      rw [act242,form242,Int.natAbs_mul,asInt260,Int.natAbs_natCast,Nat.pow_zero,Nat.one_mul]
      have w := Nat.mul_le_mul (s 0 v 0 (by omega)) (offset229.le287 x n 0)
      rwa [Nat.pow_zero,Nat.mul_one] at w
    | succ j ih =>
      intro v
      rw [act242.end259,Nat.zero_add,Nat.pow_succ',Nat.mul_assoc]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul,asInt260,Int.natAbs_natCast]
      have a := Nat.mul_le_mul (s _ v _ (Nat.le_refl _)) (offset229.le287 x n (j+1))
      rw [Nat.mul_comm (2^(2*p)),Nat.pow_succ',Nat.mul_assoc] at a
      have m := Nat.mul_le_mul_right (2^(2*p)) (Nat.pow_le_pow_left (by decide : 3≤4) j)
      have := ih (by omega)
      omega
  have u := l p (Nat.le_refl _)
  rw [show 4^p=2^(2*p) by rw [Nat.pow_mul 2],←Nat.pow_add,show 2*p+2*p=4*p by omega] at u
  exact u

theorem act242.start293 (e : c p=1) (b : ∀ i≤p, (c i).natAbs≤2^p)
    (h : act242 c p 1 1 (asInt260 (run x)) 0=0) : x≤2^(4*p) := by
  have a := rise262.form287 x 0 p (scaled262 c p)
  rw [scaled262.value,h,Int.mul_zero,Int.pow_zero,Int.one_mul,run] at a
  have w := offset229.bound293 x 0 b
  rw [show act242 (scaled262 c p) p 1 1 (asInt260 (offset229 x 0)) 0=
      -(↑x*act242 (scaled262 c p) p 1 1 (asInt260 (multiplier229 x 0)) 0) by omega,
      Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at w
  have t := scaled262.odd293 x e
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (by omega))) w

end Collatz

namespace Collatz

variable {p M K x : Nat} {c : Nat → Int}

theorem act242.bounded293 (e : c p≠0)
    (h : ∀ n, act242 c p 1 1 (asInt260 (run x)) n=0) : x≤2^(4*p) := by
  have a : ¬Escapes x := by
    intro esc
    obtain ⟨i,_,j,_,k,f⟩ := act242.repeat263 e h
    exact k (esc.inj f)
  have m : ∃ W, ∀ i, run x i≤W := by
    apply Classical.byContradiction
    intro fail
    apply a
    intro W
    apply Classical.byContradiction
    intro z
    exact fail ⟨W,fun i => Nat.le_of_not_gt (fun w => z ⟨i,w⟩)⟩
  obtain ⟨W,t⟩ := m
  have s : ∀ i, (asInt260 (run x) i).natAbs≤W := fun i => t i
  obtain ⟨q,u,d,l,b,g⟩ := monic268 s e h
  have k : act242 d q 1 1 (asInt260 (run x)) 0=0 := g 0
  exact Nat.le_trans (act242.start293 l b k) (Nat.pow_le_pow_right (by decide) (by omega))

theorem rec260.start293 (h : rec260 c p (M+1) (asInt260 (run x)))
    (v : 0<p) (b : x≤2^K) (s : 2*(p*(p+1))+p≤M+1) (u : K+8*p<M) (e : c p≠0) :
    x≤2^(4*p) :=
  act242.bounded293 e (h.all271 v b s u e)

end Collatz

namespace Collatz

variable {x p M K : Nat}

theorem run.indep293 (a : 2^(4*p)<x) (b : x≤2^K) (v : 0<p)
    (s : 2*(p*(p+1))+2*p≤M+1) (u : K+9*p<M) : indep250 (run x) p 0 (M+1) := by
  intro c h i t
  apply Classical.byContradiction
  intro k
  obtain ⟨d,_,e,g⟩ := act242.lead249 ⟨i,t,k⟩ h
  have z : rec260 d p (M-p+1) (asInt260 (run x)) := fun n u => g n (by omega) (by omega)
  exact Nat.not_le_of_lt a (z.start293 v b (by omega) (by omega) e)

theorem run.square293 (a : 2^(5*p)<x) (b : x≤2^K) (v : 0<p)
    (s : 2*(p*(p+1))+4*p≤M+1) (w : K+12*p<M) :
    ∃ n, n+2*p≤M ∧ sq259 (run x) p n := by
  have d : run x p≤2^(K+p) := by
    rw [Nat.add_comm,Nat.pow_add]
    exact Nat.le_trans (run256 x p) (Nat.mul_le_mul_left _ b)
  have y : 2^(4*p)<run x p := by
    apply Nat.lt_of_not_ge
    intro z
    have l := Nat.le_trans (run.lower286 x p) (Nat.mul_le_mul_left _ z)
    rw [←Nat.pow_add,show p+4*p=5*p by omega] at l
    omega
  have u := run.indep293 (M:=M-2*p) y d v (by omega) (by omega)
  have g : indep250 (run x) p (0+p) (M+1-p) := by
    intro c h
    apply u c
    intro n _ t
    have e : (fun i => (↑(run (run x p) i):Int))=
        fun i => (↑(run x (i+p)):Int) := by
      funext i
      rw [Nat.add_comm i p,run_add]
    rw [e,act242.shift c (fun i => ↑(run x i))]
    exact h _ (by omega) (by omega)
  obtain ⟨n,_,w,k⟩ := indep250.square259 g
  exact ⟨n,by omega,k⟩

end Collatz

namespace Collatz

def productsV2 (y : Nat → Nat) : Nat → List (Nat → Nat)
  | 0 => [fun i => y i*y i, fun i => y i*2^i]
  | k+1 => (fun i => y (k+1+i)*2^i) ::
      (((List.range (k+1)).map fun j i => y (k+1+i)*y (j+i)) ++ productsV2 y k)

theorem productsV2.count (y : Nat → Nat) (p : Nat) :
    2*(productsV2 y p).length+2*p=(p+1)*(p+1+3) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [productsV2,List.length_cons,List.length_append,List.length_map,List.length_range]
    rw [Nat.succ_mul (p+1),show p+1+1+3=p+1+3+1 by omega,Nat.mul_succ (p+1) (p+1+3)]
    omega

variable {p q N i j n : Nat} {d c z : Nat → Int} {y : Nat → Nat}

theorem productsV2.members (y : Nat → Nat) (hi : i≤p) :
    (fun k => y k*y k) ∈ productsV2 y p ∧
    (fun k => y (i+k)*2^k) ∈ productsV2 y p ∧
    ∀ j<i, (fun k => y (i+k)*y (j+k)) ∈ productsV2 y p := by
  induction p generalizing i with
  | zero =>
    rw [show i=0 by omega]
    simp [productsV2]
  | succ p ih =>
    rw [productsV2]
    refine ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih (i:=0) (by omega)).1),?_⟩
    by_cases h : i=p+1
    · subst i
      refine ⟨List.mem_cons_self,?_⟩
      intro j l
      apply List.mem_cons_of_mem
      exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr l,rfl⟩)
    obtain ⟨_,u,v⟩ := ih (i:=i) (by omega)
    exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ u),
      fun j l => List.mem_cons_of_mem _ (List.mem_append_right _ (v j l))⟩

theorem cross260.diagStepV2 (d : Nat → Int)
    (b : ∀ k, k+1<N → z (k+1)=z k ∨ z (k+1)=3*z k+2^k)
    (v : i+q+1<N) :
    cross260 d q z z (i+1) (i+1) =
      4*cross260 d q z z (i+1) i - 3*cross260 d q z z i i +
      2^i*(cross260 d q z (fun k => 2^k) (i+1) 0 -
        cross260 d q z (fun k => 2^k) i 0) := by
  induction q with
  | zero =>
    simp only [cross260,act242,form242,Nat.add_zero,Int.pow_zero]
    rcases b i (by omega) with a|a <;> rw [a] <;> grind
  | succ q ih =>
    have w := ih (by omega)
    unfold cross260 at w ⊢
    simp only [act242.end259,Nat.zero_add,show i+1+(q+1)=i+(q+1)+1 by omega]
    rw [w]
    rcases b (i+(q+1)) (by omega) with a|a
    · rw [a]; grind
    · rw [a,Int.pow_add]; grind

theorem productsV2.kernel (y : Nat → Nat) (p : Nat)
    (s : (p+1)*(p+1+3)<2*N)
    (b : ∀ i, i+1<N → asInt260 y (i+1)=asInt260 y i ∨
        asInt260 y (i+1)=3*asInt260 y i+2^i) :
    ∃ q, 2*q+2*p≤(p+1)*(p+1+3) ∧ ∃ d : Nat → Int, d q≠0 ∧
      (∀ i<p+1, ∀ j<p+1, cross260 d q (asInt260 y) (asInt260 y) i j=0) ∧
      (∀ i<p+1, cross260 d q (asInt260 y) (fun k => 2^k) i 0=0) := by
  let L := productsV2 y p
  let F := fun i => if h : i<L.length then L[i] else fun _ => 0
  obtain ⟨d,v,f⟩ := sparse257 F L.length
  obtain ⟨q,w,e,u⟩ := act242.trim249 v
  have all : ∀ z∈L, act242 d q 1 1 (fun k => ↑(z k)) 0=0 := by
    intro z a
    obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp a
    have g := f k h
    rw [u] at g
    simp only [F,dite_eq_left h] at g
    exact g
  have tri : ∀ i≤p, ∀ j<i, cross260 d q (asInt260 y) (asInt260 y) i j=0 := by
    intro i a j h
    have g := all _ ((productsV2.members y a).2.2 j h)
    simpa only [cross260,asInt260,Int.natCast_mul] using g
  have size : 2*L.length+2*p=(p+1)*(p+1+3) := productsV2.count y p
  have pow : ∀ i<p+1, cross260 d q (asInt260 y) (fun k => 2^k) i 0=0 := by
    intro i a
    have g := all _ (productsV2.members y (show i≤p by omega)).2.1
    simp only [Int.natCast_mul,Int.natCast_pow] at g
    simp only [cross260,asInt260,Nat.zero_add]
    exact g
  have diag : ∀ i≤p, cross260 d q (asInt260 y) (asInt260 y) i i=0 := by
    intro i a
    induction i with
    | zero =>
      have g := all _ (productsV2.members y (i:=0) (p:=p) (by omega)).1
      simpa only [cross260,asInt260,Int.natCast_mul,Nat.zero_add] using g
    | succ i ih =>
      rw [cross260.diagStepV2 d b (by omega),tri _ a _ (by omega),ih (by omega),
          pow (i+1) (by omega),pow i (by omega)]
      simp
  refine ⟨q,by omega,d,e,?_,pow⟩
  intro i a j g
  rcases Nat.lt_trichotomy i j with h|h|h
  · rw [cross260.swap]
    exact tri j (by omega) i h
  · subst j
    exact diag i (by omega)
  exact tri i (by omega) j h

theorem cross260.sideV2 {w : Nat → Int} (c : Nat → Int) (a : Int)
    (h : ∀ j≤p, cross260 d q z w (n+j) i=0) :
    cross260 d q (side260 c p z a) w n i=0 := by
  simp only [cross260.one] at h ⊢
  let b := fun k => d k*w (i+k)
  have v := act242.linear b q 1 1 a 1 z (act242 c p 1 1 z) p n
  simp only [Int.one_mul] at v
  unfold side260
  rw [v,act242.swap b c,h p (Nat.le_refl _),act242.zero249 c h,Int.mul_zero,Int.zero_add]

theorem cross260.oddV2 {w : Nat → Int} (c : Nat → Int)
    (h : ∀ j≤p, cross260 d q z w (n+j) i=0)
    (g : cross260 d q (fun k => 2^k) w 0 i=0) :
    cross260 d q (odd260 c p z) w n i=0 := by
  have l := cross260.sideV2 c (3*c (p+1)) h
  rw [cross260.one] at l g ⊢
  let b := fun k => d k*w (i+k)
  have v := act242.linear b q 1 1 1 (c (p+1)) (side260 c p z (3*c (p+1)))
    (fun k => 2^(k+p)) 0 n
  simp only [Int.one_mul,Nat.add_zero] at v
  have r : act242 b q 1 1 (fun k => 2^(k+p)) n=0 := by
    rw [←Nat.zero_add n,←act242.shift]
    have eq : (fun k : Nat => (2:Int)^(k+n+p))=fun k => (2:Int)^(n+p)*2^k := by
      funext k
      rw [show k+n+p=n+p+k by omega,Int.pow_add]
    rw [eq,act242.mul246,g,Int.mul_zero]
  unfold odd260
  rw [v,l,r,Int.mul_zero,Int.zero_add]

theorem rec260.predictionV2 (h : rec260 c (p+1) N (asInt260 y)) (e : c (p+1)≠0)
    (s : (p+1)*(p+1+3)<2*N)
    (b : ∀ i, i+1<N → asInt260 y (i+1)=asInt260 y i ∨
        asInt260 y (i+1)=3*asInt260 y i+2^i) :
    ∀ n, n+p<N → side260 c p (asInt260 y) (c (p+1)) n=0 ∨ odd260 c p (asInt260 y) n=0 := by
  obtain ⟨q,w,d,r,k,t⟩ := productsV2.kernel y p s b
  let A := side260 c p (asInt260 y) (c (p+1))
  let B := odd260 c p (asInt260 y)
  have z : ∀ i<q, A i*B i=0 := by
    intro i hi
    have g := h i (by omega)
    rw [act242.end259,←Nat.add_assoc] at g
    rcases b (i+p) (by omega) with l|l
    · rw [l] at g
      exact Int.mul_eq_zero.mpr (Or.inl g)
    · rw [l] at g
      apply Int.mul_eq_zero.mpr
      right
      unfold B odd260 side260
      grind
  have step : rec260 d q (N-p) (fun i => A i*B i) := by
    intro n v
    have yy : ∀ i≤p, ∀ j≤p, cross260 d q (asInt260 y) (asInt260 y) (n+i) (n+j)=0 := by
      intro i a j b₁
      rw [cross260.swap]
      apply cross260.spread e h _ _ (by omega)
      intro l hl
      rw [cross260.swap]
      exact cross260.spread e h (fun m hm => k m hm l hl) _ (by omega)
    rw [←cross260.diagonal,cross260.swap]
    apply cross260.oddV2
    · intro j a
      rw [cross260.swap]
      exact cross260.sideV2 _ _ (fun i g => yy i g j a)
    rw [cross260.swap]
    apply cross260.sideV2
    intro i a
    exact cross260.spread e h t _ (by omega)
  intro n v
  exact Int.mul_eq_zero.mp (act242.fill249 (z:=fun i => A i*B i) (L:=0) (R:=N-p) r
    (fun i _ g => step i g) (fun i g => by rw [Nat.zero_add]; exact z i g)
    n (by omega) (by omega))

end Collatz
namespace Collatz
variable {N M p : Nat} {y z : Nat → Nat} {c : Nat → Int}

theorem fork260.growV2 (h : rec260 c (p+1) (N+1) (asInt260 y)) (e : c (p+1)≠0)
    (s : (p+1)*(p+1+3)≤2*N) (b : fork260 y N) :
    ∃ z, (∀ i≤N, z i=y i) ∧ fork260 z (N+1) ∧ rec260 c (p+1) (N+2) (asInt260 z) := by
  have l : ∀ i, i+1<N+1 → asInt260 y (i+1)=asInt260 y i ∨
      asInt260 y (i+1)=3*asInt260 y i+2^i := by
    intro i t
    rcases b i (by omega) with g|g
    · left;unfold asInt260;rw [g]
    right
    simp only [asInt260,g,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    rfl
  have size := Nat.mul_le_mul_left (p+1) (show 2≤p+1+3 by omega)
  have j := h.predictionV2 e (by omega) l (N-p) (by omega)
  have k : ∃ v : Nat, (v=y N ∨ v=3*y N+2^N) ∧
      c (p+1)*↑v+act242 c p 1 1 (asInt260 y) (N-p)=0 := by
    rcases j with f|f
    · refine ⟨y N,Or.inl rfl,?_⟩
      rw [side260,Nat.sub_add_cancel (by omega)] at f
      exact f
    refine ⟨3*y N+2^N,Or.inr rfl,?_⟩
    rw [odd260,side260,Nat.sub_add_cancel (by omega)] at f
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    change c (p+1)*(3*asInt260 y N+2^N)+_=0
    grind
  obtain ⟨v,d,j₁⟩ := k
  let z := fun i => if i=N+1 then v else y i
  have a : ∀ i≤N, z i=y i := fun i u => ite_eq_right (by omega)
  have r : z (N+1)=v := ite_eq_left rfl
  have w : ∀ i≥0, i<N+1 → asInt260 z i=asInt260 y i := by
    intro i _ g
    unfold asInt260
    rw [a i (by omega)]
  refine ⟨z,a,?_,?_⟩
  · intro i u
    by_cases g : i=N
    · rw [g,r,a N (Nat.le_refl _)]
      exact d
    rw [a _ (by omega),a _ (by omega)]
    exact b i (by omega)
  intro n u
  by_cases g : n+(p+1)<N+1
  · rw [act242.same250 w (Nat.zero_le _) g]
    exact h n g
  rw [act242.end259,act242.same250 w (Nat.zero_le _) (by omega),
    show n+(p+1)=N+1 by omega,show n=N-p by omega]
  change c (p+1)*↑(z (N+1))+_=0
  rwa [r]

end Collatz
namespace Collatz

variable {N M p : Nat} {y z : Nat → Nat} {c : Nat → Int}
theorem fork260.fullV2 (h : rec260 c (p+1) (M+1) (asInt260 y)) (e : c (p+1)≠0)
    (s : (p+1)*(p+1+3)≤2*M) (b : fork260 y M) :
    ∃ z : Nat → Nat, (∀ i≤M, z i=y i) ∧ (∀ i, z (i+1)=z i ∨ z (i+1)=3*z i+2^i) ∧
      ∀ n, act242 c (p+1) 1 1 (asInt260 z) n=0 := by
  obtain ⟨z,t,k⟩ := tower260 (fun N f => fork260 f N ∧ rec260 c (p+1) (N+1) (asInt260 f))
    (M:=M) (y:=y) ⟨b,h⟩ (fun N l f g => fork260.growV2 g.2 e (by omega) g.1)
  refine ⟨z,t,?_,?_⟩
  · intro i
    obtain ⟨f,l,g,_⟩ := k (i+1)
    rw [l _ (by omega),l _ (by omega)]
    exact g i (by omega)
  intro n
  obtain ⟨f,l,_,w⟩ := k (n+(p+1))
  have j : ∀ i≥0, i<M+(n+(p+1))+1 → asInt260 z i=asInt260 f i := by
    intro i _ u
    unfold asInt260
    rw [l _ (by omega)]
  rw [act242.same250 j (Nat.zero_le _) (by omega)]
  exact w n (by omega)

end Collatz
namespace Collatz

variable {x p M K : Nat} {c : Nat → Int}

theorem rec260.allV2 (h : rec260 c p (M+1) (asInt260 (run x)))
    (v : 0<p) (b : x≤2^K) (s : p*(p+3)≤2*M) (u : K+8*p<M) (e : c p≠0) :
    ∀ n, act242 c p 1 1 (asInt260 (run x)) n=0 := by
  have l : rec260 (scaled262 c p) p (M+1) (asInt260 (rise262 x)) := by
    intro n i
    rw [scaled262.value,h n i,Int.mul_zero]
  have a : scaled262 c p p≠0 := by
    rw [scaled262,Nat.sub_self,Int.pow_zero,Int.mul_one]
    exact e
  cases p with
  | zero => omega
  | succ p =>
    have w : (p+1)*(p+1+3)≤2*M := by omega
    obtain ⟨y,j,f,g⟩ := fork260.fullV2 l a w (fun i _ => rise262.split x i)
    have y₀ := split262.true270 f g a b u j
    intro n
    have r := g n
    rw [y₀,scaled262.value] at r
    exact (Int.mul_eq_zero.mp r).resolve_left (Int.pow_ne_zero (by decide))

end Collatz


namespace Collatz

variable {p M K x : Nat} {c : Nat → Int}

theorem offset229.halfV2 (x i j : Nat) : 2*offset229 x i j≤4^j := by
  have a : 2*3^j≤4^j+2*2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      cases j with
      | zero => decide
      | succ j =>
        have u := Nat.pow_le_pow_left (by decide : 2≤4) j
        simp only [Nat.pow_succ] at ih ⊢
        omega
  let y := run x i
  have h := (tight_affine y j).2
  have w := Nat.mul_le_mul_left (3^grade y j) (Nat.pow_le_pow_left (by decide : 2≤3) (j-grade y j))
  rw [←Nat.pow_add,Nat.add_sub_of_le (grade_le y j)] at w
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h
  rw [offset229,run_add,multiplier229]
  unfold y at *
  have : 0<(4:Nat)^j := Nat.pow_pos (by decide)
  omega

theorem offset229.boundV2 (x n : Nat) (b : ∀ i≤p, (c i).natAbs≤2^p) :
    (act242 (scaled262 c p) p 1 1 (asInt260 (offset229 x n)) 0).natAbs≤2^(3*p) := by
  have term : ∀ j≤p, 2*(scaled262 c p j*asInt260 (offset229 x n) j).natAbs≤2^(2*p+j) := by
    intro j h
    rw [Int.natAbs_mul,scaled262,Int.natAbs_mul,Int.natAbs_pow,asInt260,Int.natAbs_natCast]
    change 2*((c j).natAbs*2^(p-j)*offset229 x n j)≤_
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (b j h)) (offset229.halfV2 x n j))
    rw [show 4^j=2^(2*j) by rw [Nat.pow_mul 2],←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : ∀ j≤p, (act242 (scaled262 c p) j 1 1 (asInt260 (offset229 x n)) 0).natAbs≤
      2^(2*p+j) := by
    intro j
    induction j with
    | zero =>
      intro h
      have z := term 0 h
      rw [act242,form242]
      omega
    | succ j ih =>
      intro h
      have z := term (j+1) h
      rw [act242.end259,Nat.zero_add]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      have w := ih (by omega)
      rw [←Nat.add_assoc,Nat.pow_succ] at z ⊢
      omega
  have u := l p (Nat.le_refl _)
  rwa [show 2*p+p=3*p by omega] at u

theorem act242.startV2 (e : c p=1) (b : ∀ i≤p, (c i).natAbs≤2^p)
    (h : act242 c p 1 1 (asInt260 (run x)) 0=0) : x≤2^(3*p) := by
  have a := rise262.form287 x 0 p (scaled262 c p)
  rw [scaled262.value,h,Int.mul_zero,Int.pow_zero,Int.one_mul,run] at a
  have w := offset229.boundV2 x 0 b
  rw [show act242 (scaled262 c p) p 1 1 (asInt260 (offset229 x 0)) 0=
      -(↑x*act242 (scaled262 c p) p 1 1 (asInt260 (multiplier229 x 0)) 0) by omega,
      Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at w
  have t := scaled262.odd293 x e
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (by omega))) w

end Collatz

namespace Collatz

variable {p M K x : Nat} {c : Nat → Int}

theorem act242.boundedV2 (e : c p≠0)
    (h : ∀ n, act242 c p 1 1 (asInt260 (run x)) n=0) : x≤2^(3*p) := by
  have a : ¬Escapes x := by
    intro esc
    obtain ⟨i,_,j,_,k,f⟩ := act242.repeat263 e h
    exact k (esc.inj f)
  have m : ∃ W, ∀ i, run x i≤W := by
    apply Classical.byContradiction
    intro fail
    apply a
    intro W
    apply Classical.byContradiction
    intro z
    exact fail ⟨W,fun i => Nat.le_of_not_gt (fun w => z ⟨i,w⟩)⟩
  obtain ⟨W,t⟩ := m
  have s : ∀ i, (asInt260 (run x) i).natAbs≤W := fun i => t i
  obtain ⟨q,u,d,l,b,g⟩ := monic268 s e h
  have k : act242 d q 1 1 (asInt260 (run x)) 0=0 := g 0
  exact Nat.le_trans (act242.startV2 l b k) (Nat.pow_le_pow_right (by decide) (by omega))

theorem rec260.startV2 (h : rec260 c p (M+1) (asInt260 (run x)))
    (v : 0<p) (b : x≤2^K) (s : p*(p+3)≤2*M) (u : K+8*p<M) (e : c p≠0) :
    x≤2^(3*p) :=
  act242.boundedV2 e (h.allV2 v b s u e)

end Collatz

namespace Collatz

variable {z : Nat → Nat} {p L R : Nat}

/-- At order q only p-q samples at either end have been spent. -/
theorem indep250.nestedV2
    (h : ∀ q t : Nat, q+t=p → indep250 z q (L+t) (R-t)) :
    ∃ n≥L, n+2*p<R ∧ sq259 z p n := by
  induction p generalizing L R with
  | zero =>
    have h0 : indep250 z 0 L R := by simpa using h 0 0 rfl
    exact h0.point259
  | succ p ih =>
    have hi : ∀ q t : Nat, q+t=p → indep250 z q (L+1+t) (R-1-t) := by
      intro q t eq
      rw [show L+1+t=L+(t+1) by omega, show R-1-t=R-(t+1) by omega]
      exact h q (t+1) (by omega)
    obtain ⟨a,l,r,f⟩ := ih hi
    apply Classical.byContradiction
    intro no
    have bad : ∀ j≥L, j<R-2*(p+1) → ¬sq259 z (p+1) j :=
      fun j b t g => no ⟨j,b,by omega,g⟩
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨c,u,g⟩ := sq259.extend f (by omega) (by omega) bad
      apply u
      apply h (p+1) 0 rfl c _ 0 (by omega)
      intro m b t
      let s := min m (R-2*(p+1))
      exact g s (by unfold s; omega) (by unfold s; omega) m
        (by unfold s; omega) (by unfold s; omega)

end Collatz

namespace Collatz

variable {x p M K : Nat}

theorem run.indepV2 (a : 2^(3*p)<x) (b : x≤2^K)
    (s : p*(p+3)≤2*M) (u : K+8*p<M) :
    indep250 (run x) p 0 (M+1) := by
  intro c h i t
  apply Classical.byContradiction
  intro k
  obtain ⟨q,r,e,f⟩ := act242.trim249 ⟨i,t,k⟩
  have z : rec260 c q (M-p+q+1) (asInt260 (run x)) := by
    intro n w
    rw [←f]
    exact h n (by omega) (by omega)
  cases q with
  | zero =>
    have j := z 0 (by omega)
    have v₀ := (Int.mul_eq_zero.mp j).resolve_left e
    change (↑x:Int)=0 at v₀
    have : 0<(2:Nat)^(3*p) := Nat.pow_pos (by decide)
    omega
  | succ q =>
    have l := Nat.mul_le_mul_right (p+3) (show q+1+(p-(q+1))≤p by omega)
    rw [Nat.add_mul] at l
    have j := Nat.mul_le_mul_left (q+1) (show q+1+3≤p+3 by omega)
    have m := Nat.mul_le_mul_left (p-(q+1)) (show 2≤p+3 by omega)
    have v := z.startV2 (by omega) b (by omega) (by omega) e
    exact Nat.not_le_of_lt a (Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega)))

theorem run.squareV2 (a : 2^(3*p)<x) (b : x≤2^K)
    (s : p*(p+3)≤2*M) (u : K+8*p<M) :
    ∃ n, n+2*p≤M ∧ sq259 (run x) p n := by
  have h : ∀ q t : Nat, q+t=p → indep250 (run x) q (0+t) (M+1-t) := by
    intro q t eq
    have up : run x t≤2^(t+K) := by
      rw [Nat.pow_add]
      exact Nat.le_trans (run256 x t) (Nat.mul_le_mul_left _ b)
    have lo : 2^(3*q)<run x t := by
      apply Nat.lt_of_not_ge
      intro h
      have w := Nat.le_trans (run.lower286 x t) (Nat.mul_le_mul_left _ h)
      rw [←Nat.pow_add] at w
      exact Nat.not_le_of_lt a (Nat.le_trans w (Nat.pow_le_pow_right (by decide) (by omega)))
    have size : q*(q+3)≤2*(M-2*t) := by
      by_cases v : p=0
      · have : q=0 := by omega
        rw [this,Nat.zero_mul]
        omega
      have z := Nat.mul_le_mul_right (p+3) (show q+t≤p by omega)
      rw [Nat.add_mul] at z
      have w := Nat.mul_le_mul_left q (show q+3≤p+3 by omega)
      have f := Nat.mul_le_mul_left t (show 4≤p+3 by omega)
      omega
    have v := run.indepV2 lo up size (by omega)
    intro c hc
    apply v c
    intro n _ hn
    have e : (fun i => (↑(run (run x t) i):Int))=
        fun i => (↑(run x (i+t)):Int) := by
      funext i
      rw [Nat.add_comm i t,run_add]
    rw [e,act242.shift c (fun i => ↑(run x i))]
    exact hc _ (by omega) (by omega)
  obtain ⟨n,_,w,g⟩ := indep250.nestedV2 h
  exact ⟨n,by omega,g⟩

end Collatz

/- 有限行子式展开，取自第 294 组 -/

namespace Collatz

theorem pick231.null294 (w : Nat → Int) (f : List Nat → Int) (l : List Nat)
    (h : ∀ i∈l, w i=0) : pick231 w f l=0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [pick231,h i (by simp),Int.zero_mul,ih _ (fun k a => h k (List.mem_cons_of_mem _ a)),
      Int.sub_zero]

theorem pick231.fun294 (w : Nat → Int) (f : List Nat → Int) (l : List Nat)
    (h : ∀ s : List Nat, (∀ i∈s, i∈l) → f s=0) : pick231 w f l=0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [pick231,h l (fun k a => List.mem_cons_of_mem _ a),Int.mul_zero]
    rw [ih _ (by
      intro s b
      apply h
      intro j a
      rcases List.mem_cons.mp a with v|v
      · exact List.mem_cons.mpr (Or.inl v)
      exact List.mem_cons_of_mem _ (b j v)),Int.sub_zero]

theorem tail267.null294 (u : List (Nat → Int)) (l : List Nat)
    (z : Nat → Int) (h : ∀ i∈l, z i=0) :
    tail267 u l z=0 := by
  induction u generalizing l with
  | nil => exact pick231.null294 z _ l h
  | cons i u ih =>
    apply pick231.fun294 i (fun s => tail267 u s z) l
    exact fun s b => ih s (fun k a => h k (b k a))

variable {u : List (Nat → Int)} {l : List Nat} {x : Int} {w c : Nat → Int} {r : Nat}

theorem tail267.recur294 (h : ∀ n∈l, act242 c (r+1) 1 1 w n=0)
    (q : ∀ j<r, col267 w x j∈u) :
    c (r+1)*tail267 u l (col267 w x r)=poly267 c x (r+1)*tail267 u l (row267 w r) := by
  let F := fun j => tail267 u l (row267 w j)
  have e : ∀ i≤r, F i=F r*x^(r-i) := by
    suffices ∀ k≤r, F (r-k)=F r*x^k from
      fun i v => by simpa only [Nat.sub_sub_self v] using this (r-i) (by omega)
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      have a := tail267.dup (q (r-(k+1)) (by omega)) l
      rw [tail267.diff,show r-(k+1)+1=r-k by omega] at a
      change F (r-(k+1))-x*F (r-k)=0 at a
      rw [Int.sub_eq_zero.mp a]
      change x*F (r-k)=_
      rw [ih (by omega),Int.pow_succ]
      ac_rfl
  have g : act242 c (r+1) 1 1 F 0=0 := by
    unfold F
    rw [←tail267.act,tail267.null294 _ _ _ h]
  have d : act242 c r 1 1 F 0=F r*poly267 c x r := by
    rw [act242.same250 (g:=fun i => F r*x^(r-i)) (L:=0) (R:=r+1)
      (fun i _ b => e i (by omega)) (by omega) (by omega),act242.mul246,poly267.eval]
  rw [act242.end259,Nat.zero_add,d] at g
  rw [tail267.diff,poly267]
  change c (r+1)*(F r-x*F (r+1))=_*F r
  grind

end Collatz


namespace Collatz

variable {N : Nat} {w : Nat → Int} {r : List Nat} {U : Nat} {A : Int}

theorem expand294 (u l : List Nat)
    (a₀ : ∀ i∈u, i≤N) (b₀ : ∀ i∈l, i<N)
    (h : ∀ v : List Nat, v.length=u.length+l.length → (∀ i∈v, i≤N) →
      A ∣ det231 (row267 w) v r ∧ (det231 (row267 w) v r).natAbs≤U) :
    ∃ c : Nat → Int, (∀ i≤l.length, A ∣ c i ∧ (c i).natAbs≤2^l.length*U) ∧
    ∀ x : Int, poly267 c x l.length=
      frame231 (u.map (row267 w)++l.map (col267 w x)) r := by
  induction l generalizing u with
  | nil =>
    have f := h u (by simp) a₀
    refine ⟨fun _ => det231 (row267 w) u r,fun _ _ => ?_,?_⟩
    · simpa using f
    intro x
    simp only [List.length_nil,poly267,List.map_nil,List.append_nil,frame231,det231.map]
  | cons a l ih =>
    have a₁ : a<N := b₀ a (by simp)
    have cap : ∀ i≤N, ∀ j∈u++[i], j≤N := by
      intro i t j w
      rcases List.mem_append.mp w with r|r
      · exact a₀ j r
      simp only [List.mem_singleton] at r
      omega
    have bl : ∀ i∈l, i<N := fun i e => b₀ i (List.mem_cons_of_mem _ e)
    obtain ⟨c,b,s⟩ := ih (u++[a]) (cap _ (by omega)) bl (fun v t => h v (by simp at t ⊢;omega))
    obtain ⟨d,g,t⟩ := ih (u++[a+1]) (cap _ (by omega)) bl (fun v q => h v (by simp at q ⊢;omega))
    refine ⟨mix267 l.length c d,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      exact mix267.bound b g
    intro x
    rw [List.length_cons,poly267.mix,s,t]
    have e := det231.lin (fun f : Nat → Int => f) (col267 w x a) (row267 w a)
      (row267 w (a+1)) 1 (-x) (by intro j;unfold col267 row267;grind)
      (u.map (row267 w)) (l.map (col267 w x)) r
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,frame231]
    rw [e,Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg]

theorem expanded294 (l : List Nat) (e : ∀ i∈l, i<N)
    (h : ∀ v : List Nat, v.length=l.length → (∀ i∈v, i≤N) →
      A ∣ det231 (row267 w) v r ∧ (det231 (row267 w) v r).natAbs≤U) :
    ∃ c : Nat → Int, (∀ i≤l.length, A ∣ c i ∧ (c i).natAbs≤2^l.length*U) ∧
    ∀ x : Int, poly267 c x l.length=det231 (col267 w x) l r := by
  obtain ⟨c,b,s⟩ := expand294 [] l (w:=w) (r:=r) (A:=A) (U:=U) (by simp) e
    (fun v t => h v (by simpa using t))
  refine ⟨c,b,fun x => ?_⟩
  rw [s,frame231,List.map_nil,List.nil_append,det231.map]

end Collatz


namespace Collatz

variable {w c : Nat → Int} {x : Int} {p U N : Nat} {A : Int}

theorem move294 (h : ∀ n<N, act242 c (p+1) 1 1 w n=0) (x : Int) (l : List Nat) (e : ∀ i∈l, i<N) :
    c (p+1)*det231 (col267 w x) l (List.range (p+1))=
      poly267 c x (p+1)*det231 (row267 w) l (List.range (p+1)) := by
  have a : (fun i j => row267 w j i)=row267 w := by
    funext i j
    rw [row267,row267,Nat.add_comm]
  have b : (fun i j => col267 w x j i)=col267 w x := by
    funext i j
    rw [col267,col267,Nat.add_comm j i,show j+1+i=i+1+j by omega]
  have y := tail267.recur294 (u:=(List.range p).map (col267 w x)) (l:=l) (fun i t => h i (e i t))
    (fun j f => List.mem_map.mpr ⟨j,List.mem_range.mpr f,rfl⟩)
  unfold tail267 at y
  rw [roll267 w x p l []] at y
  rw [det231.transpose,det231.transpose (row267 w),a,b]
  rw [←det231.map (col267 w x) (fun f : Nat → Int => f),
      ←det231.map (row267 w) (fun f : Nat → Int => f)]
  rw [List.range_succ,List.map_append,List.map_append]
  exact y

theorem weight294 (h : ∀ n<N, act242 c (p+1) 1 1 w n=0)
    (q : ∀ l : List Nat, l.length=p+1 → (∀ i∈l, i≤N) → A ∣ det231 (row267 w) l (List.range (p+1)) ∧
      (det231 (row267 w) l (List.range (p+1))).natAbs≤U)
    (l : List Nat) (s : l.length=p+1) (g : ∀ i∈l, i<N) (i : Nat) (t : i≤p+1) :
    ∃ b : Int, A ∣ b ∧ b.natAbs≤2^(p+1)*U ∧
      c (p+1)*b=det231 (row267 w) l (List.range (p+1))*c i := by
  obtain ⟨d,e,f⟩ := expanded294 (w:=w) (r:=List.range (p+1)) (U:=U) (A:=A)
    l g (fun v a => q v (a.trans s))
  rw [s] at e f
  refine ⟨d i,(e i t).1,(e i t).2,?_⟩
  apply poly267.unique _ i t
  intro x _
  rw [f,move294 h _ _ g,Int.mul_comm]

end Collatz

/- 有限行递推与最小阶 -/

namespace Collatz
abbrev vecV3 := Nat → Int
abbrev opV3 (c : vecV3) (p : Nat) := act242 c p 1 1
def lawV3 (w c : vecV3) (r T : Nat) := ∀ n<T, opV3 c r w n=0
def depV3 (w : vecV3) (r T : Nat) := ∃ c : vecV3, c r≠0 ∧ lawV3 w c r T
def leastV3 (w : vecV3) (r T : Nat) := ∀ j<r, ¬depV3 w j T
def pivotV3 (w : vecV3) (r T : Nat) :=
  ∃ l : List Nat, l.length=r ∧ (∀ i∈l, i<T) ∧ minor268 w r l≠0

variable {w c z : vecV3} {p r T N k : Nat}

theorem lawV3.cut (h : lawV3 w c r T) (s : N≤T) : lawV3 w c r N :=
  fun n v => h n (by omega)

theorem leastV3.pivot (h : leastV3 w r T) : pivotV3 w r T := by
  induction r with
  | zero => exact ⟨[],rfl,by simp,by change (1:Int)≠0;decide⟩
  | succ r ih =>
    obtain ⟨l,s,b,v⟩ := ih (fun j a => h j (by omega))
    obtain ⟨a,q,u⟩ := cofactor268 r (det231 (row267 w) l)
    apply Classical.byContradiction
    intro f
    refine h r (by omega) ⟨a,?_,?_⟩
    · rw [q]
      exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) v
    intro n t
    unfold opV3
    rw [u]
    apply Classical.byContradiction
    intro g
    refine f ⟨n::l,by simp [s],?_,g⟩
    intro i a₁
    rcases List.mem_cons.mp a₁ with rfl|m
    · exact t
    exact b i m

theorem depV3.minimum (h : depV3 w r T) :
    ∃ j≤r, depV3 w j T ∧ leastV3 w j T := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases f : leastV3 w r T
    · exact ⟨r,by omega,h,f⟩
    have g : ∃ j<r, depV3 w j T := by
      apply Classical.byContradiction
      intro no
      exact f (fun j a b => no ⟨j,a,b⟩)
    obtain ⟨j,l,v⟩ := g
    obtain ⟨a,u,t,b⟩ := ih j l v
    exact ⟨a,by omega,t,b⟩

theorem lawV3.transport {b : vecV3} (h : lawV3 w c r N) (e : c r≠0)
    (a : lawV3 w b k T) (v : r≤T) (s : k≤r) : lawV3 w b k N := by
  intro n u
  exact act242.carry257 (L:=0) (R:=N+r) (z:=w) e (fun i _ t => h i (by omega))
    (fun i j => by rw [Nat.zero_add]; exact a i (by omega)) n (by omega) (by omega)

theorem lawV3.select (h : lawV3 w c r N) (e : c r≠0) (s : r≤T) (u : T≤N) :
    ∃ j≤r, leastV3 w j T ∧ depV3 w j N := by
  obtain ⟨j,l,⟨b,a,t⟩,v⟩ := depV3.minimum (w:=w) (r:=r) (T:=T) ⟨c,e,h.cut u⟩
  exact ⟨j,l,v,b,a,h.transport e t s l⟩

theorem lawV3.noHead {b : vecV3} (h : lawV3 w c r N) (g : c 0≠0)
    (v : r≤T) (v₁ : k≤T) (l : T<N) (a : lawV3 w b k N) (e : b k≠0) (m : leastV3 w k T) :
    b 0≠0 := by
  intro z₀
  cases k with
  | zero => exact e z₀
  | succ k =>
    let d := fun j => b (j+1)
    have f : ∀ i<N, opV3 d k w (i+1)=0 := by
      intro i x
      have j := a i x
      rw [opV3,act242.front259,z₀,Int.zero_mul,Int.add_zero] at j
      exact j
    refine m k (by omega) ⟨d,e,?_⟩
    intro n t
    cases n with
    | succ n => exact f n (by omega)
    | zero =>
      have u : opV3 c r (opV3 d k w) 0=0 := by
        unfold opV3
        rw [act242.swap]
        exact act242.zero249 d (fun i b₁ => h _ (by omega))
      cases r with
      | zero => exact (Int.mul_eq_zero.mp u).resolve_left g
      | succ r =>
        exact act242.first259 g u (fun i w₀ => by rw [show 0+1+i=i+1 by omega];exact f i (by omega))

theorem lawV3.strip (h : lawV3 w c r N) (e : c r≠0) :
    ∃ t≤r, ∃ j≤r, ∃ b : vecV3, b j≠0 ∧ b 0≠0 ∧ lawV3 (fun i => w (t+i)) b j N := by
  induction r generalizing w c with
  | zero => exact ⟨0,by omega,0,by omega,c,e,e,by simpa using h⟩
  | succ r ih =>
    by_cases f : c 0=0
    · let d := fun i => c (i+1)
      have a : lawV3 (fun i => w (1+i)) d r N := by
        intro n u
        have j := h n u
        rw [opV3,act242.front259,f,Int.zero_mul,Int.add_zero] at j
        simp only [Nat.add_comm 1,opV3,act242.shift]
        exact j
      obtain ⟨t,l,k,v,b,q,z,g⟩ := ih a e
      refine ⟨1+t,by omega,k,by omega,b,q,z,?_⟩
      simpa only [Nat.add_assoc] using g
    exact ⟨0,by omega,r+1,by omega,c,e,f,by simpa using h⟩

end Collatz

/- 子式上界与本原系数 -/

namespace Collatz
variable {w c : vecV3} {p r N T k U B : Nat}

theorem pick231.boundV3 {w : vecV3} {l : List Nat} {f : List Nat → Int}
    (a : ∀ i∈l, (w i).natAbs≤B)
    (b : ∀ t : List Nat, t.length+1=l.length → (∀ i∈t, i∈l) → (f t).natAbs≤U) :
    (pick231 w f l).natAbs≤l.length*(B*U) := by
  induction l generalizing f with
  | nil => simp [pick231]
  | cons i l ih =>
    rw [pick231,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    apply Nat.add_le_add
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (a i (by simp)) (b l rfl (fun _ q => List.mem_cons_of_mem _ q))
    exact ih (fun _ q => a _ (List.mem_cons_of_mem _ q)) (fun t v g =>
      b (i::t) (by simp only [List.length_cons];omega) (by
        intro j h
        rcases List.mem_cons.mp h with rfl|u
        · simp
        exact List.mem_cons_of_mem _ (g j u)))

theorem det231.boundV3 {F : Nat → Nat → Int} {l t : List Nat}
    (e : l.length=t.length) (a : l.length≤p)
    (b : ∀ i∈l, ∀ j∈t, (F i j).natAbs≤B) :
    (det231 F l t).natAbs≤(p*B)^l.length := by
  induction l generalizing t with
  | nil => cases t <;> simp [det231]
  | cons i l ih =>
    rw [det231,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    have r : t.length≤p := by omega
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ r)
    apply pick231.boundV3 (b i (by simp))
    intro u v h
    have z : l.length=u.length := by simp only [List.length_cons] at e;omega
    exact ih z (by simp only [List.length_cons] at a;omega)
      (fun j y k g => b j (List.mem_cons_of_mem _ y) k (h k g))

theorem minor268.capV3 {l : List Nat} (e : l.length=r) (v : r≤p)
    (b : ∀ i∈l, ∀ j<r, (w (i+j)).natAbs≤2^B) :
    (minor268 w r l).natAbs≤2^((p+B)*r) := by
  have s := det231.boundV3 (p:=p) (B:=2^B) (l:=l) (t:=List.range r) (F:=row267 w)
    (by simp [e]) (by omega) (fun i t j a => b i t j (List.mem_range.mp a))
  rw [e] at s
  rw [Nat.pow_mul,Nat.pow_add]
  exact Nat.le_trans s (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self : p<2^p))) _)

def primitiveV3 (c : vecV3) (r : Nat) :=
  ∀ g : Nat, 0<g → (∀ i≤r, g ∣ (c i).natAbs) → g≤1

theorem depV3.primitive (h : depV3 w r N) :
    ∃ c : vecV3, c r≠0 ∧ lawV3 w c r N ∧ primitiveV3 c r := by
  obtain ⟨c,e,y⟩ := h
  suffices ∀ m, ∀ b : vecV3, (b r).natAbs=m → b r≠0 → lawV3 w b r N →
      ∃ a : vecV3, a r≠0 ∧ lawV3 w a r N ∧ primitiveV3 a r from this _ c rfl e y
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro b u t h₁
    by_cases a : primitiveV3 b r
    · exact ⟨b,t,h₁,a⟩
    have ex : ∃ g : Nat, 1<g ∧ ∀ i≤r, g ∣ (b i).natAbs := by
      apply Classical.byContradiction
      intro f
      exact a (fun g _ h₂ => Nat.le_of_not_gt (fun z => f ⟨g,z,h₂⟩))
    obtain ⟨g,l,z⟩ := ex
    have dz : ∀ i≤r, (g:Int) ∣ b i := fun i q => Int.natAbs_dvd_natAbs.mp (z i q)
    let d := fun i => b i/(g:Int)
    have v : (g:Int)*d r=b r := Int.mul_ediv_cancel' (dz r (by omega))
    have w₁ := congrArg Int.natAbs v
    rw [Int.natAbs_mul,Int.natAbs_natCast,u] at w₁
    have b₁ : d r≠0 := by intro o; rw [o,Int.mul_zero] at v; exact t v.symm
    have y₁ := Nat.mul_lt_mul_of_pos_right l (Int.natAbs_pos.mpr b₁)
    rw [Nat.one_mul,w₁] at y₁
    apply ih _ y₁ d rfl b₁
    intro n g₁
    have eq : (g:Int)*opV3 d r w n=opV3 b r w n := by
      have aux : ∀ j≤r, (g:Int)*opV3 d j w n=opV3 b j w n := by
        intro j
        induction j with
        | zero =>
          intro o
          change (g:Int)*(d 0*w n)=b 0*w n
          rw [←Int.mul_assoc,show (g:Int)*d 0=b 0 from Int.mul_ediv_cancel' (dz 0 o)]
        | succ j ih₂ =>
          intro o
          rw [opV3,opV3,act242.end259,act242.end259,Int.mul_add,←Int.mul_assoc,
            show (g:Int)*d (j+1)=b (j+1) from Int.mul_ediv_cancel' (dz _ o),ih₂ (by omega)]
      exact aux _ (by omega)
    rw [h₁ n g₁] at eq
    exact (Int.mul_eq_zero.mp eq).resolve_left (by omega)

theorem primitiveV3.peel (h : primitiveV3 c r) (e : c r≠0) {D : Nat}
    (a : ∀ i≤r, (c r).natAbs ∣ D*(c i).natAbs) : (c r).natAbs ∣ D := by
  let L := (c r).natAbs
  let g := L.gcd D
  have hg : 0<g := Nat.gcd_pos_of_pos_left D (Int.natAbs_pos.mpr e)
  have l : g*(L/g)=L := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have d : g*(D/g)=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have b : 0<L/g := by
    have : 0<L := Int.natAbs_pos.mpr e
    by_cases y : L/g=0
    · rw [y,Nat.mul_zero] at l;omega
    exact Nat.pos_of_ne_zero y
  have v : L/g≤1 := by
    apply h _ b
    intro i u
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [l,←Nat.mul_assoc,d]
    exact a i u
  rw [show L/g=1 by omega,Nat.mul_one] at l
  change L ∣ D
  rw [←l]
  exact Nat.gcd_dvd_right _ _

end Collatz

/- 迭代子式估计 -/

namespace Collatz
variable {w c : vecV3} {p r N T k U B i : Nat}

theorem primitiveV3.raise (h : primitiveV3 c r) (e : c r≠0) {A D : Nat}
    (s : A ∣ D) (a : ∀ i≤r, A*(c r).natAbs ∣ D*(c i).natAbs) :
    A*(c r).natAbs ∣ D := by
  by_cases z : A=0
  · rw [z,Nat.zero_mul];rwa [z] at s
  obtain ⟨d,rfl⟩ := s
  apply Nat.mul_dvd_mul_left
  apply h.peel e
  intro i t
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero z)
  rw [←Nat.mul_assoc]
  exact a i t

theorem primitiveV3.iterate (h : primitiveV3 c (r+1)) (e : c (r+1)≠0)
    (g : lawV3 w c (r+1) N)
    (b : ∀ l : List Nat, l.length=r+1 → (∀ j∈l, j≤N) → (minor268 w (r+1) l).natAbs≤U)
    (i₀ : i≤r+1) (nz : c i≠0) (a : k≤N) :
    ∀ l : List Nat, l.length=r+1 → (∀ j∈l, j+k≤N) →
      (c (r+1)).natAbs^k ∣ (minor268 w (r+1) l).natAbs ∧
      (c i).natAbs^k*(minor268 w (r+1) l).natAbs≤
        ((c (r+1)).natAbs*2^(r+1))^k*U := by
  induction k with
  | zero =>
    intro l v t
    simpa using b l v t
  | succ k ih =>
    let L := (c (r+1)).natAbs
    let I := (c i).natAbs
    let Q := (L*2^(r+1))^k*U
    have pos : 0<I^k := Nat.pow_pos (Int.natAbs_pos.mpr nz)
    have step : ∀ l : List Nat, l.length=r+1 → (∀ j∈l, j≤N-k) →
        (↑(L^k):Int) ∣ minor268 w (r+1) l ∧ (minor268 w (r+1) l).natAbs≤Q/I^k := by
      intro l v t
      have u := ih (by omega) l v (fun j a₁ => by have := t _ a₁;omega)
      exact ⟨Int.natAbs_dvd_natAbs.mp u.1,(Nat.le_div_iff_mul_le pos).mpr
        (by rw [Nat.mul_comm];exact u.2)⟩
    intro l v t
    have shift (j : Nat) (y : j≤r+1) :
        ∃ d : Nat, L^k ∣ d ∧ I^k*d≤2^(r+1)*Q ∧
          L*d=(minor268 w (r+1) l).natAbs*(c j).natAbs := by
      obtain ⟨f,m,q,s⟩ := weight294 (c:=c) (N:=N-k) (p:=r) (w:=w) (A:=↑(L^k)) (U:=Q/I^k)
        (fun n u => g n (by omega)) step l v (fun n u => by have := t n u;omega) j y
      refine ⟨f.natAbs,Int.natAbs_dvd_natAbs.mpr m,?_,?_⟩
      · apply Nat.le_trans (Nat.mul_le_mul_left _ q)
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      have z := congrArg Int.natAbs s
      rw [Int.natAbs_mul,Int.natAbs_mul] at z
      exact z
    constructor
    · rw [Nat.pow_succ]
      apply h.raise e (ih (by omega) l v (fun j u => by have := t _ u;omega)).1
      intro j u
      obtain ⟨d,m,_,s⟩ := shift j u
      rw [←s,Nat.mul_comm (L^k)]
      exact Nat.mul_dvd_mul_left _ m
    obtain ⟨d,_,m,s⟩ := shift i i₀
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (c i).natAbs,←s,Nat.mul_left_comm,
        Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ m

theorem depV3.small (h : depV3 w r N) (m : leastV3 w r T)
    (a : 0<k) (s : T+k≤N) (b : ∀ n≤N+r, (w n).natAbs≤2^B)
    (u : (r+B)*r≤p*k) :
    ∃ c : vecV3, c r≠0 ∧ lawV3 w c r N ∧ ∀ i≤r, (c i).natAbs≤2^(r+p) := by
  cases r with
  | zero =>
    obtain ⟨c,e,g⟩ := h
    refine ⟨fun _ => 1,by decide,?_,?_⟩
    · intro n y
      have v : w n=0 := (Int.mul_eq_zero.mp (g n y)).resolve_left e
      change 1*w n=0
      rw [v,Int.mul_zero]
    intro i _
    exact Nat.pow_pos (by decide)
  | succ r =>
    obtain ⟨c,e,g,f⟩ := h.primitive
    refine ⟨c,e,g,?_⟩
    intro i y
    by_cases z : c i=0
    · rw [z];exact Nat.zero_le _
    have cap : ∀ l : List Nat, l.length=r+1 → (∀ j∈l, j≤N) →
        (minor268 w (r+1) l).natAbs≤2^(p*k) := by
      intro l v t
      apply Nat.le_trans (minor268.capV3 (B:=B) v (Nat.le_refl _) _)
        (Nat.pow_le_pow_right (by decide) u)
      intro j h₁ d m₁
      exact b _ (by have := t j h₁;omega)
    obtain ⟨l,v,t,o⟩ := m.pivot
    obtain ⟨j,w₁⟩ := f.iterate e g cap y z (k:=k) (by omega) l v
      (fun n a₁ => by have := t n a₁;omega)
    have r₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr o) j
    have r₂ := Nat.le_trans (Nat.mul_le_mul_left ((c i).natAbs^k) r₁) w₁
    rw [Nat.mul_pow,Nat.mul_comm ((c i).natAbs^k),Nat.mul_assoc,Nat.pow_mul 2 p,
      ←Nat.mul_pow (2^(r+1)) (2^p),←Nat.pow_add] at r₂
    exact (Nat.pow_le_pow_iff_left (by omega : k≠0)).mp
      (Nat.le_of_mul_le_mul_left r₂ (Nat.pow_pos (Int.natAbs_pos.mpr e)))

end Collatz

/- 整数算子乘法与伪除法 -/

namespace Collatz
variable {c a w z b : vecV3} {p r t T N : Nat}

theorem opV3.mix (a c : vecV3) (x y : Int) (w : vecV3) (n r : Nat) :
    opV3 (fun i => x*a i+y*c i) r w n=x*opV3 a r w n+y*opV3 c r w n := by
  induction r with
  | zero => simp only [opV3,act242,form242]; grind
  | succ r ih =>
    unfold opV3 at *
    rw [act242.end259,act242.end259,act242.end259,ih]
    grind

theorem opV3.put (a : vecV3) (x : Int) (w : vecV3) (n r : Nat) :
    opV3 (fun i => if i≤r then a i else x) (r+1) w n=x*w (n+(r+1))+opV3 a r w n := by
  rw [opV3,act242.end259,ite_eq_right (by omega),opV3,act242,act242,
    form242.agree (d:=a) _ _ (fun i u => ite_eq_left u)]


theorem opV3.product (a b : vecV3) (r t : Nat) :
    ∃ d : vecV3, d (r+t)=b t*a r ∧ ∀ w n, opV3 d (r+t) w n=opV3 b t (opV3 a r w) n := by
  induction t with
  | zero =>
    refine ⟨fun i => b 0*a i+0*a i,by simp,?_⟩
    intro w n
    rw [Nat.add_zero,opV3.mix,Int.zero_mul,Int.add_zero]
    rfl
  | succ t ih =>
    obtain ⟨d,_,g⟩ := ih
    obtain ⟨f,u,v⟩ := act242.pad249 a r (t+1)
    let d' := fun i => if i≤r+t then d i else (0:Int)
    refine ⟨fun i => b (t+1)*f i+1*d' i,?_,?_⟩
    · have y : d' (r+(t+1))=0 := ite_eq_right (by omega)
      dsimp only
      rw [u,y,Int.mul_zero,Int.add_zero]
    intro w n
    rw [opV3.mix,Int.one_mul]
    have s : opV3 f (r+(t+1)) w n=opV3 a r w (n+(t+1)) := v w n
    rw [s,show r+(t+1)=r+t+1 by omega]
    unfold d'
    rw [opV3.put,Int.zero_mul,Int.zero_add,g]
    exact (act242.end259 _ _ _ _).symm

theorem opV3.divide (e : a r≠0) (v : leastV3 z r T) (g : lawV3 z a r (T+t))
    (h : lawV3 z c (r+t) T) :
    ∃ u : Int, u≠0 ∧ ∃ b : vecV3, (c (r+t)≠0 → b t≠0) ∧
      ∀ w n, u*opV3 c (r+t) w n=opV3 b t (opV3 a r w) n := by
  induction t generalizing c with
  | zero =>
    let d := fun i => a r*c i+(-c r)*a i
    have top : d r=0 := by unfold d;grind
    have y : lawV3 z d r T := by
      intro n s
      have f : opV3 c r z n=0 := h n s
      unfold d
      rw [opV3.mix,f,g n (by omega),Int.mul_zero,Int.mul_zero,Int.add_zero]
    have all : ∀ w n, opV3 d r w n=0 := by
      intro w n
      by_cases j : ∃ i≤r, d i≠0
      · obtain ⟨q,l,m,k⟩ := act242.trim249 j
        have u : q≠r := by intro s;subst q;exact m top
        refine False.elim (v q (by omega) ⟨d,m,?_⟩)
        intro i s
        rw [opV3,←k]
        exact y i s
      have eq : ∀ i≤r, d i=0 := fun i l => Classical.byContradiction (fun f => j ⟨i,l,f⟩)
      have f : ∀ i≤r, opV3 d i w n=0 := by
        intro i
        induction i with
        | zero => intro o; change d 0*w n=0;rw [eq 0 o,Int.zero_mul]
        | succ i ih =>
          intro o
          rw [opV3,act242.end259,eq _ o,Int.zero_mul,Int.zero_add]
          exact ih (by omega)
      exact f _ (by omega)
    refine ⟨a r,e,fun _ => c r,fun l => l,?_⟩
    intro w n
    have f := all w n
    unfold d at f
    rw [opV3.mix] at f
    change a r*opV3 c r w n=c r*opV3 a r w n
    grind
  | succ t ih =>
    obtain ⟨f,u,k⟩ := act242.pad249 a r (t+1)
    let d := fun i => a r*c i+(-c (r+(t+1)))*f i
    have top : d (r+t+1)=0 := by
      unfold d
      rw [show r+t+1=r+(t+1) by omega,u]
      grind
    have eq (w : vecV3) (n : Nat) : opV3 d (r+t) w n =
        a r*opV3 c (r+(t+1)) w n+(-c (r+(t+1)))*opV3 a r w (n+(t+1)) := by
      have z₀ := act242.end259 d w n (r+t)
      rw [top,Int.zero_mul,Int.zero_add] at z₀
      rw [opV3,←z₀,show r+t+1=r+(t+1) by omega]
      have o : opV3 f (r+(t+1)) w n=opV3 a r w (n+(t+1)) := k w n
      change opV3 (fun i => a r*c i+(-c (r+(t+1)))*f i) (r+(t+1)) w n=_
      rw [opV3.mix,o]
    have l : lawV3 z d (r+t) T := by
      intro n y
      rw [eq,h n y,g _ (by omega),Int.mul_zero,Int.mul_zero,Int.add_zero]
    obtain ⟨j,o,b,_,m⟩ := ih (g.cut (by omega)) l
    refine ⟨j*a r,Int.mul_ne_zero o e,fun i => if i≤t then b i else j*c (r+(t+1)),?_,?_⟩
    · intro s
      dsimp only
      rw [ite_eq_right (by omega)]
      exact Int.mul_ne_zero o s
    intro w n
    rw [opV3.put,←m,eq]
    grind

theorem leastV3.transfer (l : leastV3 w p T) (e : b t≠0) (s : t+r≤p) :
    leastV3 (opV3 b t w) r T := by
  rintro j a₁ ⟨d,k,h⟩
  obtain ⟨f,y,u⟩ := opV3.product b d t j
  apply l (t+j) (by omega)
  refine ⟨f,by rw [y];exact Int.mul_ne_zero k e,?_⟩
  intro n v
  rw [u];exact h n v

end Collatz

/- 任意行集子式的平移 -/

namespace Collatz

theorem det231.rotateV3 {α β : Type} (M : α → β → Int) (v u : List α) (a : α) (l : List β) :
    (det231 M (v++(u++[a])) l).natAbs = (det231 M (v++a::u) l).natAbs := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    have e := ih (v++[b])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e
    rw [List.cons_append,e,det231.swap,Int.natAbs_neg]

theorem frame231.minorV3 (w : vecV3) (r : Nat) (l : List Nat) :
    frame231 ((List.range r).map (row267 w)) l = minor268 w r l := by
  rw [frame231,det231.map,minor268,det231.transpose (row267 w)]
  have a : (fun i j => row267 w j i) = row267 w := by
    funext i j
    simp only [row267,Nat.add_comm j i]
  rw [a]

theorem opV3.slide (c w : vecV3) (r n t : Nat) :
    opV3 c r (fun i => w (t+i)) n = opV3 c r w (t+n) := by
  have e : (fun i => w (t+i)) = fun i => w (i+t) := by
    funext i;rw [Nat.add_comm]
  rw [e,opV3,act242.shift,Nat.add_comm n t]

def delV3 (w : vecV3) (r : Nat) (l : List Nat) (t : Nat) :=
  (minor268 (fun i => w (t+i)) r l).natAbs

variable {w c : vecV3} {r N p : Nat} {l : List Nat}

theorem opV3.front (w c : vecV3) (r : Nat) (e : ∀ j, 0<j → j≤r → w j=0) :
    opV3 c r w 0=c 0*w 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [opV3,act242.end259,Nat.zero_add,e _ (by omega) (by omega),
      Int.mul_zero,Int.zero_add]
    exact ih (fun j a b => e j a (by omega))

theorem lawV3.step (h : lawV3 w c (r+1) N) (t : Nat) (e : ∀ i∈l, t+i<N) :
    (c (r+1)).natAbs*delV3 w (r+1) l (t+1)=(c 0).natAbs*delV3 w (r+1) l t := by
  let y := fun i => w (t+i)
  let U := (List.range r).map (fun j => row267 y (j+1))
  let F := fun j => tail267 U l (row267 y j)
  have v : opV3 c (r+1) F 0=0 := by
    rw [opV3,show F=(fun j => tail267 U l (row267 y j)) from rfl,←tail267.act]
    apply tail267.null294
    intro i b
    change opV3 c (r+1) (fun j => w (t+j)) i=0
    rw [opV3.slide,h _ (e i b)]
  have a : opV3 c r F 0=c 0*F 0 := by
    apply opV3.front
    intro j q g
    apply tail267.dup
    exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by
      simp only [show j-1+1=j by omega]⟩
  have b : (F 0).natAbs=delV3 w (r+1) l t := by
    have f := det231.rotateV3 (fun z : Nat → Int => z) [] U (row267 y 0) l
    rw [List.nil_append,List.nil_append] at f
    change (tail267 U l (row267 y 0)).natAbs=(minor268 y (r+1) l).natAbs
    rw [tail267,frame231,f,←frame231.minorV3,List.range_succ_eq_map,List.map_cons,
      List.map_map]
    rfl
  have d : (F (r+1)).natAbs=delV3 w (r+1) l (t+1) := by
    let z := fun i => w (t+1+i)
    have m : row267 z=(fun j => row267 y (j+1)) := by
      funext i j
      unfold row267 z y
      congr 1;omega
    change (tail267 U l (row267 y (r+1))).natAbs=(minor268 z (r+1) l).natAbs
    rw [tail267,←frame231.minorV3,List.range_succ,List.map_append,m]
    rfl
  unfold opV3 at a v
  rw [act242.end259,Nat.zero_add,a] at v
  have f : c (r+1)*F (r+1) = -(c 0*F 0) := by omega
  rw [←d,←b,←Int.natAbs_mul,←Int.natAbs_mul,f,Int.natAbs_neg]

theorem lawV3.steps (h : lawV3 w c r N) (hr : 0<r)
    (e : ∀ i∈l, i<p) {n : Nat} (s : n+p≤N) :
    (c r).natAbs^n*delV3 w r l n=(c 0).natAbs^n*delV3 w r l 0 := by
  cases r with
  | zero => omega
  | succ r =>
    induction n with
    | zero => rfl
    | succ n ih =>
      have g := h.step (l:=l) n (fun i b => by have := e i b;omega)
      rw [Nat.pow_succ,Nat.mul_assoc,g,Nat.mul_left_comm,ih (by omega),
        Nat.pow_succ',Nat.mul_assoc]

end Collatz

/- 奇因子与二幂整除 -/

namespace Collatz

theorem det231.factorV3 (M F : Nat → Nat → Int) (v : Nat → Nat)
    (h : ∀ i j, M i j=↑(v i)*F i j) (l r : List Nat) :
    det231 M l r=↑((l.map v).prod)*det231 F l r := by
  induction l generalizing r with
  | nil => cases r <;> simp [det231]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Int.natCast_mul,det231,det231]
    have a := pick231.value (M i) (det231 F l) (det231 F l) (det231 M l)
      ↑((l.map v).prod) 0 (fun t => by rw [ih,Int.zero_mul,Int.add_zero]) r
    have b := pick231.weights (M i) (F i) (F i) (det231 F l) ↑(v i) 0
      (fun j => by rw [h,Int.zero_mul,Int.add_zero]) r
    rw [a,b,Int.zero_mul,Int.add_zero,Int.zero_mul,Int.add_zero]
    ac_rfl

def oddV3 (x t : Nat) : vecV3 := fun i => ↑(3^grade x (t+i):Nat)
def highV3 (x t : Nat) : vecV3 := fun i => ↑(rise262 x (t+i))

variable {r p x t n : Nat} {l : List Nat}

theorem pow3V3 {i j : Nat} (a : i≤j) : 3^i≤2^(2*j) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) a) (Nat.pow_le_pow_left (by decide) _)

theorem oddV3.factor (x t n : Nat) (e : l.length=r) (a : r≤p) :
    ∃ u v : Nat, Nat.Coprime 2 u ∧ v≤2^((3*p)*r) ∧
      delV3 (oddV3 x t) r l n=u*v := by
  let I := fun i => t+(n+i)
  let G := fun i => 3^grade x (I i)
  let F : Nat → Nat → Int := fun i j => ↑(3^grade (run x (I i)) j:Nat)
  have g : ∀ i j, row267 (fun k => oddV3 x t (n+k)) i j=↑(G i)*F i j := by
    intro i j
    dsimp only [row267,oddV3,G,I,F]
    rw [show t+(n+(i+j))=t+(n+i)+j by omega,grade_add,Nat.pow_add,Int.natCast_mul]
  refine ⟨(l.map G).prod,(det231 F l (List.range r)).natAbs,?_,?_,?_⟩
  · suffices ∀ m : List Nat, Nat.Coprime 2 (m.map G).prod from this l
    intro m
    induction m with
    | nil => exact (by decide : Nat.Coprime 2 1)
    | cons i m ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) ih
  · have b := det231.boundV3 (F:=F) (p:=p) (B:=2^(2*p)) (l:=l) (t:=List.range r)
        (by simp [e]) (by omega) (by
          intro i _ j k
          have := List.mem_range.mp k
          exact pow3V3 (Nat.le_trans (grade_le _ _) (by omega)))
    rw [e] at b
    rw [show 3*p=p+2*p by omega,Nat.pow_mul 2 (p+2*p),Nat.pow_add]
    exact Nat.le_trans b (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self))) _)
  rw [delV3,minor268,det231.factorV3 _ F G g,Int.natAbs_mul]
  rfl

theorem delV3.dvd {w : vecV3} (e : l.length=r) (s : ∀ i, (↑(2^n:Nat):Int) ∣ w (n+i)) :
    2^(n*r) ∣ delV3 w r l n := by
  let M := row267 (fun i => w (n+i))
  let F := fun i j => M i j / ↑(2^n:Nat)
  let G := fun _ : Nat => 2^n
  have g : ∀ i j, M i j = ↑(G i)*F i j := fun i j =>
    (Int.mul_ediv_cancel' (s (i+j))).symm
  have v : ∀ m : List Nat, (m.map G).prod=(2^n)^m.length := by
    intro m
    induction m with
    | nil => simp
    | cons i m ih =>
      rw [List.map_cons,List.prod_cons,ih,List.length_cons,Nat.pow_succ']
  rw [delV3,minor268,det231.factorV3 M F G g,Int.natAbs_mul,v,e,Nat.pow_mul]
  exact Nat.dvd_mul_right _ _

theorem highV3.dvd (x t n : Nat) (b : vecV3) (s i : Nat) :
    (↑(2^n:Nat):Int) ∣ opV3 b s (highV3 x t) (n+i) := by
  apply act242.div270
  intro j _
  apply Int.dvd_mul_of_dvd_right
  rw [highV3,rise262,Int.natCast_mul]
  apply Int.dvd_mul_of_dvd_left
  rw [show t+(n+i+j)=n+(t+i+j) by omega,Nat.pow_add,Int.natCast_mul]
  exact Int.dvd_mul_right _ _

end Collatz

/- 共用递推式的两个子式 -/

namespace Collatz
variable {r p x t n N M : Nat} {w z c : vecV3} {l m : List Nat}

theorem delV3.origin (w : vecV3) (r : Nat) (l : List Nat) :
    delV3 w r l 0=(minor268 w r l).natAbs := by
  simp only [delV3,Nat.zero_add]

theorem lawV3.compare (a : lawV3 z c r M) (b : lawV3 w c r N)
    (e : c r≠0) (g : 0<r) (u : ∀ i∈l, i<p) (v : ∀ i∈m, i<p)
    (y : n+p≤M) (q : 2*n+p≤N) :
    delV3 w r m 0*(delV3 z r l n)^2=delV3 w r m (2*n)*(delV3 z r l 0)^2 := by
  have s := a.steps g u y
  have d := b.steps g v q
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=2*n) (Int.natAbs_pos.mpr e))
  rw [←Nat.mul_assoc _ (delV3 w r m (2*n)),d,Nat.mul_comm 2 n,Nat.pow_mul,Nat.pow_mul,
    Nat.mul_left_comm _ (delV3 w r m 0),←Nat.mul_pow,s,Nat.mul_pow]
  ac_rfl

theorem lawV3.limit (a : lawV3 (oddV3 x t) c r M) (b : lawV3 w c r N)
    (e : c r≠0) (f : c 0≠0) (g : 0<r) (o : r≤p)
    (u : leastV3 (oddV3 x t) r p) (v : leastV3 w r p)
    (y : n+p≤M) (q : 2*n+p≤N)
    (d : ∀ i, (↑(2^(2*n):Nat):Int) ∣ w (2*n+i))
    {K : Nat} (h : ∀ i<2*p, (w i).natAbs≤2^K) :
    2*n≤K+7*p := by
  obtain ⟨l,el,ul,vl⟩ := u.pivot
  obtain ⟨m,em,um,vm⟩ := v.pivot
  have eq := a.compare b e g ul um y q
  have dz : 0<delV3 (oddV3 x t) r l n := by
    have j := a.steps g ul y
    rw [delV3.origin] at j
    have k := Nat.mul_pos (Nat.pow_pos (n:=n) (Int.natAbs_pos.mpr f)) (Int.natAbs_pos.mpr vl)
    rw [←j] at k
    exact Nat.pos_of_mul_pos_left k
  obtain ⟨A,B,cop,hb,ee⟩ := oddV3.factor x t n el o
  rw [ee] at dz eq
  have db := Nat.pos_of_mul_pos_left dz
  rw [Nat.mul_pow,Nat.mul_left_comm] at eq
  have div := Nat.dvd_trans (delV3.dvd em d) (Nat.dvd_mul_right _ ((delV3 (oddV3 x t) r l 0)^2))
  rw [←eq] at div
  have d₀ := ((cop.pow_right 2).pow_left (2*n*r)).dvd_of_dvd_mul_left div
  rw [delV3.origin] at d₀
  have lo := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr vm) (Nat.pow_pos db)) d₀
  have hi := minor268.capV3 (w:=w) (B:=K) em o (fun i j k t₁ =>
    h _ (by have := um i j;omega))
  have t₀ := Nat.le_trans lo (Nat.mul_le_mul hi (Nat.pow_le_pow_left hb 2))
  rw [←Nat.pow_mul,←Nat.pow_add,show (p+K)*r+3*p*r*2=(K+7*p)*r by
    rw [Nat.mul_comm (3*p*r) 2];simp only [Nat.add_mul,Nat.mul_assoc];omega] at t₀
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp t₀) g

end Collatz

/- 有限行上的系数界与乘子分离 -/

namespace Collatz
variable {w c : vecV3} {x p t r n N k a H B : Nat}

theorem depV3.budget (h : depV3 w r N) (m : leastV3 w r p)
    (g : 0<n) (s : p+n≤N) (v : r≤p) (y : p≤n)
    (b : ∀ i≤N+r, (w i).natAbs≤2^(a*n)) :
    ∃ c : vecV3, c r≠0 ∧ lawV3 w c r N ∧ ∀ i≤r, (c i).natAbs≤2^((a+2)*p) := by
  have eq : (a+1)*n*p=(a+1)*p*n := by ac_rfl
  have e : (r+a*n)*r≤(a+1)*p*n := by
    rw [←eq,Nat.add_mul a 1 n,Nat.one_mul]
    exact Nat.mul_le_mul (by omega) v
  obtain ⟨d,o,l,u⟩ := h.small m g s b e
  refine ⟨d,o,l,fun i j => Nat.le_trans (u i j) (Nat.pow_le_pow_right (by decide) ?_)⟩
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem opV3.bound (e : r≤p) (u : ∀ i≤r, (c i).natAbs≤2^H)
    (b : ∀ i≤r, (w (n+i)).natAbs≤2^B) :
    (opV3 c r w n).natAbs≤2^(p+H+B) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  have g : r+1≤2^p := Nat.le_trans (Nat.succ_le_succ e) Nat.lt_two_pow_self
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ g)
  apply act242.term270
  intro j h
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (u j h) (b j h)

theorem highV3.local (b : x≤2^k) (s : k+2*(t+n)≤B) :
    (highV3 x t n).natAbs≤2^B :=
  Nat.le_trans (rise262.size270 b (t+n)) (Nat.pow_le_pow_right (by decide) s)

theorem oddV3.local (x : Nat) (s : 2*(t+n)≤B) :
    (oddV3 x t n).natAbs≤2^B :=
  Nat.le_trans (pow3V3 (grade_le x (t+n))) (Nat.pow_le_pow_right (by decide) s)

theorem opV3.split (x n : Nat) (g : r≤p) (h : opV3 c r (asInt260 (rise262 x)) n=0)
    (u : ∀ i≤r, (c i).natAbs≤2^(9*p)) (b : 2^(n+12*p)<x) :
    opV3 c r (oddV3 x 0) n=0 := by
  unfold opV3 at h
  rw [rise262.form287] at h
  have j := (Int.mul_eq_zero.mp h).resolve_left (Int.pow_ne_zero (by decide))
  have eq : opV3 c r (asInt260 (multiplier229 x n)) 0=0 := by
    apply Classical.byContradiction
    intro e
    have v := opV3.bound (w:=asInt260 (offset229 x n)) (n:=0) (B:=2*p) g u
      (fun i hi => by
        rw [Nat.zero_add]
        exact Nat.le_trans (offset229.le287 _ _ _) (pow3V3 (by omega)))
    unfold opV3 at v e
    rw [show act242 c r 1 1 (asInt260 (offset229 x n)) 0=
        -(↑(run x n)*act242 c r 1 1 (asInt260 (multiplier229 x n)) 0) by omega,
      Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at v
    have f := Nat.le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr e)) v
    have z := Nat.le_trans (run.lower286 x n) (Nat.mul_le_mul_left _ f)
    rw [←Nat.pow_add,show n+(p+9*p+2*p)=n+12*p by omega] at z
    exact Nat.not_le_of_lt b z
  have f : (fun i => oddV3 x 0 (i+n)) =
      (fun i => (↑(3^grade x n:Nat):Int)*asInt260 (multiplier229 x n) i) := by
    funext i
    simp only [oddV3,Nat.zero_add,Nat.add_comm i n,grade_add,Nat.pow_add,
      Int.natCast_mul,asInt260,multiplier229]
  have y := act242.shift c (oddV3 x 0) r 1 1 0 n
  unfold opV3 at eq
  rw [f,act242.mul246,eq,Int.mul_zero,Nat.zero_add] at y
  exact y.symm

theorem lawV3.split (h : lawV3 (highV3 x t) c r N)
    (g : r≤p) (u : ∀ i≤r, (c i).natAbs≤2^(9*p))
    (s : t≤p) (b : 2^(n+15*p)<x) (v : n+2*p≤N) :
    lawV3 (oddV3 x t) c r (n+2*p) := by
  intro i y
  have a := h i (by omega)
  change opV3 c r (fun j => asInt260 (rise262 x) (t+j)) i=0 at a
  rw [opV3.slide] at a
  have e : oddV3 x t=(fun j => oddV3 x 0 (t+j)) := by
    funext j;simp only [oddV3,Nat.zero_add]
  rw [e,opV3.slide]
  exact opV3.split x (t+i) g a u (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (by omega)) b)

end Collatz

/- 消去余因子 -/

namespace Collatz

variable {w z c a : vecV3} {r s p n N M x t k j d : Nat}

theorem lawV3.quotient (h : lawV3 w c (r+s) N) (e : c (r+s)≠0)
    (g : lawV3 z c (r+s) M) (b : lawV3 z a r M) (u : a r≠0)
    (l : leastV3 z r p) (q : p+s≤M) :
    depV3 (opV3 a r w) s N := by
  obtain ⟨i,_,f,y,v⟩ := opV3.divide u l (b.cut q) (g.cut (by omega))
  refine ⟨f,y e,?_⟩
  intro m t₀
  rw [←v,h _ t₀,Int.mul_zero]

theorem oddV3.positive (h : lawV3 (oddV3 x t) a r M) (b : a r≠0) (v : 0<M) : 0<r := by
  cases r with
  | zero =>
    have e : a 0*oddV3 x t 0=0 := h 0 v
    have f : 0<(3:Nat)^grade x (t+0) := Nat.pow_pos (by decide)
    have q := (Int.mul_eq_zero.mp e).resolve_left b
    unfold oddV3 at q
    omega
  | succ => omega

theorem lawV3.residual (h : lawV3 (highV3 x t) c (r+s) (2*n+2*p)) (e : c (r+s)≠0)
    (l : leastV3 (highV3 x t) (r+s) p)
    (g : lawV3 (oddV3 x t) c (r+s) (n+2*p))
    (b : lawV3 (oddV3 x t) a r (n+2*p)) (u : a r≠0) (f : a 0≠0)
    (v : leastV3 (oddV3 x t) r p) (y : ∀ i≤r, (a i).natAbs≤2^(5*p))
    (j₀ : r+s≤p) (j₁ : t≤p) (j₃ : 40*p≤n)
    (lo : k+26*p<2*n) (hi : x≤2^k) :
    False := by
  have z := h.quotient e g b u v (by omega)
  have m := l.transfer (r:=s) u (by omega)
  have cap : ∀ i≤2*n+2*p+s, (opV3 a r (highV3 x t) i).natAbs≤2^(8*n) := by
    intro i w
    apply Nat.le_trans (opV3.bound (B:=7*n) (by omega : r≤p) y _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    intro j o
    exact highV3.local hi (by omega)
  obtain ⟨B,eB,hB,yB⟩ := z.budget (n:=n) (a:=8) m (by omega)
    (by omega) (by omega) (by omega) cap
  have t₀ : lawV3 (opV3 B s (highV3 x t)) a r (2*n+2*p) := by
    intro i w
    unfold opV3
    rw [act242.swap]
    exact hB i w
  have w := l.transfer (r:=r) eB (by omega)
  have early : ∀ i<2*p, (opV3 B s (highV3 x t) i).natAbs≤2^(k+19*p) := by
    intro i m₀
    apply Nat.le_trans (opV3.bound (B:=k+8*p) (by omega : s≤p) yB _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    intro j o
    exact highV3.local hi (by omega)
  have o := b.limit t₀ u f (oddV3.positive b u (by omega)) (by omega)
    v w (by omega) (by omega) (highV3.dvd x t (2*n) B s) early
  omega

theorem lawV3.impossible (h : lawV3 (highV3 x t) c j (2*n+2*p))
    (e : c j≠0) (f : c 0≠0) (j₀ : j≤p) (j₁ : t≤p) (j₃ : 40*p≤n)
    (lo : k+26*p<2*n) (hi : x≤2^k) (big : 2^(n+15*p)<x) :
    False := by
  obtain ⟨d,dd,l,z⟩ := h.select e j₀ (by omega)
  obtain ⟨P,eP,hP,yP⟩ := z.budget (n:=n) (a:=7) l (by omega)
    (by omega) (by omega) (by omega) (fun i u => highV3.local hi (by omega))
  have fP := h.noHead f j₀ (by omega) (by omega) hP eP l
  have q := hP.split (by omega : d≤p) yP j₁ big (by omega)
  obtain ⟨r,rr,m,v⟩ := q.select eP (by omega : d≤p) (by omega)
  obtain ⟨a,ea,ha,ya⟩ := v.budget (n:=n) (a:=3) m (by omega)
    (by omega) (by omega) (by omega) (fun i u => oddV3.local x (by omega))
  have fa := q.noHead fP (by omega) (by omega) (by omega) ha ea m
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le rr
  exact hP.residual eP l q ha ea fa m ya (by omega) j₁ j₃ lo hi

end Collatz

/- 真实轨道的线性窗口 -/

namespace Collatz

variable {x p M K : Nat} {c : vecV3}

theorem rec260.startV3 (h : rec260 c p (M+1) (asInt260 (run x)))
    (v : 0<p) (b : x≤2^K) (u : K+32*p≤M) (e : c p≠0) :
    x≤2^(64*p) := by
  apply Nat.le_of_not_gt
  intro fail
  have z : x≠0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) fail)
  let k := x.log2+1
  have low : 64*p<k := by
    apply Nat.lt_of_not_ge
    intro g
    exact Nat.not_le_of_lt fail (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) g))
  have up : k≤K+1 := by
    have a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (Nat.le_trans (Nat.log2_self_le z) b)
    unfold k;omega
  let n := (k+28*p)/2
  have y : 2^(n+15*p)<x := by
    apply Nat.lt_of_lt_of_le _ (Nat.log2_self_le z)
    apply Nat.pow_lt_pow_right (by decide)
    unfold n k
    unfold k at low
    omega
  have e₁ : scaled262 c p p≠0 := by
    rw [scaled262,Nat.sub_self,Int.pow_zero,Int.mul_one];exact e
  have g : lawV3 (asInt260 (rise262 x)) (scaled262 c p) p (2*n+2*p) := by
    intro i a
    rw [opV3,scaled262.value,h i (by unfold n at a;omega),Int.mul_zero]
  obtain ⟨t,a,j,s,d,o,f,l⟩ := g.strip e₁
  exact lawV3.impossible (x:=x) (t:=t) (k:=k) l o f s a (by unfold n;omega)
    (by unfold n;omega) (Nat.le_of_lt Nat.lt_log2_self) y

theorem run.indepV3 (a : 2^(64*p)<x) (b : x≤2^K)
    (u : K+32*p≤M) :
    indep250 (run x) p 0 (M+1) := by
  intro c h i t
  apply Classical.byContradiction
  intro k
  obtain ⟨q,r,e,f⟩ := act242.trim249 ⟨i,t,k⟩
  have z : rec260 c q (M-p+q+1) (asInt260 (run x)) := by
    intro n w
    rw [←f]
    exact h n (by omega) (by omega)
  cases q with
  | zero =>
    have j := z 0 (by omega)
    have v₀ := (Int.mul_eq_zero.mp j).resolve_left e
    change (↑x:Int)=0 at v₀
    have : 0<(2:Nat)^(64*p) := Nat.pow_pos (by decide)
    omega
  | succ q =>
    have v := z.startV3 (by omega) b (by omega) e
    exact Nat.not_le_of_lt a (Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega)))

theorem run.squareV3 (a : 2^(64*p)<x) (b : x≤2^K)
    (u : K+32*p≤M) :
    ∃ n, n+2*p≤M ∧ sq259 (run x) p n := by
  have h : ∀ q t : Nat, q+t=p → indep250 (run x) q (0+t) (M+1-t) := by
    intro q t eq
    have up : run x t≤2^(t+K) := by
      rw [Nat.pow_add]
      exact Nat.le_trans (run256 x t) (Nat.mul_le_mul_left _ b)
    have lo : 2^(64*q)<run x t := by
      apply Nat.lt_of_not_ge
      intro h
      have w := Nat.le_trans (run.lower286 x t) (Nat.mul_le_mul_left _ h)
      rw [←Nat.pow_add] at w
      exact Nat.not_le_of_lt a (Nat.le_trans w (Nat.pow_le_pow_right (by decide) (by omega)))
    have v := run.indepV3 (M:=M-2*t) lo up (by omega)
    intro c hc
    apply v c
    intro n _ hn
    have e : (fun i => (↑(run (run x t) i):Int))=
        fun i => (↑(run x (i+t)):Int) := by
      funext i
      rw [Nat.add_comm i t,run_add]
    rw [e,act242.shift c (fun i => ↑(run x i))]
    exact hc _ (by omega) (by omega)
  obtain ⟨n,_,w,g⟩ := indep250.nestedV2 h
  exact ⟨n,by omega,g⟩

theorem run.linearV3 (a : 2^(64*p)<x) (b : x≤2^K) :
    ∃ n, n+2*p≤K+K/2 ∧ sq259 (run x) p n := by
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans (Nat.le_of_lt a) b)
  exact run.squareV3 a b (by omega)

end Collatz

/- 一般乘积法的障碍 -/

namespace Collatz

def pulseV3 (a : Nat) : vecV3 := fun i => if a ∣ i+1 then 1 else 0

def diffV3 (a : Nat) : vecV3 := fun i => if i=a then 1 else if i=0 then -1 else 0

theorem diffV3.value {a : Nat} (g : 0<a) (w : vecV3) (n : Nat) :
    opV3 (diffV3 a) a w n = w (n+a)-w n := by
  have b : ∀ j<a, opV3 (diffV3 a) j w n = -w n := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [opV3,act242,form242,diffV3,ite_eq_right (show 0≠a by omega),
        ↓reduceIte,Int.neg_one_mul]
    | succ j ih =>
      intro h
      have z : diffV3 a (j+1)=0 := by simp [diffV3,show j+1≠a by omega]
      rw [opV3,act242.end259,z,Int.zero_mul,Int.zero_add]
      exact ih (by omega)
  cases a with
  | zero => omega
  | succ a =>
    have f := b a (by omega)
    have e : diffV3 (a+1) (a+1)=1 := by simp [diffV3]
    unfold opV3 at f
    rw [opV3,act242.end259,f,e,Int.one_mul,Int.sub_eq_add_neg]

theorem pulseV3.law {a : Nat} (g : 0<a) (n : Nat) :
    opV3 (diffV3 a) a (pulseV3 a) n=0 := by
  rw [diffV3.value g,pulseV3,pulseV3,show n+a+1=n+1+a by omega]
  simp only [←Nat.dvd_add_iff_left (Nat.dvd_refl a),Int.sub_self]

theorem pulseV3.barrier {a : Nat} (g : 0<a) :
    (∃ c : vecV3, c (a+(a+1))=1 ∧
      ∀ i, opV3 c (a+(a+1)) (pulseV3 a) i=0 ∧
           opV3 c (a+(a+1)) (pulseV3 (a+1)) i=0) ∧
    (∀ i, i+1<a*(a+1) → pulseV3 a i*pulseV3 (a+1) i=0) ∧
    pulseV3 a (a*(a+1)-1)*pulseV3 (a+1) (a*(a+1)-1)=1 := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,e,h⟩ := opV3.product (diffV3 a) (diffV3 (a+1)) a (a+1)
    refine ⟨c,by simp [e,diffV3],?_⟩
    intro i
    constructor
    · rw [h,diffV3.value (by omega),pulseV3.law g,pulseV3.law g,Int.sub_self]
    rw [h,opV3,opV3,act242.swap]
    change opV3 (diffV3 a) a (opV3 (diffV3 (a+1)) (a+1) (pulseV3 (a+1))) i=0
    rw [diffV3.value g,pulseV3.law (by omega),pulseV3.law (by omega),Int.sub_self]
  · intro i b
    have cop : a.Coprime (a+1) :=
      Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left a (a+1))).mpr
        (Nat.gcd_dvd_right a (a+1)))
    by_cases f : a ∣ i+1
    · have z : ¬(a+1) ∣ i+1 := fun u => Nat.not_le_of_lt b
        (Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd f u))
      simp [pulseV3,z]
    simp [pulseV3,f]
  have y := Nat.mul_pos g (show 0<a+1 by omega)
  simp [pulseV3,show a*(a+1)-1+1=a*(a+1) by omega,Nat.dvd_mul_right,Nat.dvd_mul_left]

end Collatz

/- 二幂起点的精确窗口 -/

namespace Collatz

variable {K p M i n : Nat} {c : vecV3}

theorem run.dyadicV3 (a : i≤K) : run (2^K) i=2^(K-i) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run,ih (by omega),show K-i=K-(i+1)+1 by omega,Nat.pow_succ',T,
      Nat.mul_mod_right,ite_eq_left rfl,Nat.mul_div_cancel_left _ (by decide)]

theorem run.halfV3 (a : i<K) :
    2*(↑(run (2^K) (i+1)):Int)=↑(run (2^K) i) := by
  rw [run.dyadicV3 (by omega),run.dyadicV3 (by omega),
    show K-i=K-(i+1)+1 by omega,Nat.pow_succ',Int.natCast_mul]
  rfl

def shortV3 : vecV3 := fun j => if j=0 then -1 else if j=1 then 2 else 0

theorem shortV3.zero (a : i<K) (v : 0<p) :
    opV3 shortV3 p (asInt260 (run (2^K))) i=0 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [opV3,act242.end259]
    cases p with
    | zero =>
      change 2*(↑(run (2^K) (i+1)):Int)+(-1)*↑(run (2^K) i)=0
      rw [run.halfV3 a,Int.neg_one_mul];omega
    | succ p =>
      have z : shortV3 (p+1+1)=0 := by simp [shortV3]
      rw [z,Int.zero_mul,Int.zero_add]
      exact ih (by omega)

theorem run.lowerWindowV3 (v : 0<p) (u : M<K+p) :
    ¬indep250 (run (2^K)) p 0 (M+1) ∧
      ¬∃ n, n+2*p≤M ∧ sq259 (run (2^K)) p n := by
  have z : shortV3 0≠0 := by decide
  constructor
  · intro h
    exact z (h shortV3 (fun _ _ b => shortV3.zero (by omega) v) 0 (by omega))
  rintro ⟨m,b,h⟩
  exact z (h shortV3 (fun _ _ a => shortV3.zero (by omega) v) 0 (by omega))

theorem opV3.half (u : n+p<K) :
    2*opV3 c p (asInt260 (run (2^K))) (n+1)=opV3 c p (asInt260 (run (2^K))) n := by
  induction p with
  | zero =>
    change 2*(c 0*↑(run (2^K) (n+1)))=c 0*↑(run (2^K) n)
    rw [Int.mul_left_comm,run.halfV3 (by omega)]
  | succ p ih =>
    have h := ih (by omega)
    unfold opV3 at h ⊢
    rw [act242.end259,act242.end259,Int.mul_add,h,Int.mul_left_comm,
      show n+1+(p+1)=n+(p+1)+1 by omega]
    unfold asInt260
    rw [run.halfV3 u]

theorem run.firstSquareV3 (b : n+p=K) : sq259 (run (2^K)) p n := by
  induction p generalizing n with
  | zero =>
    intro c h i t
    have f := h n (by omega) (by omega)
    change c 0*↑(run (2^K) n)=0 at f
    rw [run.dyadicV3 (by omega),show K-n=0 by omega,Nat.pow_zero,
      Int.natCast_one,Int.mul_one] at f
    rwa [show i=0 by omega]
  | succ p ih =>
    intro c h i t
    have a := h n (by omega) (by omega)
    have a₁ := h (n+1) (by omega) (by omega)
    have e : run (2^K) K=1 := by rw [run.dyadicV3 (by omega),Nat.sub_self,Nat.pow_zero]
    have e₁ : run (2^K) (K+1)=2 := by rw [run,e];rfl
    rw [act242.end259,b,e,Int.natCast_one,Int.mul_one] at a
    rw [act242.end259,show n+1+(p+1)=K+1 by omega,e₁] at a₁
    have f := opV3.half (c:=c) (p:=p) (n:=n) (K:=K) (by omega)
    unfold opV3 asInt260 at f
    have z : c (p+1)=0 := by omega
    by_cases g : i=p+1
    · rwa [g]
    apply ih (n:=n+1) (by omega) c _ i (by omega)
    intro m r y
    have j := h m (by omega) (by omega)
    rwa [act242.end259,z,Int.zero_mul,Int.zero_add] at j

theorem run.exactWindowV3 (v : 0<p) (u : p≤K) :
    (∃ n, n+2*p≤M ∧ sq259 (run (2^K)) p n) ↔ K+p≤M := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun b => (run.lowerWindowV3 v b).2 h)
  intro h
  exact ⟨K-p,by omega,run.firstSquareV3 (by omega)⟩

end Collatz

/- 按位长取阶及一致窗口 -/

namespace Collatz

theorem run.bitRankV3 {x : Nat} (h : 1<x) :
    let K := x.log2+1
    let p := (K-2)/64
    ∃ n, n+2*p≤K+32*p ∧ sq259 (run x) p n := by
  dsimp only
  have v : 0<x.log2 := by
    apply Nat.lt_of_not_ge
    intro u
    have g : x<2^(x.log2+1) := Nat.lt_log2_self
    rw [show x.log2=0 by omega] at g
    omega
  apply run.squareV3 _ (Nat.le_of_lt Nat.lt_log2_self) (Nat.le_refl _)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
    (Nat.log2_self_le (by omega))

def coversV3 (p K M : Nat) :=
  ∀ x : Nat, 2^(64*p)<x → x≤2^K → ∃ n, n+2*p≤M ∧ sq259 (run x) p n

theorem run.uniformV3 {p K : Nat} (v : 0<p) (g : 64*p<K) :
    coversV3 p K (K+32*p) ∧ ∀ M, coversV3 p K M → K+p≤M := by
  refine ⟨fun _ a b => run.squareV3 a b (Nat.le_refl _),?_⟩
  intro M h
  exact (run.exactWindowV3 v (by omega : p≤K)).mp
    (h _ (Nat.pow_lt_pow_right (by decide) g) (Nat.le_refl _))

end Collatz

end OrbitRank
