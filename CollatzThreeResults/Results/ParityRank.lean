module

@[expose] public section
namespace ParityRank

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

-- 线性奇偶秩验证/ParityLinear.lean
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

theorem form242.agree {c d : Nat → Int} {p : Nat} (f : Nat → Int) (n : Nat)
    (h : ∀ j≤p, c j=d j) :
    form242 c 1 1 f n p=form242 d 1 1 f n p := by
  induction p with
  | zero => rw [form242,form242,h 0 (Nat.le_refl _)]
  | succ p ih =>
    rw [form242,form242,h _ (Nat.le_refl _),ih (fun j a => h j (by omega))]

end Collatz

namespace Collatz

theorem act242.shift (c f : Nat → Int) (p : Nat) (a b : Int) (n t : Nat) :
    act242 c p a b (fun i => f (i+t)) n=act242 c p a b f (n+t) := by
  have u := act242.linear c p a b 1 0 f f t n
  simpa only [Int.one_mul,Int.zero_mul,Int.add_zero] using u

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

def indep250 (z : Nat → Nat) (p L R : Nat) :=
  ∀ c : Nat → Int, (∀ n≥L, n+p<R → act242 c p 1 1 (fun i => ↑(z i)) n=0) →
    ∀ i≤p, c i=0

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

def rec260 (c : Nat → Int) (p N : Nat) (x : Nat → Int) :=
  ∀ n, n+p<N → act242 c p 1 1 x n=0

variable {p q t N : Nat} {c d b x y : Nat → Int}

end Collatz

namespace Collatz

def asInt260 (y : Nat → Nat) (i : Nat) : Int := y i

variable {N M p : Nat} {y z : Nat → Nat} {c : Nat → Int}

end Collatz

namespace Collatz

theorem upper_shifted (x i : Nat) : 2^i*(run x i+1) ≤ 3^i*(x+1) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have one : 2*(T (run x i)+1) ≤ 3*(run x i+1) := by unfold T; split <;> omega
    rw [run,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (3^i) 3,Nat.mul_assoc 3]
    have e := Nat.mul_le_mul_left (2^i) one
    rw [Nat.mul_left_comm (2^i) 3] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left 3 ih)

theorem five_scale {x B L i : Nat} (init : x+1 ≤ 2^B) (hi : i≤5*L) :
    run x i+1 ≤ 2^(3*L+B) := by
  have p := Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^5*2^3) L
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at p
  have compare : 3^i ≤ 2^i*2^(3*L) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=5*L-i))
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hi]
    have step := Nat.mul_le_mul_right (3^i) (Nat.pow_le_pow_left (by decide : 2≤3) (5*L-i))
    rw [←Nat.pow_add,Nat.sub_add_cancel hi] at step
    exact Nat.le_trans step p
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=i))
  rw [Nat.pow_add 2 (3*L),←Nat.mul_assoc]
  exact Nat.le_trans (upper_shifted x i) (Nat.mul_le_mul compare init)

end Collatz

namespace Collatz

theorem act242.mul246 (c y : Nat → Int) (p : Nat) (z : Int) (n : Nat) :
    act242 c p 1 1 (fun i => z*y i) n=z*act242 c p 1 1 y n := by
  have a := act242.linear c p 1 1 z 0 y y 0 n
  simpa only [Int.zero_mul,Int.add_zero,Nat.add_zero] using a

end Collatz

namespace Collatz

def even272 (x n : Nat) := 3^(n-grade x n)

def times272 (x n : Nat) := even272 x n*run x n

theorem even272.step (x n : Nat) :
    even272 x (n+1)=(if run x n%2=0 then 3 else 1)*even272 x n := by
  have v := grade_le x n
  unfold even272
  rw [grade]
  split
  · rename_i l
    rw [l,Nat.add_zero (grade x n),show n+1-grade x n=n-grade x n+1 by omega,Nat.pow_succ']
  · rename_i l
    rw [show run x n%2=1 by omega,Nat.one_mul,show n+1-(grade x n+1)=n-grade x n by omega]

theorem even272.odd (x n : Nat) : even272 x n%2=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [even272.step]
    split <;> omega

theorem times272.step (x n : Nat) :
    4*(times272 x (n+1):Int)=6*times272 x n+3*even272 x n-(even272 x (n+1):Int) := by
  unfold times272
  rw [even272.step,run,T]
  split
  · rename_i l
    have q : 2*(↑(run x n/2) : Int)=↑(run x n) := by omega
    simp only [Int.natCast_mul]
    grind
  · rename_i l
    have q : 2*(↑((3*run x n+1)/2) : Int)=3*↑(run x n)+1 := by omega
    simp only [Int.natCast_mul,Nat.one_mul]
    grind

end Collatz

namespace Collatz

variable {x p : Nat} {c : Nat → Int}

theorem joint272 (x n p : Nat) (c : Nat → Int) :
    4*act242 c p 1 1 (asInt260 (times272 x)) (n+1)=
      6*act242 c p 1 1 (asInt260 (times272 x)) n+
      3*act242 c p 1 1 (asInt260 (even272 x)) n-
        act242 c p 1 1 (asInt260 (even272 x)) (n+1) := by
  unfold asInt260
  induction p with
  | zero =>
    simp only [act242,form242]
    have a := times272.step x n
    grind
  | succ p ih =>
    rw [act242.end259,act242.end259,act242.end259,act242.end259,Nat.add_right_comm n 1]
    have a := times272.step x (n+(p+1))
    grind

theorem joint272.ratio {M : Nat}
    (h : rec260 c p (M+1) (asInt260 (even272 x))) {n : Nat} (u : n+p<M) :
    2*act242 c p 1 1 (asInt260 (times272 x)) (n+1)=
      3*act242 c p 1 1 (asInt260 (times272 x)) n := by
  have j := joint272 x n p c
  rw [h n (by omega),h (n+1) (by omega)] at j
  omega

end Collatz

namespace Collatz

variable {x K p r : Nat} {c : Nat → Int}

theorem times272.growth274 (x i : Nat) : times272 x i≤2^i*x := by
  induction i with
  | zero => simp [times272,even272,grade,run]
  | succ i ih =>
    have a : times272 x (i+1)≤2*times272 x i := by
      have j := times272.step x i
      rw [even272.step] at j
      split at j
      · omega
      · rename_i l
        have q : 1≤run x i := by omega
        have t : even272 x i≤times272 x i := Nat.le_mul_of_pos_right _ q
        omega
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans a (Nat.mul_le_mul_left _ ih)

end Collatz

namespace Collatz

variable {x K M r : Nat} {c F : Nat → Int}

theorem ratio274 {L : Nat} (a : ∀ n<L, 2*F (n+1)=3*F n)
    (w : (F 0).natAbs<2^L) : ∀ i≤L, F i=0 := by
  have p : ∀ n≤L, 2^n*F n=3^n*F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      rw [Int.pow_succ,Int.pow_succ',Int.mul_assoc,a _ (by omega),
        Int.mul_left_comm,ih (by omega),Int.mul_assoc]
  have d : (2:Int)^L ∣ 3^L*F 0 := ⟨_,(p L (Nat.le_refl _)).symm⟩
  have j := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at j
  have b : 2^L ∣ (F 0).natAbs :=
    ((Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3)).pow_right L).dvd_of_dvd_mul_left j
  have z : F 0=0 := by
    apply Classical.byContradiction
    intro v
    exact Nat.not_le_of_lt w (Nat.le_of_dvd (Int.natAbs_pos.mpr v) b)
  intro i v
  have t := p i v
  rw [z,Int.mul_zero] at t
  exact (Int.mul_eq_zero.mp t).resolve_left (Int.pow_ne_zero (by decide))

end Collatz

namespace Collatz

variable {x p M K : Nat}

theorem even272.add275 (x i j : Nat) :
    even272 x (i+j)=even272 x i*even272 (run x i) j := by
  unfold even272
  rw [grade_add,←Nat.pow_add]
  have a := grade_le x i
  have b := grade_le (run x i) j
  rw [show i+j-(grade x i+grade (run x i) j)=i-grade x i+(j-grade (run x i) j) by omega]

theorem even272.move275 (x i j p : Nat) (c : Nat → Int) :
    act242 c p 1 1 (asInt260 (even272 x)) (j+i)=
      even272 x i*act242 c p 1 1 (asInt260 (even272 (run x i))) j := by
  have a : (fun n => asInt260 (even272 x) (n+i))=
      fun n => (even272 x i : Int)*asInt260 (even272 (run x i)) n := by
    funext n
    rw [Nat.add_comm,asInt260,asInt260,even272.add275,Int.natCast_mul]
  rw [←act242.shift,a,act242.mul246]

end Collatz

namespace Collatz

def bit275 (x i : Nat) := run x i%2

def word275 (e : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (if e (n+j)=0 then 3 else 1)*word275 e n j

def full275 (e : Nat → Nat) (p n : Nat) :=
  ∀ c : Nat → Int, (∀ i≤p, act242 c p 1 1 (asInt260 (word275 e (n+i))) 0=0) →
    ∀ i≤p, c i=0

variable {x n p i M K N L : Nat}

theorem word275.value (x n j : Nat) :
    word275 (bit275 x) n j=even272 (run x n) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [word275,bit275,run_add,even272.step,ih]

theorem sq259.full275 (h : sq259 (even272 (run x i)) p n) :
    Collatz.full275 (bit275 x) p (i+n) := by
  intro c a
  apply h c
  intro m l w
  have g := a (m-n) (by omega)
  have o : word275 (bit275 x) (i+n+(m-n))=even272 (run (run x i) m) := by
    funext j
    rw [word275.value,show i+n+(m-n)=i+m by omega,run_add]
  rw [o] at g
  have f := even272.move275 (run x i) m 0 p c
  rw [Nat.zero_add,g,Int.mul_zero] at f
  exact f

end Collatz

namespace Collatz

def eval283 (c : Nat → Int) : Nat → Int
  | 0 => c 0
  | p+1 => c (p+1)*3^(p+1)+2*eval283 c p

def trim283 (c : Nat → Int) (z : Int) (i : Nat) :=
  if i=0 then c 0-2*z else c i

def push283 (z : Int) (d : Nat → Int) : Nat → Int
  | 0 => z
  | i+1 => d i

theorem eval283.head (c : Nat → Int) (p : Nat) :
    eval283 c (p+1)=c 0*2^(p+1)+3*eval283 (fun i => c (i+1)) p := by
  induction p with
  | zero => simp only [eval283];grind
  | succ p ih =>
    rw [eval283,ih,eval283,Int.pow_succ 3 (p+1),Int.pow_succ 2 (p+1)]
    grind

theorem trim283.value (c : Nat → Int) (z : Int) (p : Nat) :
    eval283 (trim283 c z) p=eval283 c p-2*z*2^p := by
  induction p with
  | zero => simp [eval283,trim283]
  | succ p ih =>
    rw [eval283,ih,eval283,Int.pow_succ 2 p,trim283,ite_eq_right (by omega)]
    grind

theorem trim283.act (c f : Nat → Int) (z : Int) (p n : Nat) :
    act242 (trim283 c z) p 1 1 f n=act242 c p 1 1 f n-2*z*f n := by
  induction p with
  | zero => simp only [act242,form242,trim283,ite_true];grind
  | succ p ih =>
    rw [act242.end259,ih,act242.end259,trim283,ite_eq_right (by omega)]
    grind

theorem eval283.root {c : Nat → Int} {p : Nat} (v : eval283 c (p+1)=0) :
    ∃ z : Int, c 0= -3*z ∧ eval283 (trim283 (fun i => c (i+1)) z) p=0 := by
  rw [eval283.head] at v
  have d : (3 : Int) ∣ c 0*2^(p+1) := by omega
  have u := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul,Int.natAbs_pow] at u
  have k : (3:Int) ∣ c 0 := Int.natAbs_dvd_natAbs.mp
    (((by decide : Nat.Coprime 3 2).pow_right (p+1)).dvd_of_dvd_mul_right u)
  obtain ⟨a,r⟩ := k
  refine ⟨-a,by omega,?_⟩
  rw [trim283.value]
  rw [Int.pow_succ 2 p] at v
  grind

end Collatz

namespace Collatz

variable {B p : Nat} {c : Nat → Int}

theorem factor283 (v : eval283 c (p+1)=0) (e : c (p+1)≠0)
    (b : (c 0).natAbs≤3*B) (u : ∀ i, 0<i → i≤p+1 → (c i).natAbs≤B) :
    ∃ d : Nat → Int, d p≠0 ∧ (∀ i≤p, (d i).natAbs≤B) ∧
      ∀ f n, act242 c (p+1) 1 1 f n=
        2*act242 d p 1 1 f (n+1)-3*act242 d p 1 1 f n := by
  induction p generalizing c with
  | zero =>
    obtain ⟨z,t,h⟩ := eval283.root v
    rw [eval283,trim283,ite_eq_left rfl] at h
    refine ⟨fun _ => z,by dsimp;omega,fun _ _ => by dsimp;omega,?_⟩
    intro f n
    rw [act242.end259,act242,act242,act242,form242,form242,form242,t]
    grind
  | succ p ih =>
    obtain ⟨z,t,h⟩ := eval283.root v
    let a := trim283 (fun i => c (i+1)) z
    have l : a (p+1)≠0 := by
      unfold a
      rw [trim283,ite_eq_right (by omega)]
      exact e
    have o : (a 0).natAbs≤3*B := by
      unfold a
      rw [trim283,ite_eq_left rfl]
      have := u (0+1) (by decide) (by omega)
      omega
    have k : ∀ i, 0<i → i≤p+1 → (a i).natAbs≤B := by
      intro i w j
      unfold a
      rw [trim283,ite_eq_right (by omega)]
      exact u _ (by omega) (by omega)
    obtain ⟨d,y,w,j⟩ := ih h l o k
    refine ⟨push283 z d,y,?_,?_⟩
    · intro i s
      cases i with
      | zero => rw [push283];omega
      | succ i => exact w _ (by omega)
    intro f n
    have m := j f (n+1)
    rw [trim283.act] at m
    rw [act242.front259,act242.front259 (push283 z d),act242.front259 (push283 z d),t]
    simp only [push283]
    grind

end Collatz

namespace Collatz

variable {M x B p : Nat} {c : Nat → Int}

theorem rec260.cancel283 (h : rec260 c (p+1) (M+1) (asInt260 (even272 x)))
    (g : rec260 c (p+1) (M+1) (asInt260 (times272 x)))
    (l : p<M) (e : c (p+1)≠0) (v : eval283 c (p+1)=0)
    (b : ∀ i≤p+1, (c i).natAbs≤B) :
    ∃ d : Nat → Int, d p≠0 ∧ (∀ i≤p, (d i).natAbs≤B) ∧
      rec260 d p (M+1) (asInt260 (even272 x)) := by
  obtain ⟨d,t,w,k⟩ := factor283 v e (B:=B) (by have := b 0 (by omega); omega)
    (fun i _ u => b i u)
  refine ⟨d,t,w,?_⟩
  have a : ∀ n, n+p<M →
      act242 d p 1 1 (asInt260 (even272 x)) n=0 ∧
      act242 d p 1 1 (asInt260 (even272 x)) (n+1)=0 := by
    intro n u
    have i := h n (by omega)
    have j := g n (by omega)
    rw [k] at i j
    have := joint272 x n p d
    omega
  intro n u
  by_cases q : n+p<M
  · exact (a n q).1
  rw [show n=(n-1)+1 by omega]
  exact (a (n-1) (by omega)).2

end Collatz

namespace Collatz

variable {x K M B p r : Nat} {c : Nat → Int}

theorem sum284 (a : x≤2^K) (h : ∀ i≤r, (c i).natAbs≤2^B) (u : p≤r) :
    (act242 c p 1 1 (asInt260 (times272 x)) 0).natAbs<2^(K+B+(p+1)) := by
  have w : ∀ i≤r, (c i*asInt260 (times272 x) (0+i)).natAbs≤2^(K+B+i) := by
    intro i t
    rw [Int.natAbs_mul,asInt260,Int.natAbs_natCast,Nat.zero_add]
    apply Nat.le_trans (Nat.mul_le_mul (h i t)
      (Nat.le_trans (times272.growth274 x i) (Nat.mul_le_mul_left _ a)))
    rw [←Nat.pow_add,←Nat.pow_add,show B+(i+K)=K+B+i by omega]
    exact Nat.le_refl _
  induction p with
  | zero =>
    have j := w 0 (by omega)
    rw [act242,form242]
    exact Nat.lt_of_le_of_lt j (Nat.pow_lt_pow_right (by decide) (by omega))
  | succ p ih =>
    rw [act242.end259,←Nat.add_assoc (K+B) (p+1) 1,Nat.pow_succ 2 (K+B+(p+1))]
    apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
    have l := ih (by omega)
    have k := w (p+1) u
    omega

theorem rec260.lift284 (a : rec260 c r (M+1) (asInt260 (even272 x)))
    (u : x≤2^K) (v : K+B+2*r<M) (h : ∀ i≤r, (c i).natAbs≤2^B) :
    rec260 c r (M+1) (asInt260 (times272 x)) := by
  have l := sum284 u h (Nat.le_refl r)
  have j : (act242 c r 1 1 (asInt260 (times272 x)) 0).natAbs<2^(M-r) :=
    Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega))
  intro i y
  exact ratio274 (F:=act242 c r 1 1 (asInt260 (times272 x)))
    (fun n _ => joint272.ratio a (by omega)) j i (by omega)

end Collatz

namespace Collatz

def err284 (x i : Nat) : Int := 2^i*↑(times272 x i)-3^i*↑x

theorem even272.le284 (x i : Nat) : even272 x i≤3^i :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le i _)

theorem err284.step (x i : Nat) :
    2*err284 x (i+1)=6*err284 x i+2^i*(3*↑(even272 x i)-(even272 x (i+1):Int)) := by
  unfold err284
  rw [Int.pow_succ,Int.pow_succ]
  have v := congrArg (fun a : Int => 2^i*a) (times272.step x i)
  grind

theorem err284.le (x i : Nat) : 0≤err284 x i ∧ err284 x i≤(6:Int)^i := by
  induction i with
  | zero => simp [err284,times272,even272,grade,run]
  | succ i ih =>
    have k := err284.step x i
    have a : 0≤3*↑(even272 x i)-(even272 x (i+1):Int) ∧
        3*↑(even272 x i)-(even272 x (i+1):Int)≤2*3^i := by
      have q : (even272 x i:Int)≤3^i := by
        have w := Int.ofNat_le.mpr (even272.le284 x i)
        rw [Int.natCast_pow] at w
        exact w
      rw [even272.step]
      split <;> simp only [Int.natCast_mul] <;> omega
    have w : (0:Int)≤2^i := Int.pow_nonneg (by decide)
    have b := Int.mul_nonneg w a.1
    have d := Int.mul_le_mul_of_nonneg_left a.2 w
    rw [Int.mul_left_comm,←Int.mul_pow,show (2:Int)*3=6 by decide] at d
    rw [Int.pow_succ 6]
    omega

end Collatz

namespace Collatz

variable {x p B : Nat} {c : Nat → Int}

def dist284 (x : Nat) (c : Nat → Int) (p : Nat) :=
  (2:Int)^p*act242 c p 1 1 (asInt260 (times272 x)) 0-↑x*eval283 c p

theorem dist284.step (x : Nat) (c : Nat → Int) (p : Nat) :
    dist284 x c (p+1)=2*dist284 x c p+c (p+1)*err284 x (p+1) := by
  unfold dist284 err284
  rw [act242.end259,eval283,Nat.zero_add,asInt260,Int.pow_succ 2 p]
  unfold asInt260
  grind

theorem dist284.le (x : Nat) (b : ∀ i≤p, (c i).natAbs≤2^B) :
    (dist284 x c p).natAbs≤2^(B+3*p) := by
  induction p with
  | zero =>
    simp only [dist284,act242,form242,asInt260,times272,even272,grade,run,
      Nat.sub_zero,Nat.pow_zero,Nat.one_mul,eval283,Int.pow_zero,Int.one_mul]
    rw [Int.mul_comm,Int.sub_self]
    exact Nat.zero_le _
  | succ p ih =>
    have m : (err284 x (p+1)).natAbs≤6*8^p := by
      have k := (err284.le x (p+1)).2
      rw [Int.pow_succ'] at k
      have a := (err284.le x (p+1)).1
      have j := Int.ofNat_le.mpr (Nat.pow_le_pow_left (by decide : 6≤8) p)
      rw [Int.natCast_pow,Int.natCast_pow] at j
      change (6:Int)^p≤8^p at j
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul,Int.natCast_pow]
      change (↑(err284 x (p+1)).natAbs : Int)≤6*8^p
      rw [Int.natAbs_of_nonneg a]
      omega
    rw [dist284.step]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun i t => b i (by omega))))
      (Nat.mul_le_mul (b _ (Nat.le_refl _)) m))
    rw [show B+3*(p+1)=B+3*p+3 by omega,Nat.pow_add 2 (B+3*p),
      Nat.pow_add 2 B,Nat.pow_mul, Nat.mul_left_comm (2^B) 6]
    change 2*(2^B*8^p)+6*(2^B*8^p)≤2^B*8^p*8
    omega

end Collatz

namespace Collatz

variable {x K M B p : Nat} {c : Nat → Int}

theorem rec260.bound284 (h : rec260 c p (M+1) (asInt260 (even272 x)))
    (u : x≤2^K) (v : K+B+2*p<M) (e : c p≠0)
    (b : ∀ i≤p, (c i).natAbs≤2^B) : x≤2^(B+3*p) := by
  induction p generalizing c with
  | zero =>
    have z := h 0 (by omega)
    simp [act242,form242,asInt260,even272,grade] at z
    exact False.elim (e z)
  | succ p ih =>
    have g := h.lift284 u v b
    by_cases r : eval283 c (p+1)=0
    · obtain ⟨d,l,w,t⟩ := h.cancel283 g (by omega) e r b
      exact Nat.le_trans (ih t (by omega) l w) (Nat.pow_le_pow_right (by decide) (by omega))
    have k := dist284.le x b
    rw [dist284,g 0 (by omega),Int.mul_zero,Int.zero_sub,Int.natAbs_neg,
      Int.natAbs_mul,Int.natAbs_natCast] at k
    exact Nat.le_trans (Nat.le_mul_of_pos_right x (Int.natAbs_pos.mpr r)) k

end Collatz

namespace Collatz

theorem box285 (p S : Nat) (s : 0<S) (F : (Nat → Nat) → Nat → Nat)
    (h : ∀ f, (∀ i, f i<S+1) → ∀ j<p, F f j≤S*(S+1)) :
    ∃ f g : Nat → Nat, (∀ i, f i<S+1) ∧ (∀ i, g i<S+1) ∧
    (∃ i≤2*p, f i≠g i) ∧ ∀ j<p, F f j=F g j := by
  let M := S+1
  let H := (S+1)*M
  have m : 0<M := Nat.succ_pos _
  have u : H^p<M^(2*p+1) := by
    have l : H=M^2 := by rw [Nat.pow_two]
    rw [l,←Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by unfold M;omega) (by omega)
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

theorem dot249.even285 (x : Nat) {p S : Nat} {f : Nat → Nat} (h : ∀ i, f i<S) :
    2*dot249 f (even272 x) 0 p≤(3^(p+1)-1)*S := by
  induction p with
  | zero =>
    rw [dot249]
    have a : even272 x 0=1 := rfl
    rw [a,Nat.mul_one]
    have := h 0
    omega
  | succ p ih =>
    rw [dot249,Nat.zero_add,Nat.mul_add]
    have a := Nat.mul_le_mul (Nat.le_of_lt (h (p+1))) (even272.le284 x (p+1))
    have b : 3^(p+1+1)-1=2*3^(p+1)+(3^(p+1)-1) := by
      have : 0<3^(p+1) := Nat.pow_pos (by decide)
      rw [Nat.pow_succ 3 (p+1)]
      omega
    rw [b,Nat.add_mul,Nat.mul_assoc 2 (3^(p+1)),Nat.mul_comm (3^(p+1)) S]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ a) ih

theorem dot249.box285 (x : Nat) {p : Nat} (t : 0<p) {f : Nat → Nat}
    (h : ∀ i, f i<2^(4*p)+1) :
    dot249 f (even272 x) 0 (2*p)≤2^(4*p)*(2^(4*p)+1) := by
  have a := dot249.even285 x (p:=2*p) h
  have b : 3^(2*p+1)≤2*2^(4*p) := by
    rw [Nat.pow_succ',Nat.pow_mul,Nat.pow_mul]
    cases p with
    | zero => omega
    | succ p =>
      change 3*9^(p+1)≤2*16^(p+1)
      rw [Nat.pow_succ',Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have l := Nat.mul_le_mul_right (2^(4*p)+1) (Nat.le_trans (Nat.sub_le _ 1) b)
  rw [Nat.mul_assoc] at l
  omega

end Collatz

namespace Collatz

variable {x M K p : Nat} {c : Nat → Int}

theorem even272.aux285 (x : Nat) (t : 0<p) :
    ∃ d : Nat → Int, (∀ i, (d i).natAbs≤2^(4*p)) ∧ (∃ i≤2*p, d i≠0) ∧
      ∀ j<p, act242 d (2*p) 1 1 (asInt260 (even272 x)) (0+j)=0 := by
  obtain ⟨f,g,a,b,⟨i,s,e⟩,l⟩ := box285 p (2^(4*p)) (Nat.pow_pos (by decide))
    (fun y j => dot249 y (even272 (run x j)) 0 (2*p))
    (fun _ h _ _ => dot249.box285 _ t h)
  refine ⟨fun i => ↑(f i)-↑(g i),?_,⟨i,s,by dsimp;omega⟩,?_⟩
  · intro j
    dsimp
    have := a j
    have := b j
    omega
  intro j u
  rw [even272.move275]
  unfold asInt260
  rw [dot249.sub,l j u,Int.sub_self,Int.mul_zero]

theorem rec260.short285 (h : rec260 c p (M+1) (asInt260 (even272 x)))
    (t : 0<p) (e : c p≠0) (s : 2*p≤M) :
    ∃ q≤2*p, ∃ d : Nat → Int, d q≠0 ∧ (∀ i, (d i).natAbs≤2^(4*p)) ∧
      rec260 d q (M-2*p+q+1) (asInt260 (even272 x)) := by
  obtain ⟨d,w,u,l⟩ := even272.aux285 x t
  obtain ⟨q,r,k,j⟩ := act242.trim249 u
  refine ⟨q,r,d,k,w,?_⟩
  intro n v
  rw [←j]
  exact act242.carry257 (L:=0) (R:=M+1) e (fun i _ f => h i f) l n (Nat.zero_le _) (by omega)

theorem rec260.height285 (h : rec260 c p (M+1) (asInt260 (even272 x)))
    (t : 0<p) (e : c p≠0) (b : x≤2^K) (a : K+8*p<M) : x≤2^(10*p) := by
  obtain ⟨q,r,d,k,w,f⟩ := h.short285 t e (by omega)
  have y := f.bound284 (B:=4*p) b (by omega) k (fun i _ => w i)
  exact Nat.le_trans y (Nat.pow_le_pow_right (by decide) (by omega))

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

theorem even272.indep286 (b : x≤2^K) (l : 2^(10*p)<x) (a : K+8*p<M) :
    indep250 (even272 x) p 0 (M+1) := by
  intro c h i t
  apply Classical.byContradiction
  intro k
  obtain ⟨q,r,e,f⟩ := act242.trim249 ⟨i,t,k⟩
  have z : rec260 c q (M-p+q+1) (asInt260 (even272 x)) := by
    intro n w
    rw [←f]
    exact h n (by omega) (by omega)
  cases q with
  | zero =>
    have v := z 0 (by omega)
    simp [act242,form242,asInt260,even272,grade] at v
    exact e v
  | succ q =>
    have u := z.height285 (by omega) e b (by omega)
    exact Nat.not_le_of_lt l (Nat.le_trans u (Nat.pow_le_pow_right (by decide) (by omega)))

theorem even272.square286 (b : x≤2^K) (l : 2^(11*p)<x) (a : K+11*p<M) :
    ∃ n, n+2*p≤M ∧ sq259 (even272 x) p n := by
  have d : run x p≤2^(K+p) := by
    rw [Nat.add_comm,Nat.pow_add]
    exact Nat.le_trans (run256 x p) (Nat.mul_le_mul_left _ b)
  have k : 2^(10*p)<run x p := by
    apply Nat.lt_of_not_ge
    intro h
    have w := Nat.le_trans (run.lower286 x p) (Nat.mul_le_mul_left _ h)
    rw [←Nat.pow_add,show p+10*p=11*p by omega] at w
    omega
  have u := even272.indep286 (M:=M-2*p) d k (by omega)
  have g : indep250 (even272 x) p (0+p) (M+1-p) := by
    intro c h
    apply u c
    intro n _ t
    have e : act242 c p 1 1 (asInt260 (even272 x)) (n+p)=0 := h _ (by omega) (by omega)
    rw [even272.move275] at e
    have q := even272.odd x p
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
  obtain ⟨n,_,z,k⟩ := indep250.square259 g
  exact ⟨n,by omega,k⟩

end Collatz

namespace Collatz

variable {x n K M p i N : Nat}

theorem full275.local286 (b : run x i≤2^K) (l : 2^(11*p)<run x i) (a : K+11*p<M) :
    ∃ n≥i, n+2*p≤i+M ∧ full275 (bit275 x) p n := by
  obtain ⟨j,h,v⟩ := even272.square286 b l a
  exact ⟨i+j,by omega,by omega,v.full275⟩

theorem full275.bits286 (b : x≤2^K) (l : 2^(11*p)<x) :
    ∃ n, n+2*p≤2*K ∧ full275 (bit275 x) p n := by
  have w : 11*p<K := Nat.lt_of_not_ge (fun h =>
    Nat.not_le_of_lt l (Nat.le_trans b (Nat.pow_le_pow_right (by decide) h)))
  obtain ⟨n,_,a,f⟩ := full275.local286 (i:=0) (M:=2*K) (x:=x) b l (by omega)
  exact ⟨n,by omega,f⟩

theorem full275.dyadic286 (b : x+1≤2^K) (l : 2^(11*p)<run x N)
    (a : 5*(K+11*p+3)<2*N) :
    ∃ n≥N, n+2*p≤2*N ∧ full275 (bit275 x) p n := by
  rw [Nat.two_mul N]
  have h := five_scale (i:=N) (L:=N/5+1) b (by omega)
  exact full275.local286 (Nat.le_trans (Nat.le_succ _) h) l (by omega)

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

variable {x K M p i : Nat}

theorem even272.squareV2 (b : x≤2^K) (l : 2^(10*p)<x) (a : K+8*p<M) :
    ∃ n, n+2*p≤M ∧ sq259 (even272 x) p n := by
  have h : ∀ q t : Nat, q+t=p → indep250 (even272 x) q (0+t) (M+1-t) := by
    intro q t eq
    have up : run x t≤2^(t+K) := by
      rw [Nat.pow_add]
      exact Nat.le_trans (run256 x t) (Nat.mul_le_mul_left _ b)
    have lo : 2^(10*q)<run x t := by
      apply Nat.lt_of_not_ge
      intro h
      have w := Nat.le_trans (run.lower286 x t) (Nat.mul_le_mul_left _ h)
      rw [←Nat.pow_add] at w
      exact Nat.not_le_of_lt l (Nat.le_trans w (Nat.pow_le_pow_right (by decide) (by omega)))
    have v := even272.indep286 (M:=M-2*t) up lo (by omega)
    intro c hc
    apply v c
    intro n _ hn
    have e : act242 c q 1 1 (asInt260 (even272 x)) (n+t)=0 :=
      hc _ (by omega) (by omega)
    rw [even272.move275] at e
    have := even272.odd x t
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
  obtain ⟨n,_,w,g⟩ := indep250.nestedV2 h
  exact ⟨n,by omega,g⟩

theorem full275.localV2 (b : run x i≤2^K) (l : 2^(10*p)<run x i) (a : K+8*p<M) :
    ∃ n≥i, n+2*p≤i+M ∧ full275 (bit275 x) p n := by
  obtain ⟨j,h,f⟩ := even272.squareV2 b l a
  exact ⟨i+j,by omega,by omega,f.full275⟩

theorem full275.bitsV2 (b : x≤2^K) (l : 2^(10*p)<x) :
    ∃ n, n+2*p≤K+8*p+1 ∧ full275 (bit275 x) p n := by
  obtain ⟨n,_,a,f⟩ := full275.localV2 (i:=0) (M:=K+8*p+1) (x:=x) b l (by omega)
  exact ⟨n,by omega,f⟩

theorem full275.bitLengthV2 (k : 12≤K) (a : 2^(K-1)≤x) (b : x<2^K) :
    ∃ n, n+2*((K-2)/10)≤K+8*((K-2)/10)+1 ∧
      full275 (bit275 x) ((K-2)/10) n := by
  apply full275.bitsV2 (Nat.le_of_lt b)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) a

end Collatz

end ParityRank
