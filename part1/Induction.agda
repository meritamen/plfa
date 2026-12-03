module plfa.part1.Induction where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; sym)
open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _^_)

{-
Exercise operators (practice)
Give another example of a pair of operators that have an identity and are associative, commutative, and distribute over one another. (You do not have to prove these properties.)

Give an example of an operator that has an identity and is associative but is not commutative. (You do not have to prove these properties.)
-}

{-
logical ∧ and ∨

string concatenation
-}

_ : (3 + 4) + 5 ≡ 3 + (4 + 5)
_ =
  begin
    (3 + 4) + 5
  ≡⟨⟩
    7 + 5
  ≡⟨⟩
    12
  ≡⟨⟩
    3 + 9
  ≡⟨⟩
    3 + (4 + 5)
  ∎

{-
------
P zero

P m
---------
P (suc m)

In the beginning, no properties are known.

On the first day, one property is known.
P zero

On the second day, two properties are known.
P zero
P (suc zero)

On the third day, three properties are known.
P zero
P (suc zero)
P (suc (suc zero))

On the fourth day, four properties are known.
P zero
P (suc zero)
P (suc (suc zero))
P (suc (suc (suc zero)))
-}


{-
-------------------------------
(zero + n) + p ≡ zero + (n + p)

(m + n) + p ≡ m + (n + p)
---------------------------------
(suc m + n) + p ≡ suc m + (n + p)
-}
+-assoc : (m n p : ℕ) → (m + n) + p ≡ m + (n + p)
+-assoc zero n p =
  begin
    (zero + n) + p
  ≡⟨⟩
    n + p
  ≡⟨⟩
    zero + (n + p)
  ∎
+-assoc (suc m) n p =
  begin
    (suc m + n) + p
  ≡⟨⟩
    suc (m + n) + p
  ≡⟨⟩
    suc ((m + n) + p)
  ≡⟨ cong suc (+-assoc m n p)  ⟩
    suc (m + (n + p))
  ≡⟨⟩
    suc m + (n + p)
  ∎


+-assoc-0 : (n p : ℕ) → (0 + n) + p ≡ 0 + (n + p)
+-assoc-0 n p =
  begin
    (0 + n) + p
  ≡⟨⟩
    n + p
  ≡⟨⟩
    0 + (n + p)
  ∎

+-assoc-1 : (n p : ℕ) → (1 + n) + p ≡ 1 + (n + p)
+-assoc-1 n p =
  begin
    (1 + n) + p
  ≡⟨⟩
    suc (0 + n) + p
  ≡⟨⟩
    suc ((0 + n) + p)
  ≡⟨ cong suc (+-assoc-0 n p) ⟩
    suc (0 + (n + p))
  ≡⟨⟩
    1 + (n + p)
  ∎

+-assoc-2 : (n p : ℕ) → (2 + n) + p ≡ 2 + (n + p)
+-assoc-2 n p =
  begin
    (2 + n) + p
  ≡⟨⟩
    suc (1 + n) + p
  ≡⟨⟩
    suc ((1 + n) + p)
  ≡⟨ cong suc (+-assoc-1 n p) ⟩
    suc (1 + (n + p))
  ≡⟨⟩
    2 + (n + p)
  ∎

+-identityʳ : (m : ℕ) → m + zero ≡ m
+-identityʳ zero =
  begin
    zero + zero
  ≡⟨⟩
    zero
  ∎
+-identityʳ (suc m) =
  begin
    suc m + zero
  ≡⟨⟩
    suc (m + zero)
  ≡⟨ cong suc (+-identityʳ m) ⟩
    suc m
  ∎

+-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc zero n =
  begin
    zero + suc n
  ≡⟨⟩
    suc n
  ≡⟨⟩
    suc (zero + n)
  ∎
+-suc (suc m) n =
  begin
    suc m + suc n
  ≡⟨⟩
    suc (m + suc n)
  ≡⟨ cong suc (+-suc m n) ⟩
    suc (suc (m + n))
  ≡⟨⟩
    suc (suc m + n)
  ∎

+-comm : (m n : ℕ) → m + n ≡ n + m
+-comm m zero =
  begin
    m + zero
  ≡⟨ +-identityʳ m ⟩
    m
  ≡⟨⟩
    zero + m
  ∎
+-comm m (suc n) =
  begin
    m + suc n
  ≡⟨ +-suc m n ⟩
    suc (m + n)
  ≡⟨ cong suc (+-comm m n) ⟩
    suc (n + m)
  ≡⟨⟩
    suc n + m
  ∎

+-rearrange : (m n p q : ℕ) → (m + n) + (p + q) ≡ m + (n + p) + q
+-rearrange m n p q =
  begin
    (m + n) + (p + q)
  ≡⟨ sym (+-assoc (m + n) p q) ⟩
    ((m + n) + p) + q
  ≡⟨ cong (_+ q) (+-assoc m n p) ⟩
    (m + (n + p)) + q
  ∎

{-
In the beginning, we know nothing about associativity.

On the first day, we know about associativity of 0.
(0 + 0) + 0 ≡ 0 + (0 + 0)   ...   (0 + 4) + 5 ≡ 0 + (4 + 5)   ...

On the second day, we know about associativity of 0 and 1.
(0 + 0) + 0 ≡ 0 + (0 + 0)   ...   (0 + 4) + 5 ≡ 0 + (4 + 5)   ...
(1 + 0) + 0 ≡ 1 + (0 + 0)   ...   (1 + 4) + 5 ≡ 1 + (4 + 5)   ...

On the third day, we know about associativity of 0, 1, and 2.
(0 + 0) + 0 ≡ 0 + (0 + 0)   ...   (0 + 4) + 5 ≡ 0 + (4 + 5)   ...
(1 + 0) + 0 ≡ 1 + (0 + 0)   ...   (1 + 4) + 5 ≡ 1 + (4 + 5)   ...
(2 + 0) + 0 ≡ 2 + (0 + 0)   ...   (2 + 4) + 5 ≡ 2 + (4 + 5)   ...

On the fourth day, we know about associativity of 0, 1, 2, and 3.
(0 + 0) + 0 ≡ 0 + (0 + 0)   ...   (0 + 4) + 5 ≡ 0 + (4 + 5)   ...
(1 + 0) + 0 ≡ 1 + (0 + 0)   ...   (1 + 4) + 5 ≡ 1 + (4 + 5)   ...
(2 + 0) + 0 ≡ 2 + (0 + 0)   ...   (2 + 4) + 5 ≡ 2 + (4 + 5)   ...
(3 + 0) + 0 ≡ 3 + (0 + 0)   ...   (3 + 4) + 5 ≡ 3 + (4 + 5)   ...
-}

{-
Exercise finite-+-assoc (stretch)
Write out what is known about associativity of addition on each of the first four days using a finite story of creation.
-}

{-
In the beginning, we know nothing about associativity.

On the first day, we know zero.
0 : ℕ

On the second day, we know one and associativity equations contains zero.
0 : ℕ

1 : ℕ   (0 + 0) + 0 = 0 + (0 + 0)

On the third day, we know two and associativity equations contains zero and one.
0 : ℕ

1 : ℕ   (0 + 0) + 0 = 0 + (0 + 0)

2 : ℕ   (1 + 1) + 1 = 0 + (1 + 1)

        (0 + 1) + 0 = 0 + (1 + 0)
        (0 + 0) + 1 = 0 + (0 + 1)
        (1 + 0) + 0 = 1 + (0 + 0)

        (1 + 0) + 1 = 1 + (0 + 1)
        (1 + 1) + 0 = 1 + (1 + 0)
        (0 + 1) + 1 = 0 + (1 + 1)

On the four day, we know three and associativity equations contains zero, one, and two.
0 : ℕ

1 : ℕ   (0 + 0) + 0 = 0 + (0 + 0)

2 : ℕ   (1 + 1) + 1 = 0 + (1 + 1)

        (0 + 1) + 0 = 0 + (1 + 0)
        (0 + 0) + 1 = 0 + (0 + 1)
        (1 + 0) + 0 = 1 + (0 + 0)

        (1 + 0) + 1 = 1 + (0 + 1)
        (1 + 1) + 0 = 1 + (1 + 0)
        (0 + 1) + 1 = 0 + (1 + 1)

3 : ℕ   (2 + 2) + 2 = 2 + (2 + 2)

        (1 + 2) + 1 = 1 + (2 + 1)
        (1 + 1) + 2 = 1 + (1 + 2)
        (2 + 1) + 1 = 2 + (1 + 1)

        (2 + 1) + 2 = 2 + (1 + 2)
        (2 + 2) + 1 = 2 + (2 + 1)
        (1 + 2) + 2 = 1 + (2 + 2)

        (0 + 2) + 0 = 0 + (2 + 0)
        (0 + 0) + 2 = 0 + (0 + 2)
        (2 + 0) + 0 = 2 + (0 + 0)

        (2 + 0) + 2 = 2 + (0 + 2)
        (2 + 2) + 0 = 2 + (2 + 0)
        (0 + 2) + 2 = 0 + (2 + 2)
-}

+-assoc′ : (m n p : ℕ) → (m + n) + p ≡ m + (n + p)
+-assoc′ zero    n p                         =  refl
+-assoc′ (suc m) n p  rewrite +-assoc′ m n p  =  refl

+-identity′ : (n : ℕ) → n + zero ≡ n
+-identity′ zero = refl
+-identity′ (suc n) rewrite +-identity′ n = refl

+-suc′ : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc′ zero n = refl
+-suc′ (suc m) n rewrite +-suc′ m n = refl

+-comm′ : (m n : ℕ) → m + n ≡ n + m
+-comm′ m zero rewrite +-identity′ m = refl
+-comm′ m (suc n) rewrite +-suc′ m n | +-comm′ m n = refl

+-assoc′′ : (m n p : ℕ) → (m + n) + p ≡ m + (n + p)
+-assoc′′ zero n p = refl
+-assoc′′ (suc m) n p rewrite +-assoc′′ m n p = refl


{-
Exercise +-swap (recommended)

Show

m + (n + p) ≡ n + (m + p)

for all naturals m, n, and p. No induction is needed, just apply the previous results which show addition is associative and commutative.
-}
+-swap : (m n p : ℕ) → m + (n + p) ≡ n + (m + p)
+-swap m n p = begin
  begin
    m + (n + p)
  ≡⟨ sym (+-assoc m n p) ⟩
    (m + n) + p
  ≡⟨ cong (_+ p) (+-comm m n) ⟩
    (n + m) + p
  ≡⟨ +-assoc n m p ⟩
    n + (m + p)
  ∎

{-
Exercise *-distrib-+ (recommended)
Show multiplication distributes over addition, that is,

(m + n) * p ≡ m * p + n * p

for all naturals m, n, and p.
-}
*-distrib-+ : (m n p : ℕ) → (m + n) * p ≡ m * p + n * p
*-distrib-+ zero n p = refl
*-distrib-+ (suc m) n p =
  begin
    (suc m + n) * p
  ≡⟨⟩
    suc (m + n) * p
  ≡⟨⟩
    p + (m + n) * p
  ≡⟨ cong (p +_) (*-distrib-+ m n p) ⟩
    p + (m * p + n * p)
  ≡⟨ sym (+-assoc p (m * p) (n * p)) ⟩
    p + m * p + n * p
  ≡⟨⟩
    suc m * p + n * p
  ∎

*-assoc : (m n p : ℕ) → (m * n) * p ≡ m * (n * p)
*-assoc zero n p = refl
*-assoc (suc m) n p =
  begin
    (suc m * n) * p
  ≡⟨⟩
    (n + m * n) * p
  ≡⟨ *-distrib-+ n (m * n) p ⟩
    n * p + m * n * p
  ≡⟨ cong ((n * p) +_) (*-assoc m n p) ⟩
    n * p + m * (n * p)
  ≡⟨⟩
    suc m * (n * p)
  ∎
{-
Exercise *-comm (practice)

Show multiplication is commutative, that is,

m * n ≡ n * m

for all naturals m and n. As with commutativity of addition, you will need to formulate and prove suitable lemmas.
-}

n*0≡0 : (n : ℕ) → n * 0 ≡ 0
n*0≡0 zero = refl
n*0≡0 (suc n) =
  begin
    suc n * 0
  ≡⟨⟩
    0 + n * 0
  ≡⟨⟩
    n * 0
  ≡⟨ n*0≡0 n ⟩
    0
  ∎

*-suc : (m n : ℕ) → m * suc n ≡ m + m * n
*-suc zero n = refl
*-suc (suc m) n =
  begin
    suc m * suc n
  ≡⟨⟩
    suc n + m * suc n
  ≡⟨⟩
    suc (n + m * suc n)
  ≡⟨ cong suc (cong (n +_) (*-suc m n)) ⟩
    suc (n + (m + m * n))
  ≡⟨ cong suc (sym (+-assoc n m (m * n))) ⟩
    suc (n + m + m * n)
  ≡⟨ cong suc (cong (_+ (m * n)) (+-comm n m)) ⟩
    suc (m + n + m * n)
  ≡⟨ cong suc (+-assoc m n (m * n)) ⟩
    suc (m + (n + m * n))
  ≡⟨⟩
    suc m + suc m * n
  ∎

*-comm : (m n : ℕ) → m * n ≡ n * m
*-comm zero n =
  begin
    0 * n
  ≡⟨⟩
    0
  ≡⟨ sym (n*0≡0 n) ⟩
    n * 0
  ∎
*-comm (suc m) n =
  begin
    suc m * n
  ≡⟨⟩
    n + m * n
  ≡⟨ cong (n +_) (*-comm m n ) ⟩
    n + n * m
  ≡⟨ sym (*-suc n m) ⟩
    n * suc m
  ∎

{-
Exercise 0∸n≡0 (practice)
Show

zero ∸ n ≡ zero

for all naturals n. Did your proof require induction?
-}
0∸n≡0 : (n : ℕ) → 0 ∸ n ≡ 0
0∸n≡0 zero = refl
0∸n≡0 (suc n) = refl

{-
Exercise ∸-+-assoc (practice)

Show that monus associates with addition, that is,

m ∸ n ∸ p ≡ m ∸ (n + p)

for all naturals m, n, and p.
-}
∸-+-assoc : (m n p : ℕ) → m ∸ n ∸ p ≡ m ∸ (n + p)
∸-+-assoc zero n p =
  begin
    0 ∸ n ∸ p
  ≡⟨ cong (_∸ p) (0∸n≡0 n) ⟩
    0 ∸ p
  ≡⟨ 0∸n≡0 p ⟩
    0
  ≡⟨ sym (0∸n≡0 (n + p)) ⟩
    0 ∸ (n + p)
  ∎
∸-+-assoc (suc m) zero p = refl
∸-+-assoc (suc m) (suc n) p =
  begin
    suc m ∸ suc n ∸ p
  ≡⟨⟩
    m ∸ n ∸ p
  ≡⟨ ∸-+-assoc m n p ⟩
    m ∸ (n + p)
  ∎

{-
Exercise +*^ (stretch)
Show the following three laws

 m ^ (n + p) ≡ (m ^ n) * (m ^ p)  (^-distribˡ-+-*)
 (m * n) ^ p ≡ (m ^ p) * (n ^ p)  (^-distribʳ-*)
 (m ^ n) ^ p ≡ m ^ (n * p)        (^-*-assoc)

for all m, n, and p.
-}
*-identityʳ : (n : ℕ) → n * 1 ≡ n
*-identityʳ zero = refl
*-identityʳ (suc n) =
  begin
    suc n * 1
  ≡⟨⟩
    1 + n * 1
  ≡⟨⟩
    suc (n * 1)
  ≡⟨ cong suc (*-identityʳ n) ⟩
    suc n
  ∎

*-identityˡ : (n : ℕ) → 1 * n ≡ n
*-identityˡ zero = refl
*-identityˡ (suc n) =
  begin
    1 * (suc n)
  ≡⟨⟩
    suc n + (0 * suc n)
  ≡⟨⟩
    suc n + 0
  ≡⟨⟩
    suc (n + 0)
  ≡⟨ cong suc (+-identityʳ n) ⟩
    suc n
  ∎

^-distribˡ-+-* : (m n p : ℕ) → m ^ (n + p) ≡ (m ^ n) * (m ^ p)
^-distribˡ-+-* m zero p =
  begin
    m ^ (0 + p)
  ≡⟨⟩
    m ^ p
  ≡⟨ sym (*-identityˡ (m ^ p)) ⟩
    1 * m ^ p
  ≡⟨⟩
    (m ^ 0) * m ^ p
  ∎
^-distribˡ-+-* m (suc n) p =
  begin
    m ^ (suc n + p)
  ≡⟨⟩
    m ^ (suc (n + p))
  ≡⟨⟩
    m * m ^ (n + p)
  ≡⟨ cong (m *_) (^-distribˡ-+-* m n p ) ⟩
    m * (m ^ n * m ^ p)
  ≡⟨ sym (*-assoc m (m ^ n) (m ^ p)) ⟩
    m * m ^ n * m ^ p
  ≡⟨⟩
    m ^ suc n * m ^ p
  ∎

^-distribʳ-* : (m n p : ℕ) → (m * n) ^ p ≡ (m ^ p) * (n ^ p)
^-distribʳ-* m n zero = refl
^-distribʳ-* m n (suc p)                               -- (m * n) * (m * p) ^ p
  rewrite ^-distribʳ-* m n p                           -- m * n * (m ^ p * n ^ p)
  | *-assoc m n (m ^ p * n ^ p)                       -- m * (n * (m ^ p * n ^ p))
  | cong (m *_) (sym (*-assoc n (m ^ p) (n ^ p)))     -- m * (n * m ^ p * n ^ p)
  | cong (m *_) (cong (_* (n ^ p)) (*-comm n (m ^ p)))-- m * (m ^ p * n * n ^ p)
  | cong (m *_) (*-assoc (m ^ p) n (n ^ p))           -- m * (m ^ p * (n * n ^ p))
  | *-assoc m (m ^ p) (n * n ^ p)                     -- m * m ^ p * (n * n ^ p)
  = refl                                              -- m ^ suc p * n ^ suc p

^-*-assoc : (m n p : ℕ) → (m ^ n) ^ p ≡ m ^ (n * p)
^-*-assoc m n zero =
  begin
    (m ^ n) ^ 0
  ≡⟨⟩
    1
  ≡⟨⟩
    m ^ 0
  ≡⟨ cong (m ^_) (sym (n*0≡0 n)) ⟩
    m ^ (n * 0)
  ∎
^-*-assoc m n (suc p) =
  begin
    m ^ n * (m ^ n) ^ p
  ≡⟨ cong ((m ^ n) *_) (^-*-assoc m n p) ⟩
    m ^ n * m ^ (n * p)
  ≡⟨ sym (^-distribˡ-+-* m n (n * p)) ⟩
    m ^ (n + n * p)
  ≡⟨ cong (m ^_) (sym (*-suc n p))  ⟩
    m ^ (n * suc p)
  ∎

{-
Exercise Bin-laws (stretch)
Recall that Exercise Bin defines a datatype Bin of bitstrings representing natural numbers, and asks you to define functions

inc   : Bin → Bin
to    : ℕ → Bin
from  : Bin → ℕ

Consider the following laws, where n ranges over naturals and b over bitstrings:

from (inc b) ≡ suc (from b)
to (from b) ≡ b
from (to n) ≡ n

For each law: if it holds, prove; if not, give a counterexample.
-}

data Bin : Set where
  ⟨⟩ : Bin
  _O : Bin → Bin
  _I : Bin → Bin

inc : Bin → Bin
inc ⟨⟩       = ⟨⟩ I
inc (lhs O) = lhs I
inc (lhs I) = (inc lhs) O

to : ℕ → Bin
to zero    = ⟨⟩
to (suc x) = inc (to x)

from : Bin → ℕ
from ⟨⟩ = 0
from (lhs O) = 2 * (from lhs)
from (lhs I) = 1 + 2 * (from lhs)

from-inc≡suc-from : (b : Bin) → from (inc b) ≡ suc (from b)
from-inc≡suc-from ⟨⟩ = refl
from-inc≡suc-from (b O) = refl
from-inc≡suc-from (b I) =
  begin
    from (inc b) + (from (inc b) + zero)
  ≡⟨ cong (from (inc b) +_) (+-identityʳ (from (inc b))) ⟩
    from (inc b) + from (inc b)
  ≡⟨ cong (from (inc b) +_) (from-inc≡suc-from b) ⟩
    from (inc b) + suc (from b)
  ≡⟨ cong (_+ suc (from b)) (from-inc≡suc-from b) ⟩
    suc (from b + suc (from b))
  ≡⟨ cong suc (+-suc (from b) (from b)) ⟩
    suc (suc (from b + from b))
  ≡⟨ cong suc (cong suc (cong (from b +_) (sym (+-identity′ (from b))))) ⟩
    suc (suc (from b + (from b + zero)))
  ∎

-- to (from b) ≡ b do not hold
-- ⟨⟩ O O I I O I is not equal to ⟨⟩ I I O I
_ : to (from (⟨⟩ O O I I O I)) ≡ ⟨⟩ I I O I
_ = refl

from-to : (n : ℕ) → from (to n) ≡ n
from-to zero = refl
from-to (suc n) =
  begin
    from (to (suc n))
  ≡⟨⟩
    from (inc (to n))
  ≡⟨ from-inc≡suc-from (to n) ⟩
    suc (from (to n))
  ≡⟨ cong suc (from-to n) ⟩
    suc n
  ∎
