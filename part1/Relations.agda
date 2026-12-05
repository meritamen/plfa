module plfa.part1.Relations where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; *-comm)

{-
0 ≤ 0     0 ≤ 1     0 ≤ 2     0 ≤ 3     ...
          1 ≤ 1     1 ≤ 2     1 ≤ 3     ...
                    2 ≤ 2     2 ≤ 3     ...
                              3 ≤ 3     ...
                                        ...


z≤n --------
    zero ≤ n

    m ≤ n
s≤s -------------
    suc m ≤ suc n

-}

data _≤_ : ℕ → ℕ → Set where

  z≤n : {n : ℕ}
      --------
    → zero ≤ n

  s≤s : {m n : ℕ}
    → m ≤ n
      -------------
    → suc m ≤ suc n

{-
  z≤n -----
      0 ≤ 2
 s≤s -------
      1 ≤ 3
s≤s ---------
      2 ≤ 4
-}
_ : 2 ≤ 4
_ = s≤s (s≤s z≤n)

_ : 2 ≤ 4
_ = s≤s {1} {3} (s≤s {0} {2} (z≤n {2}))

_ : 2 ≤ 4
_ = s≤s {m = 1} {n = 3} (s≤s {m = 0} {n = 2} (z≤n {n = 2}))

_ : 2 ≤ 4
_ = s≤s {n = 3} (s≤s {n = 2} z≤n)

+-identityʳ′ : ∀ {m : ℕ} → m + zero ≡ m
+-identityʳ′ = +-identityʳ _

infix 4 _≤_

inv-s≤s : {m n : ℕ}
  → suc m ≤ suc n
    -------------
  → m ≤ n
inv-s≤s (s≤s m≤n) = m≤n

inv-z≤n : {m : ℕ}
  → m ≤ zero
    --------
  → m ≡ zero
inv-z≤n z≤n = refl

{-
Exercise orderings (practice)

Give an example of a preorder that is not a partial order.
-}

-- string-length ordering on finite length binary strings

{-
Give an example of a partial order that is not a total order.
-}

-- R = {(a, a), (a, b), (b, b) (c, c)

≤-refl : {n : ℕ}
    -----
  → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : {m n p : ℕ}
  → m ≤ n
  → n ≤ p
    -----
  → m ≤ p
≤-trans z≤n       _          =  z≤n
≤-trans (s≤s m≤n) (s≤s n≤p)  =  s≤s (≤-trans m≤n n≤p)

≤-trans′ : (m n p : ℕ)
  → m ≤ n
  → n ≤ p
    -----
  → m ≤ p
≤-trans′ zero    _       _       z≤n       _          =  z≤n
≤-trans′ (suc m) (suc n) (suc p) (s≤s m≤n) (s≤s n≤p)  =  s≤s (≤-trans′ m n p m≤n n≤p)

≤-antisym : {m n : ℕ}
  → m ≤ n
  → n ≤ m
    -----
  → m ≡ n
≤-antisym z≤n       z≤n        =  refl
≤-antisym (s≤s m≤n) (s≤s n≤m)  = cong suc (≤-antisym m≤n n≤m)

{-
Exercise ≤-antisym-cases (practice)

The above proof omits cases where one argument is z≤n and one argument is s≤s. Why is it ok to omit them?
-}

-- This case is impossible.

data Total (m n : ℕ) : Set where

  forward :
      m ≤ n
      ---------
    → Total m n

  flipped :
      n ≤ m
      ---------
    → Total m n

data Total′ : ℕ → ℕ → Set where

  forward′ : {m n : ℕ}
    → m ≤ n
      ----------
    → Total′ m n

  flipped′ : {m n : ℕ}
    → n ≤ m
      ----------
    → Total′ m n

≤-total : (m n : ℕ) → Total m n
≤-total zero    n                         =  forward z≤n
≤-total (suc m) zero                      =  flipped z≤n
≤-total (suc m) (suc n) with ≤-total m n
...                        | forward m≤n  =  forward (s≤s m≤n)
...                        | flipped n≤m  =  flipped (s≤s n≤m)

≤-total′ : (m n : ℕ) → Total m n
≤-total′ zero    n        =  forward z≤n
≤-total′ (suc m) zero     =  flipped z≤n
≤-total′ (suc m) (suc n)  =  helper (≤-total′ m n)
  where
    helper : Total m n → Total (suc m) (suc n)
    helper (forward m≤n)  =  forward (s≤s m≤n)
    helper (flipped n≤m)  =  flipped (s≤s n≤m)

≤-total″ : (m n : ℕ) → Total m n
≤-total″ m       zero                      =  flipped z≤n
≤-total″ zero    (suc n)                   =  forward z≤n
≤-total″ (suc m) (suc n) with ≤-total″ m n
...                         | forward m≤n  =  forward (s≤s m≤n)
...                         | flipped n≤m  =  flipped (s≤s n≤m)

+-monoʳ-≤ : (n p q : ℕ)
  → p ≤ q
    -------------
  → n + p ≤ n + q
+-monoʳ-≤ zero    p q p≤q  =  p≤q
+-monoʳ-≤ (suc n) p q p≤q  =  s≤s (+-monoʳ-≤ n p q p≤q)

+-monoˡ-≤ : (m n p : ℕ)
  → m ≤ n
    -------------
  → m + p ≤ n + p
+-monoˡ-≤ m n p m≤n rewrite +-comm m p | +-comm n p = +-monoʳ-≤ p m n m≤n

+-mono-≤ : (m n p q : ℕ)
  → m ≤ n
  → p ≤ q
    -------------
  → m + p ≤ n + q
+-mono-≤ m n p q m≤n p≤q = ≤-trans (+-monoˡ-≤ m n p m≤n) (+-monoʳ-≤ n p q p≤q)

{-
Exercise *-mono-≤ (stretch)
Show that multiplication is monotonic with regard to inequality.
-}

*-monoʳ-≤ : (n p q : ℕ)
  → p ≤ q
    -------------
  → n * p ≤ n * q
*-monoʳ-≤ zero p q p≤q = z≤n
*-monoʳ-≤ (suc n) p q p≤q = +-mono-≤ p q (n * p) (n * q) p≤q (*-monoʳ-≤ n p q p≤q)

*-monoˡ-≤ : (m n p : ℕ)
  → m ≤ n
    -------------
  → m * p ≤ n * p
*-monoˡ-≤ m n p m≤n rewrite *-comm m p | *-comm n p = *-monoʳ-≤ p m n m≤n

*-mono-≤ : (m n p q : ℕ)
  → m ≤ n
  → p ≤ q
    -------------
  → m * p ≤ n * q
*-mono-≤ m n p q m≤n p≤q = ≤-trans (*-monoˡ-≤ m n p m≤n) (*-monoʳ-≤ n p q p≤q)

infix 4 _<_

data _<_ : ℕ → ℕ → Set where

  z<s : {n : ℕ}
      ------------
    → zero < suc n

  s<s : {m n : ℕ}
    → m < n
      -------------
    → suc m < suc n

{-
Exercise <-trans (recommended)
Show that strict inequality is transitive. Use a direct proof. (A later exercise exploits the relation between < and ≤.)
-}

<-trans : {m n p : ℕ}
  → m < n
  → n < p
   -------
  → m < p
<-trans {p = suc _} z<s _   = z<s
<-trans (s<s m<n) (s<s n<p) = s<s (<-trans m<n n<p)

{-
Exercise trichotomy (practice)
Show that strict inequality satisfies a weak version of trichotomy, in the sense that for any m and n that one of the following holds: * m < n, * m ≡ n, or * m > n.

Define m > n to be the same as n < m. You will need a suitable data declaration, similar to that used for totality. (We will show that the three cases are exclusive after we introduce negation.)
-}

data Trichotomy (m n : ℕ) : Set where
  forward : m < n → Trichotomy m n
  equal   : m ≡ n → Trichotomy m n
  flipped : n < m → Trichotomy m n

<-trichotomy : (m n : ℕ) → Trichotomy m n
<-trichotomy zero zero = equal refl
<-trichotomy zero (suc n) = forward z<s
<-trichotomy (suc m) zero = flipped z<s
<-trichotomy (suc m) (suc n) with <-trichotomy m n
... | forward m<n = forward (s<s m<n)
... | equal   m≡n = equal (cong suc m≡n)
... | flipped m>n = flipped (s<s m>n)

{-
Exercise +-mono-< (practice)
Show that addition is monotonic with respect to strict inequality. As with inequality, some additional definitions may be required.
-}

+-monoʳ-< : (p q n : ℕ)
  → p < q
  → n + p < n + q
+-monoʳ-< p q zero p<q = p<q
+-monoʳ-< p q (suc n) p<q = s<s (+-monoʳ-< p q n p<q)

+-monoˡ-< : (m n p : ℕ)
  → m < n
  → m + p < n + p
+-monoˡ-< m n p rewrite +-comm m p | +-comm n p = +-monoʳ-< m n p

+-mono-< : (m n p q : ℕ)
  → m < n
  → p < q
    -------------
  → m + p < n + q
+-mono-< m n p q m<n p<q = <-trans (+-monoˡ-< m n p m<n) (+-monoʳ-< p q n p<q)

{-
Exercise ≤→<, <→≤ (recommended)
Show that suc m ≤ n implies m < n, and conversely.
-}

≤→< : {m n : ℕ} → suc m ≤ n → m < n
≤→< {zero} {suc _} _ = z<s
≤→< {suc m} {suc n} (s≤s suc-m≤n) = s<s (≤→< suc-m≤n)

<→≤ : {m n : ℕ} → m < n → suc m ≤ n
<→≤ {zero} {suc n} m<n = s≤s z≤n
<→≤ {suc m} {suc n} (s<s m<n) = s≤s (<→≤ m<n)

{-
Exercise <-trans-revisited (practice)
Give an alternative proof that strict inequality is transitive, using the relation between strict inequality and inequality and the fact that inequality is transitive.
-}

suc-< : {m n : ℕ}
  → suc m < n
    ---------
  → m < n
suc-< {zero} {suc n} _ = z<s
suc-< {suc m} {suc n} (s<s suc-m<n) = s<s (suc-< suc-m<n)

<-trans-revisited : {m n p : ℕ}
  → m < n
  → n < p
   -------
  → m < p
<-trans-revisited m<n n<p = suc-< (≤→< (≤-trans (s≤s (<→≤ m<n)) (<→≤ n<p)))

data even : ℕ → Set
data odd  : ℕ → Set

data even where
  zero :
      ---------
      even zero

  suc  : {n : ℕ}
    → odd n
      ------------
    → even (suc n)

data odd where
  suc  : {n : ℕ}
    → even n
      -----------
    → odd (suc n)

e+e≡e : {m n : ℕ}
  → even m
  → even n
    ------------
  → even (m + n)

o+e≡o : {m n : ℕ}
  → odd m
  → even n
    -----------
  → odd (m + n)

e+e≡e zero     en  =  en
e+e≡e (suc om) en  =  suc (o+e≡o om en)

o+e≡o (suc em) en  =  suc (e+e≡e em en)

{-
Exercise o+o≡e (stretch)
Show that the sum of two odd numbers is even.
-}

e+o≡o : {m n : ℕ}
  → even m
  → odd n
    -----------
  → odd (m + n)

o+o≡e : {m n : ℕ}
  → odd m
  → odd n
    ------------
  → even (m + n)

e+o≡o zero on = on
e+o≡o (suc om) on = suc (o+o≡e om on)

o+o≡e (suc em) on = suc (e+o≡o em on)

{-
Exercise Bin-predicates (stretch)
Recall that Exercise Bin defines a datatype Bin of bitstrings representing natural numbers. Representations are not unique due to leading zeros. Hence, eleven may be represented by both of the following:

⟨⟩ I O I I
⟨⟩ O O I O I I

Define a predicate

Can : Bin → Set

over all bitstrings that holds if the bitstring is canonical, meaning it has no leading zeros; the first representation of eleven above is canonical, and the second is not. To define it, you will need an auxiliary predicate

One : Bin → Set

that holds only if the bitstring has a leading one. A bitstring is canonical if it has a leading one (representing a positive number) or if it consists of a single zero (representing zero).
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
to zero    = ⟨⟩ O
to (suc x) = inc (to x)

from : Bin → ℕ
from ⟨⟩ = 0
from (lhs O) = 2 * (from lhs)
from (lhs I) = 1 + 2 * (from lhs)

data One : Bin → Set
data Can : Bin → Set

data One where
  one : One (⟨⟩ I)
  _O : {b : Bin} → One b → One (b O)
  _I : {b : Bin} → One b → One (b I)

data Can where
  single-zero : Can (⟨⟩ O)
  leading-one : {b : Bin} → One b → Can b

{-
Show that increment preserves canonical bitstrings:

Can b
------------
Can (inc b)
-}

can-inc : {b : Bin}
  → Can b
    ----------
  → Can (inc b)
can-inc single-zero = leading-one one
can-inc (leading-one one) = leading-one (one O)
can-inc (leading-one (x O)) = leading-one (x I)
can-inc (leading-one (x I)) = leading-one ((one-inc x) O)
  where
    one-inc : {b : Bin}
      → One b
        ----------
      → One (inc b)
    one-inc one = one O
    one-inc (oneb O) = oneb I
    one-inc (oneb I) = (one-inc oneb) O

{-
Show that converting a natural to a bitstring always yields a canonical bitstring:

----------
Can (to n)
-}

can-to : {n : ℕ}
    ----------
  → Can (to n)
can-to {zero} = single-zero
can-to {suc n} = can-inc (can-to {n})

{-
Show that converting a canonical bitstring to a natural and back is the identity:

Can b
---------------
to (from b) ≡ b

Hint: For each of these, you may first need to prove related properties of One. It may also help to prove the following:

One b
----------
1 ≤ from b

1 ≤ n
---------------------
to (2 * n) ≡ (to n) O
-}

≤-addʳ : {m n p : ℕ}
  → m ≤ n
    ---------
  → m ≤ n + p
≤-addʳ z≤n = z≤n
≤-addʳ (s≤s m≤n) = s≤s (≤-addʳ m≤n)

≤-suc : {m n : ℕ}
  → m ≤ n
    ---------
  → m ≤ suc n
≤-suc z≤n = z≤n
≤-suc (s≤s m≤n) = s≤s (≤-suc m≤n)

1≤from : {b : Bin}
  → One b
    ----------
  → 1 ≤ from b
1≤from one = s≤s z≤n
1≤from {b O} (oneb O) rewrite +-identityʳ (from b) = ≤-addʳ (1≤from oneb)
1≤from {b I} (oneb I) rewrite +-identityʳ (from b) = ≤-suc (≤-addʳ (1≤from oneb))

open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)
open import plfa.part1.Induction using (+-suc)

inc-to-double : {n : ℕ}
  → inc (to (suc (2 * n))) ≡ inc (to n) O
inc-to-double {zero} = refl
inc-to-double {suc n} rewrite +-suc n (n + zero)
  = cong inc (cong inc (inc-to-double {n}))

to-2-O : {n : ℕ}
  → 1 ≤ n
    ---------------------
  → to (2 * n) ≡ (to n) O
to-2-O {suc n} 1≤n rewrite +-suc n (n + zero) = inc-to-double {n}

can-to-from : {b : Bin}
  → Can b
    ---------------
  → to (from b) ≡ b
can-to-from single-zero = refl
can-to-from (leading-one one) = refl
can-to-from {b O} (leading-one (x O)) =
  begin
    to (from b + (from b + zero))
  ≡⟨ to-2-O (1≤from x) ⟩
    to (from b) O
  ≡⟨ cong (_O) (can-to-from (leading-one x)) ⟩
    b O
  ∎
can-to-from {b I} (leading-one (x I))
  rewrite to-2-O (1≤from x)
          | can-to-from (leading-one x) = refl
