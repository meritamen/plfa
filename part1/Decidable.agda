module plfa.part1.Decidable where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open Eq.≡-Reasoning
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)
  renaming (contradiction to ¬¬-intro)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import plfa.part1.Relations using (_<_; z<s; s<s)
open import plfa.part1.Isomorphism using (_⇔_)

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where

  z≤n : ∀ {n : ℕ}
      --------
    → zero ≤ n

  s≤s : ∀ {m n : ℕ}
    → m ≤ n
      -------------
    → suc m ≤ suc n

2≤4 : 2 ≤ 4
2≤4 = s≤s (s≤s z≤n)

¬4≤2 : ¬ (4 ≤ 2)
¬4≤2 (s≤s (s≤s ()))

data Bool : Set where
  true  : Bool
  false : Bool

infix 4 _≤ᵇ_

_≤ᵇ_ : ℕ → ℕ → Bool
zero ≤ᵇ n       =  true
suc m ≤ᵇ zero   =  false
suc m ≤ᵇ suc n  =  m ≤ᵇ n

_ : (2 ≤ᵇ 4) ≡ true
_ =
  begin
    2 ≤ᵇ 4
  ≡⟨⟩
    1 ≤ᵇ 3
  ≡⟨⟩
    0 ≤ᵇ 2
  ≡⟨⟩
    true
  ∎

_ : (4 ≤ᵇ 2) ≡ false
_ =
  begin
    4 ≤ᵇ 2
  ≡⟨⟩
    3 ≤ᵇ 1
  ≡⟨⟩
    2 ≤ᵇ 0
  ≡⟨⟩
    false
  ∎

T : Bool → Set
T true   =  ⊤
T false  =  ⊥

T→≡ : ∀ (b : Bool) → T b → b ≡ true
T→≡ true tt   =  refl
T→≡ false ()

≡→T : ∀ {b : Bool} → b ≡ true → T b
≡→T refl  =  tt

≤ᵇ→≤ : ∀ (m n : ℕ) → T (m ≤ᵇ n) → m ≤ n
≤ᵇ→≤ zero    n       tt  =  z≤n
≤ᵇ→≤ (suc m) zero    ()
≤ᵇ→≤ (suc m) (suc n) t   =  s≤s (≤ᵇ→≤ m n t)

≤→≤ᵇ : ∀ {m n : ℕ} → m ≤ n → T (m ≤ᵇ n)
≤→≤ᵇ z≤n        =  tt
≤→≤ᵇ (s≤s m≤n)  =  ≤→≤ᵇ m≤n

data Dec (A : Set) : Set where
  yes :   A → Dec A
  no  : ¬ A → Dec A

¬s≤z : ∀ {m : ℕ} → ¬ (suc m ≤ zero)
¬s≤z ()

¬s≤s : ∀ {m n : ℕ} → ¬ (m ≤ n) → ¬ (suc m ≤ suc n)
¬s≤s ¬m≤n (s≤s m≤n) = ¬m≤n m≤n

_≤?_ : ∀ (m n : ℕ) → Dec (m ≤ n)
zero  ≤? n                   =  yes z≤n
suc m ≤? zero                =  no ¬s≤z
{- Agda 2.9.0
Use inline anonymous functions then Agda may have trouble normalising evidence of negation
-}

suc m ≤? suc n with m ≤? n
...               | yes m≤n  =  yes (s≤s m≤n)
...               | no ¬m≤n  =  no (¬s≤s ¬m≤n)

_ : 2 ≤? 4 ≡ yes (s≤s (s≤s z≤n))
_ = refl

_ : 4 ≤? 2 ≡ no (¬s≤s (¬s≤s ¬s≤z))
_ = refl

{-
Exercise _<?_ (recommended)
Analogous to the function above, define a function to decide strict inequality:

postulate
  _<?_ : ∀ (m n : ℕ) → Dec (m < n)
-}
¬m<z : ∀ {m : ℕ} → ¬ (m < zero)
¬m<z ()

¬s<s : ∀ {m n : ℕ} → ¬ (m < n) → ¬ (suc m < suc n)
¬s<s ¬m<n (s<s m<n) = ¬m<n m<n

_<?_ : ∀ (m n : ℕ) → Dec (m < n)
0  <? suc _ = yes z<s
_ <? 0 = no ¬m<z
suc m <? suc n with m <? n
... | yes m<n = yes (s<s m<n)
... | no ¬m<n = no (¬s<s ¬m<n)

{-
Exercise _≡ℕ?_ (practice)
Define a function to decide whether two naturals are equal:

postulate
  _≡ℕ?_ : ∀ (m n : ℕ) → Dec (m ≡ n)
-}
open Eq using (cong)
open import plfa.part1.Negation using (inv-≡)

_≡ℕ?_ : ∀ (m n : ℕ) → Dec (m ≡ n)
0 ≡ℕ? 0 = yes refl
suc _ ≡ℕ? 0 = no λ ()
0 ≡ℕ? suc _ = no λ ()
suc m ≡ℕ? suc n with m ≡ℕ? n
... | yes m≡n = yes (cong suc m≡n)
... | no m≢n = no λ x → m≢n (inv-≡ x)

_≤?′_ : ∀ (m n : ℕ) → Dec (m ≤ n)
m ≤?′ n with m ≤ᵇ n | ≤ᵇ→≤ m n | ≤→≤ᵇ {m} {n}
...        | true   | p        | _            = yes (p tt)
...        | false  | _        | ¬p           = no ¬p

⌊_⌋ : ∀ {A : Set} → Dec A → Bool
⌊ yes x ⌋  =  true
⌊ no ¬x ⌋  =  false

_≤ᵇ′_ : ℕ → ℕ → Bool
m ≤ᵇ′ n  =  ⌊ m ≤? n ⌋

toWitness : ∀ {A : Set} {D : Dec A} → T ⌊ D ⌋ → A
toWitness {A} {yes x} tt  =  x
toWitness {A} {no ¬x} ()

fromWitness : ∀ {A : Set} {D : Dec A} → A → T ⌊ D ⌋
fromWitness {A} {yes x} _  =  tt
fromWitness {A} {no ¬x} x  =  ¬x x

≤ᵇ′→≤ : ∀ {m n : ℕ} → T (m ≤ᵇ′ n) → m ≤ n
≤ᵇ′→≤  =  toWitness

≤→≤ᵇ′ : ∀ {m n : ℕ} → m ≤ n → T (m ≤ᵇ′ n)
≤→≤ᵇ′  =  fromWitness

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true  ∧ true  = true
false ∧ _     = false
_     ∧ false = false

infixr 6 _×-dec_

_×-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
yes x ×-dec yes y = yes ⟨ x , y ⟩
no ¬x ×-dec _     = no λ{ ⟨ x , y ⟩ → ¬x x }
_     ×-dec no ¬y = no λ{ ⟨ x , y ⟩ → ¬y y }

infixr 5 _∨_

_∨_ : Bool → Bool → Bool
true  ∨ _      = true
_     ∨ true   = true
false ∨ false  = false

infixr 5 _⊎-dec_

_⊎-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
yes x ⊎-dec _     = yes (inj₁ x)
_     ⊎-dec yes y = yes (inj₂ y)
no ¬x ⊎-dec no ¬y = no λ{ (inj₁ x) → ¬x x ; (inj₂ y) → ¬y y }

not : Bool → Bool
not true  = false
not false = true

¬? : ∀ {A : Set} → Dec A → Dec (¬ A)
¬? (yes x)  =  no (¬¬-intro x)
¬? (no ¬x)  =  yes ¬x

_⊃_ : Bool → Bool → Bool
_     ⊃ true   =  true
false ⊃ _      =  true
true  ⊃ false  =  false

_→-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (A → B)
_     →-dec yes y  =  yes (λ _ → y)
no ¬x →-dec _      =  yes (λ x → ⊥-elim (¬x x))
yes x →-dec no ¬y  =  no (λ f → ¬y (f x))

{-
Exercise erasure (practice)
Show that erasure relates corresponding boolean and decidable operations:

postulate
  ∧-× : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ ∧ ⌊ y ⌋ ≡ ⌊ x ×-dec y ⌋
  ∨-⊎ : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ ∨ ⌊ y ⌋ ≡ ⌊ x ⊎-dec y ⌋
  not-¬ : ∀ {A : Set} (x : Dec A) → not ⌊ x ⌋ ≡ ⌊ ¬? x ⌋
-}
∧-× : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ ∧ ⌊ y ⌋ ≡ ⌊ x ×-dec y ⌋
∧-× (yes x) (yes x₁) = refl
∧-× (yes x) (no x₁) = refl
∧-× (no x) y = refl

∨-⊎ : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ ∨ ⌊ y ⌋ ≡ ⌊ x ⊎-dec y ⌋
∨-⊎ (yes x) y = refl
∨-⊎ (no x) (yes x₁) = refl
∨-⊎ (no x) (no x₁) = refl

not-¬ : ∀ {A : Set} (x : Dec A) → not ⌊ x ⌋ ≡ ⌊ ¬? x ⌋
not-¬ (yes x) = refl
not-¬ (no x) = refl

{-
Exercise iff-erasure (recommended)
Give analogues of the _⇔_ operation from Chapter Isomorphism, operation on booleans and decidables, and also show the corresponding erasure:

postulate
  _iff_ : Bool → Bool → Bool
  _⇔-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (A ⇔ B)
  iff-⇔ : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ iff ⌊ y ⌋ ≡ ⌊ x ⇔-dec y ⌋
-}
_iff_ : Bool → Bool → Bool
true iff false = false
false iff true = false
_ iff _ = true

_⇔-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (A ⇔ B)
yes x ⇔-dec yes x₁ = yes (record { to = λ _ → x₁ ; from = λ _ → x })
yes x ⇔-dec no x₁ = no (λ z → x₁ (z ._⇔_.to x))
no x ⇔-dec yes x₁ = no (λ z → x (z ._⇔_.from x₁))
no x ⇔-dec no x₁ = yes (record { to = λ x₂ → ⊥-elim (x x₂) ; from = λ x₂ → ⊥-elim (x₁ x₂) })

iff-⇔ : ∀ {A B : Set} (x : Dec A) (y : Dec B) → ⌊ x ⌋ iff ⌊ y ⌋ ≡ ⌊ x ⇔-dec y ⌋
iff-⇔ (yes x) (yes x₁) = refl
iff-⇔ (yes x) (no x₁) = refl
iff-⇔ (no x) (yes x₁) = refl
iff-⇔ (no x) (no x₁) = refl

minus : (m n : ℕ) (n≤m : n ≤ m) → ℕ
minus m       zero    _         = m
minus (suc m) (suc n) (s≤s n≤m) = minus m n n≤m

_-_ : (m n : ℕ) {n≤m : T ⌊ n ≤? m ⌋} → ℕ
_-_ m n {n≤m} = minus m n (toWitness n≤m)

_ : 5 - 3 ≡ 2
_ = refl

True : ∀ {Q} → Dec Q → Set
True Q = T ⌊ Q ⌋

_-′_ : (m n : ℕ) {n≤m : True (n ≤? m) } → ℕ
_-′_ m n {n≤m} = minus m n (toWitness n≤m)

{-
Exercise False (practice)
Give analogues of True, toWitness, and fromWitness which work with negated properties. Call these False, toWitnessFalse, and fromWitnessFalse.
-}

False : ∀ {Q} → Dec Q → Set
False Q = T (⌊ ¬? Q ⌋)

toWitnessFalse : ∀ {A : Set} {D : Dec A} → False D → ¬ A
toWitnessFalse {A} {yes x} ()
toWitnessFalse {A} {no x} tt = x

fromWitnessFalse : ∀ {A : Set} {D : Dec A} → ¬ A → False D
fromWitnessFalse {A} {no ¬x} _ = tt
fromWitnessFalse {A} {yes x} y = y x

{-
Exercise Bin-decidable (stretch)
Recall that Exercises Bin, Bin-laws, and Bin-predicates define a datatype Bin of bitstrings representing natural numbers, and asks you to define the following predicates:

One  : Bin → Set
Can  : Bin → Set
Show that both of the above are decidable.

One? : ∀ (b : Bin) → Dec (One b)
Can? : ∀ (b : Bin) → Dec (Can b)
-}

open import plfa.part1.Relations
  using (Bin; ⟨⟩; _I; _O
        ; to; from; inc
        ; Can; single-zero; leading-one
        ; One; one
        ; can-to
        )

One? : ∀ (b : Bin) → Dec (One b)
Can? : ∀ (b : Bin) → Dec (Can b)

¬One⟨⟩O : ¬ One (⟨⟩ O)
¬One⟨⟩O (() O)

¬One⟨⟩ : ¬ One ⟨⟩
¬One⟨⟩ ()

¬O : {b : Bin} → ¬ One b → ¬ One (b O)
¬O ¬Oneb (b O) = ¬Oneb b

O¬I : {b : Bin} → ¬ One (b O) → ¬ One (b O I)
O¬I ¬OnebO (b O I) = ¬OnebO (b O)

I¬I : {b : Bin} → ¬ One (b I) → ¬ One (b I I)
I¬I ¬OnebI (b I I) = ¬OnebI (b I)
I¬I ¬OnebI (one I) = ¬OnebI one

-- This is wrong!
-- ¬I : {b : Bin} → ¬ One b → ¬ One (b I)

One? ⟨⟩ = no λ ()
One? (b O) with One? b
... | yes y = yes (y O)
... | no n = no (¬O n)
One? (b I) with One? b
... | yes y = yes (y I)
... | no n with b
...  | ⟨⟩ = yes one
...  | b I = no (I¬I n)
...  | b O = no (O¬I n)

¬Can⟨⟩ : ¬ Can ⟨⟩
¬Can⟨⟩ (leading-one ())

lemma1 : {b : Bin} → ¬ One (b I) → ¬ Can (b I O)
lemma1 k (leading-one (b I O)) = k (b I)
lemma1 k (leading-one (one O)) = k one

lemma2 : {b : Bin} → ¬ One (b O) → ¬ Can (b O O)
lemma2 k (leading-one (b O O)) = k (b O)

lemma3 : {b : Bin} → ¬ One (b I) → ¬ Can (b I I)
lemma3 k (leading-one (b I I)) = k (b I)
lemma3 k (leading-one (one I)) = k one

lemma4 : {b : Bin} → ¬ One (b O) → ¬ Can (b O I)
lemma4 k (leading-one (b O I)) = k (b O)

Can? ⟨⟩ = no ¬Can⟨⟩
Can? (b O) with One? b
... | yes y = yes (leading-one (y O))
... | no n with b
... | ⟨⟩ = yes single-zero
... | b I = no (lemma1 n)
... | b O = no (lemma2 n)
Can? (b I) with One? b
... | yes y = yes (leading-one (y I))
... | no n with b
... | ⟨⟩ = yes (leading-one one)
... | b I = no (lemma3 n)
... | b O = no (lemma4 n)
