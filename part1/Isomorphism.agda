module plfa.part1.Isomorphism where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; cong-app; sym)
open Eq.≡-Reasoning
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-comm; +-suc)

_∘_ : {A B C : Set} → (B → C) → (A → B) → (A → C)
(g ∘ f) x  = g (f x)

_∘′_ : {A B C : Set} → (B → C) → (A → B) → (A → C)
g ∘′ f  =  λ x → g (f x)

postulate
  extensionality : {A B : Set} {f g : A → B}
    → ((x : A) → f x ≡ g x)
      -----------------------
    → f ≡ g

_+′_ : ℕ → ℕ → ℕ
m +′ zero  = m
m +′ suc n = suc (m +′ n)

same-app : (m n : ℕ) → m +′ n ≡ m + n
same-app m n rewrite +-comm m n = helper m n
  where
  helper : (m n : ℕ) → m +′ n ≡ n + m
  helper m zero    = refl
  helper m (suc n) = cong suc (helper m n)

same : _+′_ ≡ _+_
same = extensionality (λ m → extensionality (λ n → same-app m n))

postulate
  ∀-extensionality : {A : Set} {B : A → Set} {f g : (x : A) → B x}
    → ((x : A) → f x ≡ g x)
      -----------------------
    → f ≡ g

infix 0 _≃_
record _≃_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A
    from∘to : (x : A) → from (to x) ≡ x
    to∘from : (y : B) → to (from y) ≡ y
open _≃_

data _≃′_ (A B : Set): Set where
  mk-≃′ :  (to : A → B) →
           (from : B → A) →
           (from∘to : ((x : A) → from (to x) ≡ x)) →
           (to∘from : ((y : B) → to (from y) ≡ y)) →
          A ≃′ B

to′ : {A B : Set} → (A ≃′ B) → (A → B)
to′ (mk-≃′ f g g∘f f∘g) = f

from′ : {A B : Set} → (A ≃′ B) → (B → A)
from′ (mk-≃′ f g g∘f f∘g) = g

from∘to′ : {A B : Set} → (A≃B : A ≃′ B) → ((x : A) → from′ A≃B (to′ A≃B x) ≡ x)
from∘to′ (mk-≃′ f g g∘f f∘g) = g∘f

to∘from′ : {A B : Set} → (A≃B : A ≃′ B) → ((y : B) → to′ A≃B (from′ A≃B y) ≡ y)
to∘from′ (mk-≃′ f g g∘f f∘g) = f∘g

≃-refl : {A : Set}
    -----
  → A ≃ A
≃-refl =
  record
    { to      = λ{x → x}
    ; from    = λ{y → y}
    ; from∘to = λ{x → refl}
    ; to∘from = λ{y → refl}
    }

≃-sym : {A B : Set}
  → A ≃ B
    -----
  → B ≃ A
≃-sym A≃B =
  record
    { to      = from A≃B
    ; from    = to   A≃B
    ; from∘to = to∘from A≃B
    ; to∘from = from∘to A≃B
    }

≃-trans : {A B C : Set}
  → A ≃ B
  → B ≃ C
    -----
  → A ≃ C
≃-trans A≃B B≃C =
  record
    { to       = to   B≃C ∘ to   A≃B
    ; from     = from A≃B ∘ from B≃C
    ; from∘to  = λ{x →
        begin
          (from A≃B ∘ from B≃C) ((to B≃C ∘ to A≃B) x)
        ≡⟨⟩
          from A≃B (from B≃C (to B≃C (to A≃B x)))
        ≡⟨ cong (from A≃B) (from∘to B≃C (to A≃B x)) ⟩
          from A≃B (to A≃B x)
        ≡⟨ from∘to A≃B x ⟩
          x
        ∎}
    ; to∘from = λ{y →
        begin
          (to B≃C ∘ to A≃B) ((from A≃B ∘ from B≃C) y)
        ≡⟨⟩
          to B≃C (to A≃B (from A≃B (from B≃C y)))
        ≡⟨ cong (to B≃C) (to∘from A≃B (from B≃C y)) ⟩
          to B≃C (from B≃C y)
        ≡⟨ to∘from B≃C y ⟩
          y
        ∎}
     }

module ≃-Reasoning where

  infix  1 ≃-begin_
  infixr 2 _≃⟨_⟩_
  infix  3 _≃-∎

  ≃-begin_ : {A B : Set}
    → A ≃ B
      -----
    → A ≃ B
  ≃-begin A≃B = A≃B

  _≃⟨_⟩_ : (A : Set) {B C : Set}
    → A ≃ B
    → B ≃ C
      -----
    → A ≃ C
  A ≃⟨ A≃B ⟩ B≃C = ≃-trans A≃B B≃C

  _≃-∎ : (A : Set)
      -----
    → A ≃ A
  A ≃-∎ = ≃-refl

open ≃-Reasoning

-- Embedding
infix 0 _≲_
record _≲_ (A B : Set) : Set where
  field
    to      : A → B
    from    : B → A
    from∘to : (x : A) → from (to x) ≡ x
open _≲_

≲-refl : {A : Set} → A ≲ A
≲-refl =
  record
    { to      = λ{x → x}
    ; from    = λ{y → y}
    ; from∘to = λ{x → refl}
    }

≲-trans : {A B C : Set} → A ≲ B → B ≲ C → A ≲ C
≲-trans A≲B B≲C =
  record
    { to      = λ{x → to   B≲C (to   A≲B x)}
    ; from    = λ{y → from A≲B (from B≲C y)}
    ; from∘to = λ{x →
        begin
          from A≲B (from B≲C (to B≲C (to A≲B x)))
        ≡⟨ cong (from A≲B) (from∘to B≲C (to A≲B x)) ⟩
          from A≲B (to A≲B x)
        ≡⟨ from∘to A≲B x ⟩
          x
        ∎}
     }

≲-antisym : {A B : Set}
  → (A≲B : A ≲ B)
  → (B≲A : B ≲ A)
  → (to A≲B ≡ from B≲A)
  → (from A≲B ≡ to B≲A)
    -------------------
  → A ≃ B
≲-antisym A≲B B≲A to≡from from≡to =
  record
    { to      = to A≲B
    ; from    = from A≲B
    ; from∘to = from∘to A≲B
    ; to∘from = λ{y →
        begin
          to A≲B (from A≲B y)
        ≡⟨ cong (to A≲B) (cong-app from≡to y) ⟩
          to A≲B (to B≲A y)
        ≡⟨ cong-app to≡from (to B≲A y) ⟩
          from B≲A (to B≲A y)
        ≡⟨ from∘to B≲A y ⟩
          y
        ∎}
    }

module ≲-Reasoning where

  infix  1 ≲-begin_
  infixr 2 _≲⟨_⟩_
  infix  3 _≲-∎

  ≲-begin_ : {A B : Set}
    → A ≲ B
      -----
    → A ≲ B
  ≲-begin A≲B = A≲B

  _≲⟨_⟩_ : (A : Set) {B C : Set}
    → A ≲ B
    → B ≲ C
      -----
    → A ≲ C
  A ≲⟨ A≲B ⟩ B≲C = ≲-trans A≲B B≲C

  _≲-∎ : (A : Set)
      -----
    → A ≲ A
  A ≲-∎ = ≲-refl

open ≲-Reasoning

{-
Exercise ≃-implies-≲ (practice)
Show that every isomorphism implies an embedding.
-}

≃-implies-≲ : {A B : Set}
  → A ≃ B
    -----
  → A ≲ B
≃-implies-≲ A≃B =
  record
    { to = to A≃B
    ; from = from A≃B
    ; from∘to = from∘to A≃B
    }

{-
Exercise _⇔_ (practice)
Define equivalence of propositions (also known as “if and only if”) as follows:

record _⇔_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A

Show that equivalence is reflexive, symmetric, and transitive.
-}

record _⇔_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A
open _⇔_
infix 3 _⇔_

⇔-refl : {A : Set}
  → A ⇔ A
⇔-refl =
  record
    { to = λ {a → a}
    ; from = λ {a → a}
    }

⇔-sym : {A B : Set}
  → A ⇔ B
    -------
  → B ⇔ A
⇔-sym A⇔B =
  record
    { to = from A⇔B
    ; from = to A⇔B
    }

⇔-trans : {A B C : Set}
  → A ⇔ B
  → B ⇔ C
    -------
  → A ⇔ C
⇔-trans A⇔B B⇔C =
  record
    { to = (to B⇔C) ∘ (to A⇔B)
    ; from = (from A⇔B) ∘ (from B⇔C)
    }

{-
Exercise Bin-embedding (stretch)

Recall that Exercises Bin and Bin-laws define a datatype Bin of bitstrings representing natural numbers, and asks you to define the following functions and predicates:

to : ℕ → Bin
from : Bin → ℕ

which satisfy the following property:

from (to n) ≡ n

Using the above, establish that there is an embedding of ℕ into Bin.
-}

data Bin : Set where
  ⟨⟩ : Bin
  _O : Bin → Bin
  _I : Bin → Bin

inc : Bin → Bin
inc ⟨⟩       = ⟨⟩ I
inc (lhs O) = lhs I
inc (lhs I) = (inc lhs) O

to′′ : ℕ → Bin
to′′ zero    = ⟨⟩ O
to′′ (suc x) = inc (to′′ x)

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; +-identityˡ; *-comm)

from′′ : Bin → ℕ
from′′ ⟨⟩ = 0
from′′ (lhs O) = 2 * (from′′ lhs)
from′′ (lhs I) = 1 + 2 * (from′′ lhs)

from-inc≡suc-from : (b : Bin) → from′′ (inc b) ≡ suc (from′′ b)
from-inc≡suc-from ⟨⟩ = refl
from-inc≡suc-from (b O) = refl
from-inc≡suc-from (b I) =
  begin
    from′′ (inc b) + (from′′ (inc b) + zero)
  ≡⟨ cong (from′′ (inc b) +_) (+-identityʳ (from′′ (inc b))) ⟩
    from′′ (inc b) + from′′ (inc b)
  ≡⟨ cong (from′′ (inc b) +_) (from-inc≡suc-from b) ⟩
    from′′ (inc b) + suc (from′′ b)
  ≡⟨ cong (_+ suc (from′′ b)) (from-inc≡suc-from b) ⟩
    suc (from′′ b + suc (from′′ b))
  ≡⟨ cong suc (+-suc (from′′ b) (from′′ b)) ⟩
    suc (suc (from′′ b + from′′ b))
  ≡⟨ cong suc (cong suc (cong (from′′ b +_) (sym (+-identityʳ (from′′ b))))) ⟩
    suc (suc (from′′ b + (from′′ b + zero)))
  ∎

from-to : (n : ℕ) → from′′ (to′′ n) ≡ n
from-to zero = refl
from-to (suc n) =
  begin
    from′′ (to′′ (suc n))
  ≡⟨⟩
    from′′ (inc (to′′ n))
  ≡⟨ from-inc≡suc-from (to′′ n) ⟩
    suc (from′′ (to′′ n))
  ≡⟨ cong suc (from-to n) ⟩
    suc n
  ∎

ℕ≲Bin : ℕ ≲ Bin
ℕ≲Bin =
  record
    { to = to′′
    ; from = from′′
    ; from∘to = from-to
    }

{-
Why do to and from not form an isomorphism?
-}

-- Because to (from b) ≡ b do not hold
