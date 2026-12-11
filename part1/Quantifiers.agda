module plfa.part1.Quantifiers where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Relation.Nullary using (¬_)
open import Data.Product using (_×_; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import plfa.part1.Isomorphism using (_≃_; extensionality; ∀-extensionality)
open import Function using (_∘_)

∀-elim : {A : Set} {B : A → Set}
  → ((x : A) → B x)
  → (M : A)
    -----------------
  → B M
∀-elim L M = L M

{-
Exercise ∀-distrib-× (recommended)
Show that universals distribute over conjunction:

postulate
  ∀-distrib-× : ∀ {A : Set} {B C : A → Set} →
    (∀ (x : A) → B x × C x) ≃ (∀ (x : A) → B x) × (∀ (x : A) → C x)

Compare this with the result (→-distrib-×) in Chapter Connectives.
-}
∀-distrib-× : {A : Set} {B C : A → Set} →
    ((x : A) → B x × C x) ≃ ((x : A) → B x) × ((x : A) → C x)
∀-distrib-× =
  record
    { to = λ x → ⟨ (λ x₁ → x x₁ .proj₁) , (λ x₁ → x x₁ .proj₂) ⟩
    ; from = λ x x₁ → ⟨ x .proj₁ x₁ , x .proj₂ x₁ ⟩
    ; from∘to = λ x → refl
    ; to∘from = λ y → refl
    }

{-
→-distrib-× : {A B C : Set} → (A → B × C) ≃ (A → B) × (A → C)
→-distrib-× =
  record
    { to      = λ{ f → ⟨ proj₁ ∘ f , proj₂ ∘ f ⟩ }
    ; from    = λ{ ⟨ g , h ⟩ → λ x → ⟨ g x , h x ⟩ }
    ; from∘to = λ{ f → refl }
    ; to∘from = λ{ ⟨ g , h ⟩ → refl }
    }

Hmm, nothing special...
-}

{-
Exercise ⊎∀-implies-∀⊎ (practice)

Show that a disjunction of universals implies a universal of disjunctions:

postulate
  ⊎∀-implies-∀⊎ : ∀ {A : Set} {B C : A → Set} →
    (∀ (x : A) → B x) ⊎ (∀ (x : A) → C x) → ∀ (x : A) → B x ⊎ C x

Does the converse hold? If so, prove; if not, explain why.
-}

⊎∀-implies-∀⊎ : {A : Set} {B C : A → Set} →
  ((x : A) → B x) ⊎ ((x : A) → C x) → (x : A) → B x ⊎ C x
⊎∀-implies-∀⊎ (inj₁ k) x = inj₁ (k x)
⊎∀-implies-∀⊎ (inj₂ k) x = inj₂ (k x)

{-
postulate
  ∀⊎-implies-⊎∀ : {A : Set} {B C : A → Set} →
    ((x : A) → B x ⊎ C x) → ((x : A) → B x) ⊎ ((x : A) → C x)

The converse does not hold, because i have no way to construct the form of type ((x : A) → B x) ⊎ ((x : A) → C x).
-}

{-
Exercise ∀-× (practice)
Consider the following type.

data Tri : Set where
  aa : Tri
  bb : Tri
  cc : Tri

Let B be a type indexed by Tri, that is B : Tri → Set. Show that ∀ (x : Tri) → B x is isomorphic to B aa × B bb × B cc.

Hint: you will need to use ∀-extensionality.
-}
data Tri : Set where
  aa : Tri
  bb : Tri
  cc : Tri

data B : Tri → Set where

_ : ((x : Tri) → B x) ≃ B aa × B bb × B cc
_ =
  record
    { to = λ k → ⟨ k aa , ⟨ k bb , k cc ⟩ ⟩
    ; from = λ { (⟨ a , ⟨ _ , _ ⟩ ⟩) aa → a
               ; (⟨ _ , ⟨ b , _ ⟩ ⟩) bb → b
               ; (⟨ _ , ⟨ _ , c ⟩ ⟩) cc → c
               }
    ; from∘to = λ x → ∀-extensionality λ { aa → refl ; bb → refl ; cc → refl}
    ; to∘from = λ y → refl
    }

record Σ (A : Set) (B : A → Set) : Set where
  constructor ⟨_,_⟩
  field
    proj₁ : A
    proj₂ : B proj₁
open Σ

Σ-syntax = Σ
infix 2 Σ-syntax
syntax Σ-syntax A (λ x → Bx) = Σ[ x ∈ A ] Bx

data Σ′ (A : Set) (B : A → Set) : Set where
  ⟨_,_⟩′ : (x : A) → B x → Σ′ A B

proj₁′ : {A : Set} {B : A → Set} → Σ′ A B → A
proj₁′ ⟨ x , y ⟩′ = x

proj₂′ : {A : Set} {B : A → Set} → (w : Σ′ A B) → B (proj₁′ w)
proj₂′ ⟨ x , y ⟩′ = y

_×′_ : Set → Set → Set
A ×′ B = Σ[ x ∈ A ] B

∃ : {A : Set} (B : A → Set) → Set
∃ {A} B = Σ A B

∃-syntax = ∃
syntax ∃-syntax (λ x → B) = ∃[ x ] B

∃-elim : {A : Set} {B : A → Set} {C : Set}
  → ((x : A) → B x → C)
  → ∃[ x ] B x
    ---------------
  → C
∃-elim f ⟨ x , y ⟩ = f x y

∀∃-currying : {A : Set} {B : A → Set} {C : Set}
  → ((x : A) → B x → C) ≃ (∃[ x ] B x → C)
∀∃-currying =
  record
    { to      =  λ{ f → λ{ ⟨ x , y ⟩ → f x y }}
    ; from    =  λ{ g → λ{ x → λ{ y → g ⟨ x , y ⟩ }}}
    ; from∘to =  λ{ f → refl }
    ; to∘from =  λ{ g → refl }
    }

{-
Exercise ∃-distrib-⊎ (recommended)
Show that existentials distribute over disjunction:

postulate
  ∃-distrib-⊎ : ∀ {A : Set} {B C : A → Set} →
    ∃[ x ] (B x ⊎ C x) ≃ (∃[ x ] B x) ⊎ (∃[ x ] C x)
-}
∃-distrib-⊎ : {A : Set} {B C : A → Set} →
    ∃[ x ] (B x ⊎ C x) ≃ (∃[ x ] B x) ⊎ (∃[ x ] C x)
∃-distrib-⊎ =
  record { to = λ { (⟨ l , inj₁ bx ⟩) → inj₁ ⟨ l , bx ⟩
                  ; (⟨ l , inj₂ cx ⟩) → inj₂ ⟨ l , cx ⟩
                  }
         ; from = λ { (inj₁ b) → ⟨ b .Σ.proj₁ , inj₁ (b .Σ.proj₂) ⟩
                    ; (inj₂ c) → ⟨ (c .Σ.proj₁) , (inj₂ (c .Σ.proj₂)) ⟩ }
         ; from∘to = λ { (⟨ l , inj₁ bx ⟩)  → refl
                       ; (⟨ l , inj₂ cx ⟩)  → refl
                       }
         ; to∘from = λ { (inj₁ b) → refl
                      ; (inj₂ c) → refl
                      }
         }

{-
Exercise ∃×-implies-×∃ (practice)
Show that an existential of conjunctions implies a conjunction of existentials:

postulate
  ∃×-implies-×∃ : ∀ {A : Set} {B C : A → Set} →
    ∃[ x ] (B x × C x) → (∃[ x ] B x) × (∃[ x ] C x)
Does the converse hold? If so, prove; if not, explain why.
-}

∃×-implies-×∃ : {A : Set} {B C : A → Set} →
    ∃[ x ] (B x × C x) → (∃[ x ] B x) × (∃[ x ] C x)
∃×-implies-×∃ ⟨ a , ⟨ b , c ⟩ ⟩ = ⟨ ⟨ a , b ⟩ , ⟨ a , c ⟩ ⟩

-- The converse does not hold, because the x that imples B x or C x holds maybe not the same one.

{-
Exercise ∃-⊎ (practice)
Let Tri and B be as in Exercise ∀-×. Show that ∃[ x ] B x is isomorphic to B aa ⊎ B bb ⊎ B cc.
-}
_ : {A : Set} {x : A} → ∃[ x ] B x ≃ B aa ⊎ B bb ⊎ B cc
_ =
  record
    { to = λ { (⟨ aa , bx ⟩) → inj₁ bx
             ; (⟨ bb , bx ⟩) → inj₂ (inj₁ bx)
             ; (⟨ cc , bx ⟩) → inj₂ (inj₂ bx)
             }
    ; from = λ { (inj₁ bx) → ⟨ aa , bx ⟩
               ; (inj₂ (inj₁ bx)) → ⟨ bb , bx ⟩
               ; (inj₂ (inj₂ bx)) → ⟨ cc , bx ⟩
               }
    ; from∘to = λ { ⟨ aa , _ ⟩ → refl
                  ; ⟨ bb , _ ⟩ → refl
                  ; ⟨ cc , _ ⟩ → refl
                  }
    ; to∘from = λ { (inj₁ bx) → refl
                 ; (inj₂ (inj₁ bx)) → refl
                 ; (inj₂ (inj₂ bx)) → refl
                 }
    }

data even : ℕ → Set
data odd  : ℕ → Set

data even where

  even-zero : even zero

  even-suc : {n : ℕ}
    → odd n
      ------------
    → even (suc n)

data odd where
  odd-suc : {n : ℕ}
    → even n
      -----------
    → odd (suc n)

even-∃ : {n : ℕ} → even n → ∃[ m ] (    m * 2 ≡ n)
odd-∃  : {n : ℕ} →  odd n → ∃[ m ] (1 + m * 2 ≡ n)

even-∃ even-zero                       =  ⟨ zero , refl ⟩
even-∃ (even-suc o) with odd-∃ o
...                    | ⟨ m , refl ⟩  =  ⟨ suc m , refl ⟩

odd-∃  (odd-suc e)  with even-∃ e
...                    | ⟨ m , refl ⟩  =  ⟨ m , refl ⟩


∃-even : {n : ℕ} → ∃[ m ] (    m * 2 ≡ n) → even n
∃-odd  : {n : ℕ} → ∃[ m ] (1 + m * 2 ≡ n) →  odd n

∃-even ⟨  zero , refl ⟩  =  even-zero
∃-even ⟨ suc m , refl ⟩  =  even-suc (∃-odd ⟨ m , refl ⟩)

∃-odd  ⟨     m , refl ⟩  =  odd-suc (∃-even ⟨ m , refl ⟩)

{-
Exercise ∃-even-odd (practice)
How do the proofs become more difficult if we replace m * 2 and 1 + m * 2 by 2 * m and 2 * m + 1? Rewrite the proofs of ∃-even and ∃-odd when restated in this way.
-}

open import Data.Nat.Properties using (+-identityʳ; +-suc; *-comm; +-comm)

∃-even′ : {n : ℕ} → ∃[ m ] (    2 * m ≡ n) → even n
∃-odd′  : {n : ℕ} → ∃[ m ] (2 * m + 1 ≡ n) →  odd n

∃-even′ ⟨ zero , refl ⟩ = even-zero
∃-even′ ⟨ suc m , refl ⟩ rewrite *-comm 2 (suc m) = even-suc (∃-odd ⟨ m , refl ⟩)
∃-odd′ ⟨ m , refl ⟩ rewrite *-comm 2 m | +-comm (m * 2) 1 = odd-suc (∃-even ⟨ m , refl ⟩)

{-
Exercise ∃-+-≤ (practice)
Show that y ≤ z holds if and only if there exists a x such that x + y ≡ z.
-}

open import plfa.part1.Isomorphism using (_⇔_)
open import Data.Nat using (_≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans)
open Eq using (cong; trans; subst)

n≤suc-n : (n : ℕ) → n ≤ suc n
n≤suc-n zero    = z≤n
n≤suc-n (suc n) = s≤s (n≤suc-n n)

y≤x+y : (x y : ℕ) → y ≤ x + y
y≤x+y zero    y = ≤-refl
y≤x+y (suc x) y = ≤-trans (y≤x+y x y) (n≤suc-n (x + y))

≤→∃ : {y z : ℕ} → y ≤ z → ∃[ x ] (x + y ≡ z)
≤→∃ {zero}  {z} z≤n = ⟨ z , +-identityʳ z ⟩
≤→∃ {suc y} {suc z} (s≤s y≤z) with ≤→∃ y≤z
... | ⟨ x , x+y≡z ⟩ = ⟨ x , trans (+-suc x y) (cong suc x+y≡z) ⟩

∃-+-≤ : {y z : ℕ} → y ≤ z ⇔ ∃[ x ] (x + y ≡ z)
∃-+-≤ =
  record
    { to   = ≤→∃
    ; from = λ { ⟨ x , x+y≡z ⟩ → subst (_ ≤_) x+y≡z (y≤x+y x _) }
    }

¬∃≃∀¬ : {A : Set} {B : A → Set}
  → (¬ ∃[ x ] B x) ≃ ∀ x → ¬ B x
¬∃≃∀¬ =
  record
    { to      =  λ{ ¬∃xy x y → ¬∃xy ⟨ x , y ⟩ }
    ; from    =  λ{ ∀¬xy ⟨ x , y ⟩ → ∀¬xy x y }
    ; from∘to =  λ{ ¬∃xy → refl }
    ; to∘from =  λ{ ∀¬xy → refl }
    }

{-
Exercise ∃¬-implies-¬∀ (recommended)
Show that existential of a negation implies negation of a universal:

postulate
  ∃¬-implies-¬∀ : ∀ {A : Set} {B : A → Set}
    → ∃[ x ] (¬ B x)
      --------------
    → ¬ (∀ x → B x)
Does the converse hold? If so, prove; if not, explain why.
-}

∃¬-implies-¬∀ : {A : Set} {B : A → Set}
    → ∃[ x ] (¬ B x)
      --------------
    → ¬ (∀ x → B x)
∃¬-implies-¬∀ ⟨ x , y ⟩ = λ x₁ → y (x₁ x)

{-
Exercise Bin-isomorphism (stretch)
Recall that Exercises Bin, Bin-laws, and Bin-predicates define a datatype Bin of bitstrings representing natural numbers, and asks you to define the following functions and predicates:

to   : ℕ → Bin
from : Bin → ℕ
Can  : Bin → Set

And to establish the following properties:

from (to n) ≡ n

----------
Can (to n)

Can b
---------------
to (from b) ≡ b

Using the above, establish that there is an isomorphism between ℕ and ∃[ b ] Can b.

We recommend proving the following lemmas which show that, for a given binary number b, there is only one proof of One b and similarly for Can b.

≡One : ∀ {b : Bin} (o o′ : One b) → o ≡ o′

≡Can : ∀ {b : Bin} (c c′ : Can b) → c ≡ c′

Many of the alternatives for proving to∘from turn out to be tricky. However, the proof can be straightforward if you use the following lemma, which is a corollary of ≡Can.

proj₁≡→Can≡ : {c c′ : ∃[ b ] Can b} → proj₁ c ≡ proj₁ c′ → c ≡ c′
-}

open import plfa.part1.Relations
  using (Bin; ⟨⟩; _I; _O
        ; to; from; inc
        ; Can; single-zero; leading-one
        ; One; one
        ; can-to
        )

postulate
  from-to→can-to : {n : ℕ}
    → from (to n) ≡ n
      ----------
    → Can (to n)

  can→to-from : {b : Bin}
    → Can b
      ---------------
    → to (from b) ≡ b

open Eq using (sym)
open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)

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
  ≡⟨ cong suc (cong suc (cong (from b +_) (sym (+-identityʳ (from b))))) ⟩
    suc (suc (from b + (from b + zero)))
  ∎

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
≡One : {b : Bin} (o o′ : One b) → o ≡ o′
≡One one one = refl
≡One (l O) (r O) = cong (_O) (≡One l r)
≡One (l I) (r I) = cong (_I) (≡One l r)

≡Can : {b : Bin} (c c′ : Can b) → c ≡ c′
≡Can single-zero single-zero = refl
≡Can single-zero (leading-one (() O))
≡Can (leading-one (() O)) single-zero
≡Can (leading-one l) (leading-one r) = cong leading-one (≡One l r)

proj₁≡→Can≡ : {c c′ : ∃[ b ] Can b} → proj₁ c ≡ proj₁ c′ → c ≡ c′
proj₁≡→Can≡ {⟨ b , c ⟩} {⟨ b′ , c′ ⟩} refl = cong (λ x → ⟨ b , x ⟩) (≡Can c c′)

_ : ℕ ≃ ∃[ b ] Can b
_ =
  record
    { to = λ n → ⟨ (to n) , can-to {n} ⟩
    ; from = λ (⟨ b , canb ⟩) → from b
    ; from∘to = λ n → from-to n
    ; to∘from = λ (⟨ b , canb ⟩) → proj₁≡→Can≡ (can→to-from canb)
    }

