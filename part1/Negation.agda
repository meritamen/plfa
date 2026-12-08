module plfa.part1.Negation where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Relation.Nullary.Negation using (contradiction)
open import plfa.part1.Isomorphism using (_≃_; extensionality; _≲_)

¬_ : Set → Set
¬ A = A → ⊥

¬-elim : {A : Set}
  → ¬ A
  → A
    ---
  → ⊥
¬-elim ¬x x = ¬x x

infix 3 ¬_

¬¬-intro : {A : Set}
  → A
    -----
  -- → ¬ ¬ A
  → ((A → ⊥) → ⊥ )
¬¬-intro x  =  λ{¬x → ¬x x}

¬¬-intro′ : {A : Set}
  → A
    -----
  → ¬ ¬ A
¬¬-intro′ x ¬x = ¬x x

¬¬¬-elim : {A : Set}
  → ¬ ¬ ¬ A
    -------
  → ¬ A
¬¬¬-elim ¬¬¬x x  =  ¬¬¬x (¬¬-intro x)

contraposition : {A B : Set}
  → (A → B)
    -----------
  → (¬ B → ¬ A)
contraposition f ¬y x = ¬y (f x)

_≢_ : {A : Set} → A → A → Set
x ≢ y  =  ¬ (x ≡ y)

_ : 1 ≢ 2
_ = λ()

peano : {m : ℕ} → zero ≢ suc m
peano = λ()

id : ⊥ → ⊥
id x = x

id′ : ⊥ → ⊥
id′ ()

id≡id′ : id ≡ id′
id≡id′ = extensionality (λ())

assimilation : {A : Set} (¬x ¬x′ : ¬ A) → ¬x ≡ ¬x′
assimilation ¬x ¬x′ = extensionality (λ x → contradiction x ¬x)

{-
Exercise <-irreflexive (recommended)
Using negation, show that strict inequality is irreflexive, that is, n < n holds for no n.
-}
open import plfa.part1.Relations using (_<_; z<s; s<s)

<-irreflexive : {n : ℕ}
  → ¬ n < n
<-irreflexive (s<s n<n) = <-irreflexive n<n

{-
Exercise trichotomy (practice)
Show that strict inequality satisfies trichotomy, that is, for any naturals m and n exactly one of the following holds:

m < n
m ≡ n
m > n

Here “exactly one” means that not only one of the three must hold, but that when one holds the negation of the other two must also hold.
-}

inv-≡ : {x y : ℕ} → suc x ≡ suc y → x ≡ y
inv-≡ refl = refl

inv-< : {x y : ℕ} → suc x < suc y → x < y
inv-< (s<s x<y) = x<y

data Trichotomy (m n : ℕ) : Set where
  forward : m < n → ¬ m ≡ n → ¬ n < m → Trichotomy m n
  equal : ¬ m < n → m ≡ n → ¬ n < m → Trichotomy m n
  flipped : ¬ m < n → ¬ m ≡ n → n < m → Trichotomy m n

trichotomy : (m n : ℕ) → Trichotomy m n
trichotomy zero zero = equal (λ()) refl (λ())
trichotomy zero (suc n) = forward z<s (λ()) λ()
trichotomy (suc m) zero = flipped (λ()) (λ()) z<s
trichotomy (suc m) (suc n) with trichotomy m n
... | forward m<n ¬m≡n ¬n<m = forward (s<s m<n) (λ x → ¬m≡n (inv-≡ x)) (λ x → ¬n<m (inv-< x))
... | equal ¬m<n m≡n ¬n<m = equal (λ x → ¬m<n (inv-< x)) (cong suc m≡n) (λ x → ¬n<m (inv-< x))
... | flipped ¬m<n ¬m≡n n<m = flipped (λ x → ¬m<n (inv-< x)) (λ x → ¬m≡n (inv-≡ x)) (s<s n<m)

{-
Exercise ⊎-dual-× (recommended)
Show that conjunction, disjunction, and negation are related by a version of De Morgan’s Law.

¬ (A ⊎ B) ≃ (¬ A) × (¬ B)
This result is an easy consequence of something we’ve proved previously.
-}

open import Function using (_∘_)

⊎-dual-× : {A B : Set} → ¬ (A ⊎ B) ≃ (¬ A) × (¬ B)
⊎-dual-× =
  record
    { to = λ x →  ⟨ x ∘ inj₁ , x ∘ inj₂ ⟩
    ; from = λ { (⟨ A→⊥ , _ ⟩) (inj₁ a) → A→⊥ a
               ; (⟨ _ , B→⊥ ⟩) (inj₂ b) → B→⊥ b }
    ; from∘to = λ x → refl
    ; to∘from = λ y → refl
    }

{-
Do we also have the following?

¬ (A × B) ≃ (¬ A) ⊎ (¬ B)
If so, prove; if not, can you give a relation weaker than isomorphism that relates the two sides?
-}

-- No
_ : {A B : Set } → (¬ A) ⊎ (¬ B) → ¬ (A × B)
_ = λ { (inj₁ ¬A) ⟨ a , _ ⟩  → ¬A a
      ; (inj₂ ¬B) ⟨ _ , b ⟩ → ¬B b  }

postulate
  em : {A : Set} → A ⊎ ¬ A

em-irrefutable : {A : Set} → ¬ ¬ (A ⊎ ¬ A)
em-irrefutable k = k (inj₂ λ{x → k (inj₁ x)})

{-
Exercise Classical (stretch)
Consider the following principles:

Excluded Middle: A ⊎ ¬ A, for all A
Double Negation Elimination: ¬ ¬ A → A, for all A
Peirce’s Law: ((A → B) → A) → A, for all A and B.
Implication as disjunction: (A → B) → ¬ A ⊎ B, for all A and B.
De Morgan: ¬ (¬ A × ¬ B) → A ⊎ B, for all A and B.

Show that each of these implies all the others.
-}

em→dbe : {A : Set} →  A ⊎ ¬ A → ¬ ¬ A → A
em→dbe (inj₁ x) ¬¬A = x
em→dbe (inj₂ y) ¬¬A = ⊥-elim (¬¬A y)

dbe→peirce : {A B : Set} → (¬ ¬ A → A) → ((A → B) → A) → A
dbe→peirce x y = x λ { k → k (y λ {a → ⊥-elim (k a) }) }

peirce→iad : ({P Q : Set} → ((P → Q) → P) → P) → {A B : Set} → (A → B) → ¬ A ⊎ B
peirce→iad peirce {A} {B} y with lem
  where
    lem : A ⊎ ¬ A
    lem = peirce {A ⊎ ¬ A} {⊥} (λ k → inj₂ (λ a → k (inj₁ a)))
... | inj₁ a = inj₂ (y a)
... | inj₂ na = inj₁ na

iad→demorgan : ({A B : Set} → (A → B) → ¬ A ⊎ B)
             → {A B : Set} → ¬ (¬ A × ¬ B) → A ⊎ B
iad→demorgan x {A} {B} y with x {A} {A} (λ a → a)
... | inj₂ a  = inj₁ a
... | inj₁ ¬a with x {B} {B} (λ b → b)
...   | inj₂ b  = inj₂ b
...   | inj₁ ¬b = ⊥-elim (y ⟨ ¬a , ¬b ⟩ )

demorgan→em : ({A B : Set} → (¬ (¬ A × ¬ B) → A ⊎ B)) → {A : Set} → A ⊎ ¬ A
demorgan→em x {A} = x λ {k → proj₂ k (proj₁ k) }

{-
Exercise Stable (stretch)
Say that a formula is stable if double negation elimination holds for it:

Stable : Set → Set
Stable A = ¬ ¬ A → A

Show that any negated formula is stable, and that the conjunction of two stable formulas is stable.
-}
Stable : Set → Set
Stable A = ¬ ¬ A → A

stable-¬ : {A : Set} → Stable (¬ A)
stable-¬ = ¬¬¬-elim

stable-conjection : {A B : Set} → Stable A → Stable B → Stable (A × B)
stable-conjection sa sb = λ {x → ⟨ sa (λ na → x λ x₁ → na (proj₁ x₁) )
                                 , sb (λ nb → x λ x₂ → nb (proj₂ x₂) ) ⟩ }
