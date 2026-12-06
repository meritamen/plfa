module plfa.part1.Connectives where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open Eq.≡-Reasoning
open import Data.Nat using (ℕ)
open import Function using (_∘_)
open import plfa.part1.Isomorphism using (_≃_; _≲_; extensionality; _⇔_)
open plfa.part1.Isomorphism.≃-Reasoning

record _×_ (A B : Set) : Set where
  constructor ⟨_,_⟩
  field
    proj₁ : A
    proj₂ : B
open _×_

η-× : {A B : Set} (w : A × B) → ⟨ proj₁ w , proj₂ w ⟩ ≡ w
η-× w = refl

infixr 2 _×_

data _×′_ (A B : Set) : Set where

  ⟨_,_⟩′ :
      A
    → B
      -----
    → A ×′ B

proj₁′ : {A B : Set}
  → A ×′ B
    -----
  → A
proj₁′ ⟨ x , y ⟩′ = x

proj₂′ : {A B : Set}
  → A ×′ B
    -----
  → B
proj₂′ ⟨ x , y ⟩′ = y

η-×′ : {A B : Set} (w : A ×′ B) → ⟨ proj₁′ w , proj₂′ w ⟩′ ≡ w
η-×′ ⟨ x , y ⟩′
  {-
  for record types, η-equality holds by definition, but for data types have to
  pattern match know that η-equality holds:
  -}
  = refl

data Bool : Set where
  true  : Bool
  false : Bool

data Tri : Set where
  aa : Tri
  bb : Tri
  cc : Tri

×-count : Bool × Tri → ℕ
×-count ⟨ true  , aa ⟩  =  1
×-count ⟨ true  , bb ⟩  =  2
×-count ⟨ true  , cc ⟩  =  3
×-count ⟨ false , aa ⟩  =  4
×-count ⟨ false , bb ⟩  =  5
×-count ⟨ false , cc ⟩  =  6

×-comm : {A B : Set} → A × B ≃ B × A
×-comm =
  record
    { to       =  λ{ ⟨ x , y ⟩ → ⟨ y , x ⟩ }
    ; from     =  λ{ ⟨ y , x ⟩ → ⟨ x , y ⟩ }
    ; from∘to  =  λ{ _ → refl }
    ; to∘from  =  λ{ _ → refl }
    }

×-assoc : {A B C : Set} → (A × B) × C ≃ A × (B × C)
×-assoc =
  record
    { to      = λ{ ⟨ ⟨ x , y ⟩ , z ⟩ → ⟨ x , ⟨ y , z ⟩ ⟩ }
    ; from    = λ{ ⟨ x , ⟨ y , z ⟩ ⟩ → ⟨ ⟨ x , y ⟩ , z ⟩ }
    ; from∘to = λ{ _ → refl }
    ; to∘from = λ{ _ → refl }
    }

open _⇔_

{-
Exercise ⇔≃× (practice)
Show that A ⇔ B as defined earlier is isomorphic to (A → B) × (B → A).
-}
⇔≃× : {A B : Set} → A ⇔ B ≃ (A → B) × (B → A)
⇔≃× =
  record
    { to =  λ {A⇔B → ⟨ to A⇔B , from A⇔B ⟩ }
    ; from = λ { ⟨ A→B , B→A ⟩  → record { to = A→B ; from = B→A } }
    ; from∘to = λ { _ → refl }
    ; to∘from = λ { _ → refl }
    }

record ⊤ : Set where
  constructor tt

η-⊤ : (w : ⊤) → tt ≡ w
η-⊤ w = refl

truth : ⊤
truth = _

data ⊤′ : Set where

  tt′ :
    --
    ⊤′

η-⊤′ : (w : ⊤′) → tt′ ≡ w
η-⊤′ tt′ = refl

⊤-count : ⊤ → ℕ
⊤-count tt = 1

⊤-identityˡ : {A : Set} → ⊤ × A ≃ A
⊤-identityˡ =
  record
    { to      = λ{ ⟨ tt , x ⟩ → x }
    ; from    = λ{ x → ⟨ tt , x ⟩ }
    ; from∘to = λ{ ⟨ tt , x ⟩ → refl }
    ; to∘from = λ{ x → refl }
    }

⊤-identityʳ : {A : Set} → (A × ⊤) ≃ A
⊤-identityʳ {A} =
  ≃-begin
    (A × ⊤)
  ≃⟨ ×-comm ⟩
    (⊤ × A)
  ≃⟨ ⊤-identityˡ ⟩
    A
  ≃-∎

data _⊎_ (A B : Set) : Set where

  inj₁ :
      A
      -----
    → A ⊎ B

  inj₂ :
      B
      -----
    → A ⊎ B

case-⊎ : {A B C : Set}
  → (A → C)
  → (B → C)
  → A ⊎ B
    -----------
  → C
case-⊎ f g (inj₁ x) = f x
case-⊎ f g (inj₂ y) = g y

η-⊎ : {A B : Set} (w : A ⊎ B) → case-⊎ inj₁ inj₂ w ≡ w
η-⊎ (inj₁ x) = refl
η-⊎ (inj₂ y) = refl

uniq-⊎ : {A B C : Set} (h : A ⊎ B → C) (w : A ⊎ B) →
  case-⊎ (h ∘ inj₁) (h ∘ inj₂) w ≡ h w
uniq-⊎ h (inj₁ x) = refl
uniq-⊎ h (inj₂ y) = refl

infixr 1 _⊎_

⊎-count : Bool ⊎ Tri → ℕ
⊎-count (inj₁ true)   =  1
⊎-count (inj₁ false)  =  2
⊎-count (inj₂ aa)     =  3
⊎-count (inj₂ bb)     =  4
⊎-count (inj₂ cc)     =  5

{-
Exercise ⊎-comm (recommended)
Show sum is commutative up to isomorphism.
-}
⊎-comm : {A B : Set} → A ⊎ B ≃ B ⊎ A
⊎-comm =
  record
    { to = λ { (inj₁ a) → inj₂ a; (inj₂ b) → inj₁ b }
    ; from = λ { (inj₁ b) → inj₂ b; (inj₂ a) → inj₁ a }
    ; from∘to = λ { (inj₁ a) → refl; (inj₂ b) → refl }
    ; to∘from = λ { (inj₁ b) → refl; (inj₂ a) → refl }
    }

{-
Exercise ⊎-assoc (practice)
Show sum is associative up to isomorphism.
-}
⊎-assoc : {A B C : Set} → (A ⊎ B) ⊎ C ≃ A ⊎ (B ⊎ C)
⊎-assoc =
  record
    { to = λ { (inj₁ (inj₁ a)) → inj₁ a
             ; (inj₁ (inj₂ b)) → inj₂ (inj₁ b)
             ; (inj₂ c) → inj₂ (inj₂ c)
             }
    ; from = λ { (inj₂ (inj₁ b)) → inj₁ (inj₂ b)
             ; (inj₂ (inj₂ c)) → inj₂ c
             ; (inj₁ a) → inj₁ (inj₁ a)
             }
    ; from∘to = λ { (inj₁ (inj₁ a)) → refl
                  ; (inj₁ (inj₂ b)) → refl
                  ; (inj₂ c) → refl
                  }
    ; to∘from = λ { (inj₂ (inj₁ b)) → refl
                  ; (inj₂ (inj₂ c)) → refl
                  ; (inj₁ a) → refl
                  }
    }

data ⊥ : Set where
  -- no clauses!

⊥-elim : {A : Set}
  → ⊥
    --
  → A
⊥-elim ()

uniq-⊥ : {C : Set} (h : ⊥ → C) (w : ⊥) → ⊥-elim w ≡ h w
uniq-⊥ h ()

⊥-count : ⊥ → ℕ
⊥-count ()

{-
Exercise ⊥-identityˡ (recommended)
Show empty is the left identity of sums up to isomorphism.
-}
⊥-identityˡ : {A : Set} → (⊥ ⊎ A) ≃ A
⊥-identityˡ =
  record
    { to = λ { (inj₁ x) → ⊥-elim x; (inj₂ a) → a }
    ; from = λ a → inj₂ a
    ; from∘to = λ { (inj₁ x) → ⊥-elim x ; (inj₂ a) → refl }
    ; to∘from = λ _ → refl }

{-
Exercise ⊥-identityʳ (practice)
Show empty is the right identity of sums up to isomorphism.
-}
⊥-identityʳ : {A : Set} → (A ⊎ ⊥) ≃ A
⊥-identityʳ =
  record
    { to = λ { (inj₂ x) → ⊥-elim x; (inj₁ a) → a }
    ; from = λ a → inj₁ a
    ; from∘to = λ { (inj₂ x) → ⊥-elim x ; (inj₁ a) → refl }
    ; to∘from = λ _ → refl }

→-elim : {A B : Set}
  → (A → B)
  → A
    -------
  → B
→-elim L M = L M

η-→ : {A B : Set} (f : A → B) → (λ (x : A) → f x) ≡ f
η-→ f = refl

→-count : (Bool → Tri) → ℕ
→-count f with f true | f false
...          | aa     | aa      =   1
...          | aa     | bb      =   2
...          | aa     | cc      =   3
...          | bb     | aa      =   4
...          | bb     | bb      =   5
...          | bb     | cc      =   6
...          | cc     | aa      =   7
...          | cc     | bb      =   8
...          | cc     | cc      =   9

currying : {A B C : Set} → (A → B → C) ≃ (A × B → C)
currying =
  record
    { to      =  λ{ f → λ{ ⟨ x , y ⟩ → f x y }}
    ; from    =  λ{ g → λ{ x → λ{ y → g ⟨ x , y ⟩ }}}
    ; from∘to =  λ{ f → refl }
    ; to∘from =  λ{ g → refl }
    }

→-distrib-⊎ : {A B C : Set} → (A ⊎ B → C) ≃ ((A → C) × (B → C))
→-distrib-⊎ =
  record
    { to      = λ{ f → ⟨ f ∘ inj₁ , f ∘ inj₂ ⟩ }
    ; from    = λ{ ⟨ g , h ⟩ → λ{ (inj₁ x) → g x ; (inj₂ y) → h y } }
    ; from∘to = λ{ f → extensionality λ{ (inj₁ x) → refl ; (inj₂ y) → refl } }
    ; to∘from = λ{ _ → refl }
    }

→-distrib-× : {A B C : Set} → (A → B × C) ≃ (A → B) × (A → C)
→-distrib-× =
  record
    { to      = λ{ f → ⟨ proj₁ ∘ f , proj₂ ∘ f ⟩ }
    ; from    = λ{ ⟨ g , h ⟩ → λ x → ⟨ g x , h x ⟩ }
    ; from∘to = λ{ f → refl }
    ; to∘from = λ{ ⟨ g , h ⟩ → refl }
    }

×-distrib-⊎ : {A B C : Set} → (A ⊎ B) × C ≃ (A × C) ⊎ (B × C)
×-distrib-⊎ =
  record
    { to      = λ{ ⟨ inj₁ x , z ⟩ → (inj₁ ⟨ x , z ⟩)
                 ; ⟨ inj₂ y , z ⟩ → (inj₂ ⟨ y , z ⟩)
                 }
    ; from    = λ{ (inj₁ ⟨ x , z ⟩) → ⟨ inj₁ x , z ⟩
                 ; (inj₂ ⟨ y , z ⟩) → ⟨ inj₂ y , z ⟩
                 }
    ; from∘to = λ{ ⟨ inj₁ x , z ⟩ → refl
                 ; ⟨ inj₂ y , z ⟩ → refl
                 }
    ; to∘from = λ{ (inj₁ ⟨ x , z ⟩) → refl
                 ; (inj₂ ⟨ y , z ⟩) → refl
                 }
    }

⊎-distrib-× : {A B C : Set} → (A × B) ⊎ C ≲ (A ⊎ C) × (B ⊎ C)
⊎-distrib-× =
  record
    { to      = λ{ (inj₁ ⟨ x , y ⟩) → ⟨ inj₁ x , inj₁ y ⟩
                 ; (inj₂ z)         → ⟨ inj₂ z , inj₂ z ⟩
                 }
    ; from    = λ{ ⟨ inj₁ x , inj₁ y ⟩ → (inj₁ ⟨ x , y ⟩)
                 ; ⟨ inj₁ x , inj₂ z ⟩ → (inj₂ z)
                 ; ⟨ inj₂ z , _      ⟩ → (inj₂ z)
                 }
    ; from∘to = λ{ (inj₁ ⟨ x , y ⟩) → refl
                 ; (inj₂ z)         → refl
                 }
    }

{-
Exercise ⊎-weak-× (recommended)
Show that the following property holds:

postulate
  ⊎-weak-× : ∀ {A B C : Set} → (A ⊎ B) × C → A ⊎ (B × C)

This is called a weak distributive law. Give the corresponding distributive law, and explain how it relates to the weak version.
-}
⊎-weak-× : {A B C : Set} → (A ⊎ B) × C → A ⊎ (B × C)
⊎-weak-× ⟨ inj₁ a , _ ⟩ = inj₁ a
⊎-weak-× ⟨ inj₂ b , c ⟩ = inj₂ ⟨ b , c ⟩

{-
×-distrib-⊎ : {A B C : Set} → (A ⊎ B) × C ≃ (A × C) ⊎ (B × C)

×-distrib-⊎ holds if both A and C hold, while ⊎-weak-× holds if A hold
-}

{-
Exercise ⊎×-implies-×⊎ (practice)
Show that a disjunct of conjuncts implies a conjunct of disjuncts:

postulate
  ⊎×-implies-×⊎ : ∀ {A B C D : Set} → (A × B) ⊎ (C × D) → (A ⊎ C) × (B ⊎ D)

Does the converse hold? If so, prove; if not, give a counterexample.
-}
⊎×-implies-×⊎ : {A B C D : Set} → (A × B) ⊎ (C × D) → (A ⊎ C) × (B ⊎ D)
⊎×-implies-×⊎ = λ
  { (inj₁ ⟨ a , b ⟩) → ⟨ inj₁ a , inj₁ b ⟩
  ; (inj₂ ⟨ c , d ⟩) → ⟨ inj₂ c , inj₂ d ⟩
  }

{-
The converse does not.

E.g. ⟨ inj₁ a , inj₂ d ⟩ does imply terms of type (A × B) ⊎ (C × D)
-}
