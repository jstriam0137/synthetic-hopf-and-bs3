{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelGrading where

-- Homogeneous spans of the actual tensor-word bases. Tensoring two
-- homogeneous elements adds their integer bidegrees; additive maps
-- are tested on the word basis and restricted on the entire span.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ; pos; _+_; -_; +Assoc; +Comm; pos0+)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Serre.BorelSpan as Span
import HopfInvariantOne.Serre.BorelTensorBasis as Basis
open import HopfInvariantOne.Comparison.SpectralSequence using (Bidegree)

infixl 6 _⊞_
_⊞_ : Bidegree → Bidegree → Bidegree
(p , b) ⊞ (q , c) = p + q , b + c
origin : Bidegree
origin = pos 0 , pos 0
opposite : Bidegree → Bidegree
opposite (p , b) = (- p) , (- b)
zero-left : ∀ a → origin ⊞ a ≡ a
zero-left (p , q) = ΣPathP (sym (pos0+ p) , sym (pos0+ q))
right-interchange : ∀ a b s → a ⊞ (b ⊞ s) ≡ (a ⊞ b) ⊞ s
right-interchange (a , a') (b , b') (s , s') = ΣPathP (+Assoc a b s , +Assoc a' b' s')
left-interchange : ∀ a b s → (a ⊞ s) ⊞ b ≡ (a ⊞ b) ⊞ s
left-interchange (a , a') (b , b') (s , s') =
  ΣPathP (sym (+Assoc a s b) ∙ cong (a +_) (+Comm s b) ∙ +Assoc a b s ,
          sym (+Assoc a' s' b') ∙ cong (a' +_) (+Comm s' b') ∙ +Assoc a' b' s')

record Grading (A : AbGroup ℓ-zero) : Type₁ where
  field
    based : Basis.Based A
    degree : Basis.Based.Ix based → Bidegree
  open Basis.Based based public using (Ix; elem; equiv; computes)
  module In (c : Bidegree) = Span.At A Ix elem (λ i → degree i ≡ c)

Tensor : ∀ {A B} → Grading A → Grading B → Grading (A ⨂ B)
Tensor L R .Grading.based = Basis.tensor-basis (Grading.based L) (Grading.based R)
Tensor L R .Grading.degree (i , j) = Grading.degree L i ⊞ Grading.degree R j

module Pure {A B : AbGroup ℓ-zero} (L : Grading A) (R : Grading B) (p q : Bidegree) where
  module X = Grading L
  module Y = Grading R
  module Z = Grading (Tensor L R)
  module I = X.In p
  module J = Y.In q
  module K = Z.In (p ⊞ q)
  private
    _⋈_ = _⊗_ {AGr = A} {BGr = B}
    on-right : ∀ i → X.degree i ≡ p → ∀ {y} → J.Generated y → K.Supports (X.elem i ⋈ y)
    on-right i pi J.zero-term = subst K.Supports (sym (⊗AnnihilR (X.elem i))) K.zero-term'
    on-right i pi (J.atom j pj) = K.one (i , j) (cong₂ _⊞_ pi pj)
    on-right i pi (J.add {y} {z} s t) = subst K.Supports (sym (⊗DistR+⊗ (X.elem i) y z))
      (K.join (on-right i pi s) (on-right i pi t))
    both : ∀ {x y} → I.Generated x → J.Generated y → K.Supports (x ⋈ y)
    both {y = y} I.zero-term _ = subst K.Supports (sym (⊗AnnihilL y)) K.zero-term'
    both (I.atom i pi) t = on-right i pi t
    both {y = y} (I.add {x} {z} s t) u = subst K.Supports (sym (⊗DistL+⊗ x z y))
      (K.join (both s u) (both t u))
  tensor : ∀ {x y} → I.Supports x → J.Supports y → K.Supports (x ⋈ y)
  tensor = PT.rec2 PT.squash₁ both

module Between {A B : AbGroup ℓ-zero} (L : Grading A) (R : Grading B)
  (f : AbGroupHom A B) (move : Bidegree → Bidegree) where
  module X = Grading L
  module Y = Grading R
  OnWords = ∀ i → Y.In.Supports (move (X.degree i)) (f .fst (X.elem i))
  Moves = ∀ c x → X.In.Supports c x → Y.In.Supports (move c) (f .fst x)
  extend-words : OnWords → Moves
  extend-words h c x = Span.Map.extend-span X.elem Y.elem (λ i → X.degree i ≡ c)
    (λ j → Y.degree j ≡ move c) f (λ i p → subst (λ k → Y.In.Supports (move k) (f .fst (X.elem i))) p (h i))

tensor-move : ∀ {A A' B B'} (L : Grading A) (L' : Grading A') (R : Grading B) (R' : Grading B')
  (f : AbGroupHom A A') (g : AbGroupHom B B') (α β γ : Bidegree → Bidegree)
  → (∀ p q → α p ⊞ β q ≡ γ (p ⊞ q))
  → Between.OnWords L L' f α → Between.OnWords R R' g β
  → Between.OnWords (Tensor L R) (Tensor L' R') (inducedHom⨂ f g) γ
tensor-move L L' R R' f g α β γ law fl gr (i , j) =
  subst (λ c → Grading.In.Supports (Tensor L' R') c ((f .fst (Grading.elem L i)) ⊗ (g .fst (Grading.elem R j))))
    (law (Grading.degree L i) (Grading.degree R j))
    (Pure.tensor L' R' (α (Grading.degree L i)) (β (Grading.degree R j)) (fl i) (gr j))
