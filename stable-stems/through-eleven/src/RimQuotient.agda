{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimQuotient where

-- For a cone C on f : X → Y, take K = fib(Y → C). The gap map
-- X → K has cofiber Q. A comparison of the two axes with the full
-- path fibration gives ΣQ ≃ Σ(X ∧ ΩC), with no range restriction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Transport using (substInPathsR)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; proj⋁ᵣ)
open import Cubical.HITs.SmashProduct using (_⋀_)
open import Cubical.HITs.Susp using (Susp)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout as P
import HopfInvariantOne.Geometry.CofiberPushoutMap as Square
open import StemSeven.JamesBottomCancel using (module Cancel)

private
  term : {A : Type₀} → A → Unit
  term _ = tt
  trivial : {A : Type₀} → isContr A → A ≃ Unit
  trivial p = isContr→Equiv p (tt , λ _ → refl)

  vertex : {A : Type₀} → P.cofib (idfun A) ≃ Unit
  vertex = invEquiv (P.pushoutIdfunEquiv term)

  module Collapse {D E F M : Type₀} (a : D → E) (l : E → F) (r : E → M)
    (blank : P.Pushout l r ≃ Unit) where
    module S = Square.Construction (l ∘ a) (r ∘ a) l r a (idfun F) (idfun M)
      (λ _ → refl) (λ _ → refl)

    abstract
      identify : Susp (P.Pushout (l ∘ a) (r ∘ a)) ≃ Susp (P.cofib a)
      identify = compEquiv (invEquiv P.PushoutSusp≃Susp) (compEquiv
        (invEquiv (P.pushoutEquiv term S.map term term (idEquiv _) (idEquiv _) blank refl refl))
        (compEquiv (isoToEquiv S.cofiberPushoutIso)
          (compEquiv (P.pushoutEquiv (fst S.left-cofiber-map) (fst S.right-cofiber-map)
            term term (idEquiv _) vertex vertex refl refl) P.PushoutSusp≃Susp)))

module For (X : Pointed₀) {Y : Type₀} (f : typ X → Y) where
  C = P.cofib∙ f
  W = Ω C
  K = fiber (P.inr {f = term} {g = f}) (pt C)
  gap : typ X → K
  gap x = f x , sym (P.push x)

  private
    D : typ C → Type₀
    D u = u ≡ pt C

    left : typ X × typ W → Unit × typ W
    left = P.PushoutΣL term f D
    right : typ X × typ W → K
    right = P.PushoutΣR term f D

    blank : P.Pushout left right ≃ Unit
    blank = compEquiv (invEquiv (P.ΣPushout≃PushoutΣ term f D))
      (trivial ((pt C , refl) , λ { (x , p) i → p (~ i) , λ j → p (~ i ∨ j) }))

    axes : X ⋁ W → typ X × typ W
    axes = ⋁↪ {A = X} {B = W}
    module A = Cancel X W (right ∘ axes)
    axis : (x : typ X) → right (x , refl) ≡ gap x
    axis x = cong (f x ,_) (substInPathsR (P.push x) refl ∙ sym (rUnit _))
    vert : (w : X ⋁ W) → left (axes w) ≡ (tt , proj⋁ᵣ {A = X} {B = W} w)
    vert (P.inl _) = refl
    vert (P.inr _) = refl
    vert (P.push tt i) = refl

    cancel : P.cofib gap ≃ P.Pushout (left ∘ axes) (right ∘ axes)
    cancel = compEquiv (P.pushoutEquiv term gap term (λ x → right (x , refl))
      (idEquiv _) (idEquiv _) (idEquiv _) refl (sym (funExt axis)))
      (compEquiv A.from-horizontal (P.pushoutEquiv _ _ (left ∘ axes) (right ∘ axes)
        (idEquiv _) (idEquiv _) (idEquiv _) (sym (funExt vert)) refl))

  abstract
    quotient : Susp (P.cofib gap) ≃ Susp (X ⋀ W)
    quotient = compEquiv (pathToEquiv (cong Susp (ua cancel))) (Collapse.identify axes left right blank)
