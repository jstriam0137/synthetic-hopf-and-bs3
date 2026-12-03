{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.ConnectedLiftCoherence where

-- Connected lifting with its specified base map retained judgmentally.
-- Contractibility of the actual lift-data type supplies coherent paths
-- and squares of lifts over prescribed paths and squares of base maps.
-- These are full pointed maps, including all basepoint coherence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Serre.WhiteheadFunctor as Functor

module Construction {ℓX ℓA : Level} (X : Pointed ℓX) (A : Pointed ℓA) (q : ℕ)
  (connected : isConnected (suc q) (typ X)) where
  module U = Functor.Universal X A q connected
  module L = U.L
  module W = U.W

  map-from : (f : X →∙ A) → L.LiftData f → X →∙ W.Cover q
  map-from f a = Iso.inv L.maps-total-iso (f , a)

  chosen-data : (f : X →∙ A) → L.LiftData f
  chosen-data f = L.lifts-contractible f .fst

  map : (X →∙ A) → X →∙ W.Cover q
  map f = map-from f (chosen-data f)

  normalized-projection : (f : X →∙ A) (a : L.LiftData f)
    → L.normalized-equivalence .fst (map-from f a) ≡ f
  normalized-projection f a = refl

  projection-square : (f : X →∙ A)
    → W.projection q ∘∙ map f ≡ f
  projection-square f = L.projection-normalization (map f)

  path-over : {f g : X →∙ A} (p : f ≡ g) (a : L.LiftData f) (b : L.LiftData g)
    → PathP (λ i → L.LiftData (p i)) a b
  path-over p a b = isProp→PathP (λ i → isContr→isProp (L.lifts-contractible (p i))) a b

  map-path : {f g : X →∙ A} (p : f ≡ g) (a : L.LiftData f) (b : L.LiftData g)
    → map-from f a ≡ map-from g b
  map-path p a b i = map-from (p i) (path-over p a b i)

  map-path-projection : {f g : X →∙ A} (p : f ≡ g) (a : L.LiftData f) (b : L.LiftData g)
    → cong (L.normalized-equivalence .fst) (map-path p a b) ≡ p
  map-path-projection p a b = refl

  square-over : (f : I → I → (X →∙ A))
    {a₀₀ : L.LiftData (f i0 i0)} {a₀₁ : L.LiftData (f i0 i1)}
    {a₁₀ : L.LiftData (f i1 i0)} {a₁₁ : L.LiftData (f i1 i1)}
    (left : PathP (λ j → L.LiftData (f i0 j)) a₀₀ a₀₁)
    (right : PathP (λ j → L.LiftData (f i1 j)) a₁₀ a₁₁)
    (bottom : PathP (λ i → L.LiftData (f i i0)) a₀₀ a₁₀)
    (top : PathP (λ i → L.LiftData (f i i1)) a₀₁ a₁₁)
    → SquareP (λ i j → L.LiftData (f i j)) left right bottom top
  square-over f left right bottom top = isProp→SquareP
    (λ i j → isContr→isProp (L.lifts-contractible (f i j))) bottom top left right

  map-square : (f : I → I → (X →∙ A))
    (a₀₀ : L.LiftData (f i0 i0)) (a₀₁ : L.LiftData (f i0 i1))
    (a₁₀ : L.LiftData (f i1 i0)) (a₁₁ : L.LiftData (f i1 i1))
    → Square (map-path (λ j → f i0 j) a₀₀ a₀₁) (map-path (λ j → f i1 j) a₁₀ a₁₁)
      (map-path (λ i → f i i0) a₀₀ a₁₀) (map-path (λ i → f i i1) a₀₁ a₁₁)
  map-square f a₀₀ a₀₁ a₁₀ a₁₁ i j = map-from (f i j)
    (square-over f (path-over (λ j → f i0 j) a₀₀ a₀₁) (path-over (λ j → f i1 j) a₁₀ a₁₁)
      (path-over (λ i → f i i0) a₀₀ a₁₀) (path-over (λ i → f i i1) a₀₁ a₁₁) i j)

  data-of : (h : X →∙ W.Cover q) → L.LiftData (L.normalized-equivalence .fst h)
  data-of h = Iso.fun L.maps-total-iso h .snd

  path : (h k : X →∙ W.Cover q)
    → L.normalized-equivalence .fst h ≡ L.normalized-equivalence .fst k → h ≡ k
  path h k p = map-path p (data-of h) (data-of k)

  path-projection : (h k : X →∙ W.Cover q)
    (p : L.normalized-equivalence .fst h ≡ L.normalized-equivalence .fst k)
    → cong (L.normalized-equivalence .fst) (path h k p) ≡ p
  path-projection h k p = refl

  reflect-square : {h₀₀ h₀₁ h₁₀ h₁₁ : X →∙ W.Cover q}
    (left : h₀₀ ≡ h₀₁) (right : h₁₀ ≡ h₁₁)
    (bottom : h₀₀ ≡ h₁₀) (top : h₀₁ ≡ h₁₁)
    → Square (cong (L.normalized-equivalence .fst) left)
      (cong (L.normalized-equivalence .fst) right)
      (cong (L.normalized-equivalence .fst) bottom)
      (cong (L.normalized-equivalence .fst) top)
    → Square left right bottom top
  reflect-square left right bottom top base i j = map-from (base i j)
    (square-over (λ i j → base i j)
      (λ j → data-of (left j)) (λ j → data-of (right j))
      (λ i → data-of (bottom i)) (λ i → data-of (top i)) i j)
