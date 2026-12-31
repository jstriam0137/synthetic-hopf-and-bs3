{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteUnstableGeneration where

-- Finite charts on the positive diagonals below r on one fixed
-- sphere suffice to obtain finite generation in diagonal r.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import FiniteApproximations using (product; FiniteType)
open import FiniteTowerSpaces using (module For; sphere)
open import GeneratedFrames using (Generated)
open import FinitePostnikov using (Small; Below; through)
open import FiniteStableGroups using (along; diagonal)

infixr 6 _⊗_
_⊗_ : {A B : Type} → FiniteType A → FiniteType B → FiniteType (A × B)
(f ⊗ g) n = product (f n) (g n)

mere : {A B : Type} → T.∥ A ≃ B ∥₁ → FiniteType A → FiniteType B
mere e f n = T.rec T.squash₁ (λ u → along u f n) e

module Sphere (n : ℕ) where
  S = S₊∙ (2 + n)
  G : ℕ → AbGroup ℓ-zero
  G j = Group→AbGroup (π'Gr (suc (j + n)) S) (π'-comm (j + n) {A = S})

  Inputs : ℕ → Type₁
  Inputs r = (s : ℕ) → suc s < r → FiniteType (fst (G (suc s)))

  private
    e : (j : ℕ) → G j ≡ πAb (j + n) S
    e j = fst (AbGroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc (j + n)) S))

    earlier : (r : ℕ) → Inputs r → Below n r S
    earlier r f zero _ = diagonal n
    earlier r f (suc s) h = subst Small (e (suc s)) (For.em (G (suc s)) (f s h) 1)

  abstract
    generated : (r : ℕ) → Inputs r → Generated (G r)
    generated r f = subst Generated (sym (e r))
      (through r n S (sphereConnected (2 + n)) (sphere (2 + n)) (earlier r f))
