{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenIntegral where

-- The two axes on the binary summand now give integral charts,
-- with the same choices of representatives, on both spheres
-- and truncations of the sphere spectrum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G)
open import HigherBinary using (module Stem18)
open import NuStarPrimary using (Member; module Q)
open import EighteenBinary using (e; h)
open import ChosenCharts using (C; _⊕_)
open import EighteenOdd using (trivial)
import EighteenBinarySection as S
import EighteenMarked as M

Model = C 8 ⊕ C 2
private module L = GroupStr (snd Stem18.L)

erase : {X : Group₀} → GroupEquiv X (X ⊕ Stem18.L)
erase {X} = isoToEquiv (iso (λ x → x , L.1g) fst (λ _ → ≡-× refl (trivial _ _))
  (λ _ → refl)) , makeIsGroupHom (λ _ _ → ≡-× refl (trivial _ _))

eighteenth-stem : (k : ℕ) → GroupEquiv Model (Stem.G 18 k)
eighteenth-stem k = compGroupEquiv erase (S.sphere k)

section : (k : ℕ) → GroupEquiv Model (G 18 k)
section k = compGroupEquiv erase (S.section k)

ν* = fst (fst (section 0)) e

abstract
  bracket : Member ν*
  bracket = T.rec T.squash₁ (λ { (v , m , t) → subst Member (sym (value v t)) m }) S.first-axis
    where
    value : (v : fst (G 18 0)) → fst (fst M.chart) e ≡ fst Q.binary v → ν* ≡ v
    value v t = cong (fst (fst Q.chart)) (≡-× t (trivial _ _)) ∙ secEq (fst Q.chart) v

  second : fst (fst (section 0)) h ≡ S.μη
  second = S.second-axis
