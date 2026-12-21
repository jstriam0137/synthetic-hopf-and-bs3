{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthSearch where

-- The two complements of the marked class in π₁₂(S³) form an unordered
-- pair. Either a numbering that hits one of the two, or a numerical
-- invariant that tells them apart, selects an actual complement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; discreteFin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; Discrete; EquivPresDiscrete; Dec; yes; no)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (GroupStr)
open import NineGeometric using (A; target; nonzero)
open import NineGeometricKernel using (b)
open import NineDetector using (Choice; two)
open import MuClassification using (K; twelve-three)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import NinthSelector using (Outside; outside-prop)
open import LowClassification using (eleven-two)
import NineGeometric as Geo
import NineGeometricKernel as Kernel
import JamesTest
import FiniteSelector as F

private
  module X = GroupStr (snd A)
  temporary : GroupEquiv K A → Discrete (fst A)
  temporary e = EquivPresDiscrete (compEquiv
    (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2}))) (fst e)) (discreteFin {4})

abstract
  discrete : Discrete (fst A)
  discrete = T.rec isPropDiscrete temporary twelve-three

private
  neither : {P Q : Type₀} → Dec P → Dec Q → Dec ((¬ P) × (¬ Q))
  neither (yes p) _ = no λ q → fst q p
  neither (no _) (yes p) = no λ q → snd q p
  neither (no p) (no q) = yes (p , q)

test : (x : fst A) → Dec (Outside x)
test x = neither (discrete x X.1g) (discrete x b)

module Numbered (s : ℕ → fst A) where
  module Search = F.Scan s Outside outside-prop test

  pick : T.∥ Search.Hit ∥₁ → Choice
  pick a = let n , p = Search.first a in s n , p

  private
    at : ((x : fst A) → T.∥ Σ[ n ∈ ℕ ] s n ≡ x ∥₁)
        → Choice → T.∥ Search.Hit ∥₁
    at cover (x , p) = T.map (λ { (n , q) → n , subst Outside (sym q) p }) (cover x)

  from-cover : ((x : fst A) → T.∥ Σ[ n ∈ ℕ ] s n ≡ x ∥₁) → Choice
  from-cover cover = pick (T.rec T.squash₁ (λ e → at cover (fst e fzero)) two)

  -- The James comparison, the witness index and even the particular
  -- model of the James map may all remain propositionally truncated.
  JamesHit = Σ[ h ∈ JamesTest.James ] Σ[ p ∈ JamesTest.Agreement h ]
    Σ[ n ∈ ℕ ] fst (Geo.On.H h p) (s n) ≡ target

  private
    compare : JamesHit → Search.Hit
    compare (h , p , n , q) = n , Geo.On.detects h p (s n) q , λ r → nonzero
      (sym q ∙ cong (fst (Geo.On.H h p)) r ∙ Kernel.On.killed h p (fst (fst eleven-two) (1 , tt)))

  from-James : T.∥ JamesHit ∥₁ → Choice
  from-James hit = pick (T.map compare hit)

module Representatives (s : ℕ → S₊∙ 12 →∙ S₊∙ 3) where
  open Numbered (λ n → S.∣ s n ∣₂) public
