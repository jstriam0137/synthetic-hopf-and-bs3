{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TerminalReadout where

-- For a fixed left filling, the right variation factors through
-- a pairing between the 3-torsion of stem three and stem eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; GroupEquiv→GroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (module StableRight)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import ThreeByThree using (Period; send)
open import EighthClassification using (C₂; Klein; eighth-stem)
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as Variation
open ST using (∣_∣₂)

G = Stem.G 11 5

private
  module X = GroupStr (snd G)
  H = Stem.G 8 11
  e = eighth-stem 11
  module Bit = Chart 1 C₂ idGroupEquiv

  abstract
    plane : (v : fst Klein) → Period 2 Klein v
    plane (i , j) = ΣPathP (Bit.period i , Bit.period j)

    two : (x : fst H) → Period 2 H x
    two x = subst (Period 2 H) (secEq (fst e) x)
      (send {n = 2} (GroupEquiv→GroupHom e) _ (plane (invEq (fst e) x)))

module For (f : S₊∙ 21 →∙ S₊∙ 18) (g : S₊∙ 28 →∙ S₊∙ 21)
    (a : Period 3 (Stem.G 3 13) ∣ f ∣₂) (b : Period 3 (Stem.G 7 12) ∣ g ∣₂) where
  module V = Toda.Bracket f g (degree 27 3)
  private module Δ = Variation.For f g (degree 27 3)

  abstract
    annihilate : (v : S₊∙ 29 →∙ S₊∙ 21) → ∣ f ∘∙ v ∣₂ ≡ 1π' 29
    annihilate v = sym (X.·IdR ∣ f ∘∙ v ∣₂)
      ∙ cong (∣ f ∘∙ v ∣₂ X.·_) (sym (send {n = 2} (π'∘∙Hom 28 f) ∣ v ∣₂ (two ∣ v ∣₂)))
      ∙ send {n = 3} (StableRight.precompose 8 11 v (S₊∙ 18)) ∣ f ∣₂ a

    right : T.∥ V.RightNull ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (source-degree 27 3 g ∙ b)

    independent : (p : V.LeftNull) (q r : V.RightNull) → V.value (p , q) ≡ V.value (p , r)
    independent p q r = Δ.right-variation p q r (annihilate (Δ.right-difference q r))

  read : V.LeftNull → fst G
  read p = T.rec→Set ST.squash₂ (λ q → V.value (p , q)) (independent p) right

  abstract
    computes : (p : V.LeftNull) (q : V.RightNull) → read p ≡ V.value (p , q)
    computes p q = cong (T.rec→Set ST.squash₂ (λ r → V.value (p , r)) (independent p))
      (T.squash₁ right T.∣ q ∣₁)

    member : (p : V.LeftNull) → V.Member (read p)
    member p = T.map (λ q → (p , q) , sym (computes p q)) right
