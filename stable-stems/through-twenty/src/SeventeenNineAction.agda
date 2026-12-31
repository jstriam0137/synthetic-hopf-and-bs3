{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNineAction where

-- Precomposing the formula W₉ = σ₉η₁₆ − η₉σ₁₀ by a ninth-stem
-- class is additive. In the first term η may be moved to the right.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HigherStems.HopfPrimary using (σ)
open import LowProducts using (η; module StableRight)
open import SuspensionComposition using (iterate; module Post)
open import MuProduct using (Nine; right)
open import SeventeenNineKernel using (X; Y; P; E₉)
open import SeventeenNineSigma using (η₉σ₁₀; up)
import EtaShift
import NineKernel
import NineWhitehead as Whitehead
open IsGroupHom

module A = GroupStr (snd X)
σ₉ = π'∘∙Hom 25 (σ 0)
η₁₆ = π'∘∙Hom 25 (η 13)
action = compGroupHom up P
by-η = compGroupHom right (iterate 21 11 4)
private
  module B = GroupStr (snd Whitehead.W.G)

  abstract
    difference : (x : fst Y) → fst P x ≡
      fst σ₉ (fst η₁₆ x) A.· A.inv (fst η₉σ₁₀ x)
    difference = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let f = StableRight.precompose 9 6 g (S₊∙ 9)
      in cong (fst f) (sym Whitehead.square)
       ∙ pres· (snd f) Whitehead.L.ση (B.inv Whitehead.ησ)
       ∙ cong₂ A._·_ (cong ST.∣_∣₂ (∘∙-assoc (σ 0) (η 13) g))
           (presinv (snd f) Whitehead.ησ ∙ cong A.inv (cong ST.∣_∣₂ (∘∙-assoc (η 6) (σ 1) g)))

    move : (x : fst Nine) → fst η₁₆ (fst up x) ≡ fst by-η x
    move x = sym (Post.natural 21 12 11 (η 9) 4 (fst (iterate 19 10 2) x))
      ∙ cong (fst (iterate 21 11 4)) (EtaShift.commutes x)

abstract
  formula : (x : fst Nine) → fst action x ≡
    fst σ₉ (fst by-η x) A.· A.inv (fst η₉σ₁₀ (fst up x))
  formula x = difference (fst up x) ∙ cong (A._· A.inv (fst η₉σ₁₀ (fst up x)))
    (cong (fst σ₉) (move x))

  dies : (x : fst Nine) → isInKer E₉ (fst action x)
  dies x = NineKernel.James.Degree.killed 7 24 (fst up x)
