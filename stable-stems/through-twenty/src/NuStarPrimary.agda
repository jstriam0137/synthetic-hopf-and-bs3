{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarPrimary where

-- A class of order at least eight in the binary summand of stem 18.
-- The primary projection, rather than a choice of a full cyclic chart,
-- defines the marked class for any given bracket representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open import SpectrumPairings using (read)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (Divides; module Split)
open import HigherBinary using (module Stem18)
open import HigherSections using (module Section18)
open import DyadicPowers using (dyadic; natural)
open import NuStarStable using (G₁₈; InBracket; module ReadIn)

module P = Stem18.Sphere 26
module Q = Section18 0
A = Stem18.K
X = G 18 0
up = read 18 0 26
Member : fst X → Type
Member x = InBracket (fst (fst up) x)

private
  module D = Split A Stem18.L G₁₈ P.chart using (divides)
  abstract
    divides : Divides P.binary
    divides = D.divides λ x → T.∣ invEq (fst Stem18.twice) x ,
      Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst Stem18.twice) x)) ∣₁

  module B = ReadIn P.binary divides using (survives)

abstract
  four : T.∥ Σ[ x ∈ fst G₁₈ ] InBracket x × (¬ (dyadic A 2 (fst P.binary x) ≡ Op.1g A)) ∥₁
  four = B.survives

  integral : T.∥ Σ[ x ∈ fst G₁₈ ] InBracket x × (¬ (dyadic G₁₈ 2 x ≡ Op.1g G₁₈)) ∥₁
  integral = T.map (λ { (x , m , nz) → x , m , λ h →
    nz (sym (natural P.binary 2 x) ∙ cong (fst P.binary) h ∙ IsGroupHom.pres1 (snd P.binary)) }) four

  compatible : (x : fst X) → fst P.binary (fst (fst up) x) ≡ fst Q.binary x
  compatible x = cong (λ z → fst (invEq (fst Stem18.splitting) z))
    (retEq (fst (Stem.stabilize 18 26)) (invEq (fst (from-base 18 0)) x))

  section : T.∥ Σ[ x ∈ fst X ] Member x × (¬ (dyadic A 2 (fst Q.binary x) ≡ Op.1g A)) ∥₁
  section = T.map (λ { (v , m , nz) → invEq (fst up) v ,
    subst InBracket (sym (secEq (fst up) v)) m ,
    λ h → nz (cong (dyadic A 2) (cong (fst P.binary) (sym (secEq (fst up) v))
      ∙ compatible (invEq (fst up) v)) ∙ h) }) four
