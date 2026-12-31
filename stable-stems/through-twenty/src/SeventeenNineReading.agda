{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNineReading where

-- The parity of the octonionic coordinate of a desuspension
-- is independent of that desuspension. On W₉μ it reads μη.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import BS3OctonionicProjection using (projection)
open import LowProducts using (η)
open import MuProduct using (Nine; right)
open import SuspensionComposition using (iterate; module Post)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send)
open import PeriodCharts using (period)
open import CyclicParityFactor using (C₂; module Even)
open import SeventeenEighthPassage using (A₈; E₇; E₈)
open import SeventeenEightKernel using (U; H₈; off; even; e)
open import SeventeenEightOnto using (onto)
open import SeventeenNineKernel using (X)
open import SeventeenNineAction using (action; formula; σ₉; by-η)
open import SeventeenNineSigma using (up; η₉σ₁₀)
open import SeventeenNineLine using (z; marked)
open import NineClassification using (μ)
open import MuClassification using (exists)
import MarkedNullHopf as Null
import TenthComplete as Ten
import OctonionicSplitting as Oct
import JamesDifferential
open IsGroupHom

residue = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Ten.stable 3))) (Even.parity C₂ 2)
parity = compGroupHom H₈ residue

private
  module B = GroupStr (snd C₂)
  module C = GroupStr (snd A₈)
  abstract
    ignored : (x : fst A₈) → isInKer E₈ x → isInKer parity x
    ignored x p = sym (snd (inverse 2 3 1 1 refl) C₂ (fst parity x) (period 1 1 _))
      ∙ B.·IdR _ ∙ send {n = 3} residue (fst H₈ x) (even x p)

module Read = JamesDifferential.Along.Onto E₈ parity ignored onto
bit : GroupHom X C₂
bit = Read.hom

private
  put = π'∘∙Hom 24 projection
  shift = iterate 21 11 3
  low = iterate 19 10 4
  bottom = compGroupHom (π'∘∙Hom 23 projection) (π'∘∙Hom 23 (η 4))
  abstract
    head : (x : fst U) → fst H₈ (fst put x) ≡ x
    head x = cong (fst H₈) (sym (Oct.formula 23 x (1π' 24)
      ∙ cong (fst put x C.·_) (pres1 (snd E₇)) ∙ C.·IdR _))
      ∙ cong fst (retEq (fst e) (x , 1π' 24))

    first : (x : fst Nine) →
      fst bit (fst σ₉ (fst by-η x)) ≡ fst residue (fst shift (fst right x))
    first x = let y = fst shift (fst right x)
      in cong (fst bit) (sym (Post.natural 24 14 7 projection 1 y))
       ∙ Read.triangle (fst put y) ∙ cong (fst residue) (head y)

    second : (x : fst Nine) → isInKer bit (fst η₉σ₁₀ (fst up x))
    second x = let y = fst low x
                   v = fst bottom y
      in cong (fst bit) (sym (Post.natural 23 7 6 (η 4) 2 (fst (π'∘∙Hom 23 projection) y)
           ∙ cong (fst (π'∘∙Hom 25 (η 6))) (Post.natural 23 14 7 projection 2 y)))
       ∙ Read.triangle (fst E₇ v) ∙ cong (fst residue) (off v) ∙ pres1 (snd residue)

    unit : fst residue (fst shift Ten.μη) ≡ fone
    unit = cong (fst (Even.parity C₂ 2))
      (cong (fst (fst (invGroupEquiv (Ten.stable 3)))) (sym (Ten.Stable.residue-three 3))
       ∙ retEq (fst (Ten.stable 3)) (3 , _))

abstract
  reads : (x : fst Nine) → fst bit (fst action x) ≡ fst residue (fst shift (fst right x))
  reads x = cong (fst bit) (formula x) ∙ pres· (snd bit) _ _
    ∙ cong₂ B._·_ (first x) (presinv (snd bit) _ ∙ cong B.inv (second x) ∙ GroupTheory.inv1g C₂)
    ∙ B.·IdR _

  detects : fst bit z ≡ fone
  detects = T.rec (B.is-set _ _) (λ c → cong (fst bit) (marked c) ∙ reads (μ c)
    ∙ cong (λ x → fst residue (fst shift x)) (sym (Null.Eta.computes c)) ∙ unit) exists
