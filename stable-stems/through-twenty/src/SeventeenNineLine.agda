{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNineLine where

-- The two product axes vanish, so the attaching map is constant on
-- the entire μ bracket. Its value is defined without choosing μ₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import MuClassification using (Candidate; exists)
open import MuProduct using (Nine; right; ν³; σ·η²; cube-zero; sigma-cube; cube-axis; sigma-axis; module BracketImage)
open import MarkedNullHopf using (twelve)
open import NineClassification using (first; second; μ; ninth-stem)
open import SeventeenNineKernel using (X; E₉; kernel; P)
open import SeventeenNineSigma using (η₉σ₁₀; up)
open import SeventeenNineAction
import SeventeenNineSigma as S
import SeventeenNinePeriod as D
import EighthClassification as Eight
import NineProducts
open IsGroupHom

private
  abstract
    vanish : (x : fst Nine) (u : fst (Stem.G 8 0)) → x ≡ fst NineProducts.by-η u →
      isInKer right x → isInKer action x
    vanish x u p q = formula x
      ∙ cong₂ A._·_ (cong (fst σ₉) (cong (fst (iterate 21 11 4)) q
          ∙ pres1 (snd (iterate 21 11 4))) ∙ pres1 (snd σ₉))
        (cong A.inv (cong (λ y → fst η₉σ₁₀ (fst up y)) p ∙ S.killed u) ∙ GroupTheory.inv1g X)
      ∙ A.·IdL _

abstract
  cube : isInKer action ν³
  cube = T.rec (A.is-set _ _) (λ c → vanish ν³ Eight.ν̄ (sym (cube-axis c) ∙ first c) cube-zero) exists

  composite : isInKer action σ·η²
  composite = T.rec (A.is-set _ _) (λ c →
    vanish σ·η² Eight.ση (sym (sigma-axis c) ∙ second c) (sigma-cube ∙ twelve)) exists

module Line = BracketImage.Constant action cube composite
z = Line.value

abstract
  marked : (c : Candidate) → z ≡ fst action (μ c)
  marked = Line.computes

  order : Period 2 X z
  order = T.rec (A.is-set _ _) (λ c → subst (Period 2 X) (sym (marked c))
    (send {n = 2} P _ (D.two (fst up (μ c))))) exists

  killed : isInKer E₉ z
  killed = T.rec (ST.squash₂ _ _) (λ c → cong (fst E₉) (marked c) ∙ dies (μ c)) exists

  cases : (x : fst X) → isInKer E₉ x → T.∥ (x ≡ A.1g) ⊎ (x ≡ z) ∥₁
  cases x q = T.map2 (λ { c (v , t) →
    let e = fst (ninth-stem c 6)
        b = invEq e v
        path = sym t ∙ cong (fst P) (sym (secEq e v)) ∙ Line.Plane.action c b
    in ℤ/2-elim {A = λ k → x ≡ Line.Plane.read c k → (x ≡ A.1g) ⊎ (x ≡ z)}
      inl inr (snd (snd b)) path }) exists (kernel x q)
