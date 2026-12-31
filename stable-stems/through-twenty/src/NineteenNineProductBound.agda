{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenNineProductBound where

-- E₈ is onto.  Its octonionic summand gives ν₆σ₉, and the rest
-- comes from S⁵.  Of those two generators, one factors through η₉
-- and the other is a right multiple of σ₁₈.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SuspensionComposition using (iterate; raise; module Post)
open import LowProducts using (ν)
open import EpsilonSigma using (next)

private module NineteenNineProductColumns where
  -- Two suspended columns from S³. The first factors through η₉,
  -- the second is a right multiple of σ₁₈.
  open import Cubical.Data.Sum.Base using (inl)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import StableStems.Vanishing using (fourth-stem)
  open import ThirteenLow using (module Hopf)
  open import KleinKernel using (Klein)
  open import NineteenNineProductAxis public using (B; axis; Either; action; closed; scale; product; two)
  import CyclicAxes
  open ST using (∣_∣₂)

  A₅ = π'Gr 20 (S₊∙ 5)
  E = iterate 17 1 1
  E² = iterate 18 2 2
  E⁴ = iterate 20 4 4
  f = compGroupHom E⁴ action

  private
    abstract
      vanishes : (y : π' 25 (S₊∙ 10)) → isInKer action (fst (π'∘∙Hom 24 (raise 2 1 7 HopfMap)) y)
      vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (sym (∘∙-assoc (ν 1) (raise 2 1 7 HopfMap) g))
          ∙ cong (ST.map (_∘∙ g)) (isContr→isProp (fourth-stem 0)
            ∣ ν 1 ∘∙ raise 2 1 7 HopfMap ∣₂ (1π' 10))
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

      zero : (a : π' 18 (S₊∙ 2)) → isInKer f (fst E² (fst E a))
      zero a =
        let w = invEq (fst (Hopf.chart 15)) a in
        cong (fst action) (cong (fst (iterate 17 1 7)) (sym (secEq (fst (Hopf.chart 15)) a))
          ∙ Post.natural 17 2 1 HopfMap 7 w)
          ∙ vanishes (fst (iterate 17 2 7) w)

  module By (e : GroupEquiv Klein A₅) (a : π' 18 (S₊∙ 2)) (m : π' 12 (S₊∙ 3))
      (p : fst (fst e) (fone , fzero) ≡ fst E² (fst E a))
      (q : fst (fst e) (fzero , fone) ≡ fst E² (fst next m)) where
    module X = CyclicAxes.With 0 0 e using (module Map; i; j; left; right)
    abstract
      first : isInKer f X.left
      first = cong (fst f) p ∙ zero a

      second : Either (fst f X.right)
      second = subst Either (sym (cong (fst f) q)) (product m)

      fifth : (x : fst A₅) → Either (fst f x)
      fifth x = subst Either (sym (X.Map.evaluate f x))
        (closed _ _ (scale (X.i x) (fst f X.left) (inl first))
          (scale (X.j x) (fst f X.right) second))

import Cubical.HITs.PropositionalTruncation as T
open import StableStems.SeventhRange using () renaming (projection to σ)
open import BS3OctonionicProjection using (projection)
open import JamesMuPoint using (m)
open import SixteenFourthSplitting using (E²)
open import SixteenJamesKernel using (a; u)
open import SixteenEighthPassage using (A₈; E₈; onto)
open import NineteenNineProductAxis public using (B; axis; Either; action; closed; scale; product; two)
private module Col = NineteenNineProductColumns using (module By)
import SixteenLowCharts as Low
import SixteenFromFive
import OctonionicSplitting as Oct
open ST using (∣_∣₂)
open IsGroupHom

private
  pre = π'∘∙Hom 24 (ν 1 ∘∙ σ 0)
  p₉ = π'∘∙Hom 24 (σ 0)
  p₈ = π'∘∙Hom 23 projection
  e = fst (Oct.splitting 22)
  abstract
    left : fst (fst Low.twenty-one-five) (fone , fzero) ≡ fst E² u
    left = sym (Low.suspends (fone , fzero)) ∙ cong (fst E²) Low.first

    right : fst (fst Low.twenty-one-five) (fzero , fone) ≡ fst E² (fst next m)
    right = sym (Low.suspends (fzero , fone)) ∙ cong (fst E²) Low.second

  module Columns = Col.By Low.twenty-one-five a m left right using (fifth)

  abstract
    seventh : (x : π' 23 (S₊∙ 7)) → T.∥ Either
      (fst action (fst (iterate 22 6 2) x)) ∥₁
    seventh x = T.map (λ { (v , t) → subst Either (cong (fst action) t) (Columns.fifth v) })
      (SixteenFromFive.image x)

    post : (x : π' 25 (S₊∙ 16)) → fst pre x ≡ fst action (fst p₉ x)
    post = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc (ν 1) (σ 0) g)

module Given (p : (x : π' 25 (S₊∙ 16)) → T.∥ Either (fst pre x) ∥₁) where
  private
    abstract
      head : (x : π' 24 (S₊∙ 15)) → T.∥ Either (fst action (fst E₈ (fst p₈ x))) ∥₁
      head x = T.map (subst Either (post (fst (iterate 23 14 1) x) ∙ cong (fst action) (sym (Post.natural 23 14 7 projection 1 x))))
        (p (fst (iterate 23 14 1) x))

      eighth : (x : fst A₈) → T.∥ Either (fst action (fst E₈ x)) ∥₁
      eighth x =
        let v , y = invEq e x
            h = compGroupHom E₈ action in
        T.map2 (λ a b → subst Either (sym (cong (fst h) (sym (secEq e x) ∙ Oct.formula 22 v y)
          ∙ pres· (snd h) (fst p₈ v) (fst (iterate 22 6 1) y))) (closed (fst h (fst p₈ v)) (fst h (fst (iterate 22 6 1) y)) a b)) (head v) (seventh y)

  abstract
    bound : (x : π' 25 (S₊∙ 9)) → T.∥ Either (fst action x) ∥₁
    bound x = T.rec T.squash₁ (λ { (v , t) →
      subst (λ u → T.∥ Either (fst action u) ∥₁) t (eighth v) }) (onto x)
