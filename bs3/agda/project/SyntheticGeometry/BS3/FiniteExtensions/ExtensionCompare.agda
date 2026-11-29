{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.ExtensionCompare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C

module Compare {ℓB ℓE ℓA : Level} {B : Group ℓB} (e : ExtensionData B ℓE ℓA) where
  private
    module B = C.Operations B
    module E = C.Operations (total e)
    q = proj e
    k = vert e
  shift-projects : (v : coeff e .fst) (x : total e .fst)
    → q .fst (E._·_ (k .fst v) x) ≡ q .fst x
  shift-projects v x = IsGroupHom.pres· (q .snd) (k .fst v) x
    ∙ cong (λ a → B._·_ a (q .fst x)) (over-unit e v) ∙ B.·IdL (q .fst x)

  compare : (x y : total e .fst) → q .fst x ≡ q .fst y
    → Σ[ v ∈ coeff e .fst ] x ≡ E._·_ (k .fst v) y
  compare x y same = difference .fst , E.recover-right x y (k .fst (difference .fst)) (sym (difference .snd))
    where
    zero : q .fst (E._·_ x (E.inv y)) ≡ B.1g
    zero = IsGroupHom.pres· (q .snd) x (E.inv y)
      ∙ cong₂ B._·_ same (IsGroupHom.presinv (q .snd) y) ∙ B.·InvR (q .fst y)
    difference = fiber-at-unit e (E._·_ x (E.inv y)) zero
