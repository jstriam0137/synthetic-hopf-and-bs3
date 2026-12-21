{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangBottom where

-- Changes of the second column filling are harmless. Every map
-- S¹⁸ → Y factors through the bottom sphere, where ν²η vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Data.Sum.Base as Sum
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.SixthRange using (module At)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import LowProducts using (η; ν²·η)
open import MuProduct using (module Right)
open import MooreEtaCell using (Y; i; inc)
open import ChangPair using (module Upper; module Lower)
import ChangTop
open IsGroupHom

X = π'Gr 17 (S₊∙ 12)
A = π'Gr 17 Y
inner = π'∘∙Hom 17 i
outer = π'∘∙Hom 17 inc
bottom = compGroupHom inner outer
by-η = Right.by-η Y 15

private
  u = Right.by-η (S₊∙ 12) 15
  v = compGroupHom (π'∘∙Hom 18 i) (π'∘∙Hom 18 inc)

  abstract
    zero : (x : fst X) → isInKer u x
    zero x = T.rec (ST.squash₂ _ _) (Sum.rec
      (λ p → cong (fst u) p ∙ pres1 (snd u))
      (λ p → cong (fst u) p ∙ ν²·η 3)) (At.two-classes 4 x)

    natural : (x : fst X) → fst by-η (fst bottom x) ≡ fst v (fst u x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (∘∙-assoc inc (i ∘∙ g) (η 15)
        ∙ cong (inc ∘∙_) (∘∙-assoc i g (η 15)))

abstract
  onto : isSurjective bottom
  onto z = T.rec T.squash₁ (λ { (t , p) → T.map
      (λ { (x , q) → x , cong (fst outer) q ∙ p })
      (Lower.At.exact 17 (5 , refl) t (isContr→isProp (fifth-stem 6) _ _)) })
    (Upper.At.exact 17 (6 , refl) z (isContr→isProp (fourth-stem 8) _ _))

  killed : (z : fst A) → isInKer by-η z
  killed z = T.rec (ST.squash₂ _ _) (λ { (x , p) → cong (fst by-η) (sym p)
    ∙ natural x ∙ cong (fst v) (zero x) ∙ pres1 (snd v) }) (onto z)
