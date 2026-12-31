{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ParityByLifts where

-- A surjective bit on a cover detects its kernel if the quotient
-- has two cyclic axes lifted with zero reading, together with a
-- complement on which doubling is onto.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
import JamesDifferential
import CyclicAxes
open IsGroupHom

module At (m n : ℕ) {A B C L : Group₀}
  (p : GroupHom A B) (h : GroupHom A C)
  (onto : isSurjective p) (bit : isSurjective h)
  (e : GroupEquiv (DirProd (DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))) L) B)
  (double : GroupEquiv L L)
  (twice : (x : fst L) → fst (fst double) x ≡ GroupStr._·_ (snd L) x x)
  (period : (v : fst C) → GroupStr._·_ (snd C) v v ≡ GroupStr.1g (snd C)) where
  D = DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))
  module Axis = CyclicAxes.With m n {D} idGroupEquiv
  private
    module G = GroupStr (snd D)
    module V = GroupStr (snd L)
    module W = GroupStr (snd C)
    include : GroupHom D (DirProd D L)
    include = (λ x → x , V.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (V.·IdR _)))

  module Under (trivial : (x : fst A) → isInKer p x → isInKer h x) where
    module Dsc = JamesDifferential.Along.Onto p h trivial onto
    f = compGroupHom (GroupEquiv→GroupHom e) Dsc.hom
    g = compGroupHom include f
    module Tst = Axis.Map g

    abstract
      odd : (x : fst L) → isInKer f (G.1g , x)
      odd x = let y = invEq (fst double) x
        in cong (fst f) (≡-× (sym (G.·IdR _)) (sym (secEq (fst double) x) ∙ twice y))
          ∙ pres· (snd f) (G.1g , y) (G.1g , y) ∙ period _

      all : isInKer g Axis.left → isInKer g Axis.right → (x : fst B) → isInKer Dsc.hom x
      all a b x = let u , v = invEq (fst e) x in
        cong (fst Dsc.hom) (sym (secEq (fst e) x))
          ∙ cong (fst f) (≡-× (sym (G.·IdR u)) (sym (V.·IdL v)))
          ∙ pres· (snd f) (u , V.1g) (G.1g , v)
          ∙ cong₂ W._·_ (Tst.second a b u ∙ rUnitℤ· C _) (odd v) ∙ W.·IdR _

      impossible : (b : fst C) → ¬ (b ≡ W.1g) → isInKer g Axis.left → isInKer g Axis.right → Empty.⊥
      impossible b nz l r = T.rec Empty.isProp⊥ (λ { (v , t) → nz
        (sym t ∙ sym (Dsc.triangle v) ∙ all l r (fst p v)) }) (bit b)
