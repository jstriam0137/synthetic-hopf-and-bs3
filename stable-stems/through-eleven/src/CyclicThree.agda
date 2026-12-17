{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicThree where

-- Quotienting by one element identifies any chosen pair of elements.
-- If one such quotient annihilates the identity, that element generates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom; Group→AbGroup; AbGroup→Group; AbGroupStr)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.CyclicPower using (module Generated)
open import CyclicSections using (Equalized)

module On (A : AbGroup ℓ-zero) where
  private
    G = AbGroup→Group A
    module G = GroupStr (snd G)
    module M = AbGroupStr (snd A)
  module Period (period : (a : fst A) → pos 3 ℤ[ G ]· a ≡ G.1g) where
    powers : (a : fst A) → GroupHom (ℤGroup/ 3) G
    powers a = Generated.hom G a 2 (period a)
    module C (a : fst A) = Cokernel (powers a) M.+Comm
    module At (a : fst A) where
      private
        module Q = GroupStr (snd (C.Q a))
        comm : (x y : fst (C.Q a)) → x Q.· y ≡ y Q.· x
        comm = SQ.elimProp2 (λ _ _ → Q.is-set _ _) (λ x y → cong SQ.[_] (M.+Comm x y))
      quotient : AbGroup ℓ-zero
      quotient = Group→AbGroup (C.Q a) comm
    B = At.quotient
    q : (a : fst A) → AbGroupHom A (B a)
    q = C.project
    abstract
      all : (x y : fst A) → Equalized (λ a → fst (q a)) x y
      all x y = T.∣ a , SQ.eq/ x y T.∣ (1 , tt) , G.·IdR a ∣₁ ∣₁
        where a : fst A
              a = x G.· G.inv y

      onto : (a : fst A) → ((x : fst A) → isInKer (q a) x) → isSurjective (powers a)
      onto a f x = C.kernel a x (f x)
