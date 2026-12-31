{-# OPTIONS --safe --cubical --guardedness #-}
module BinarySuspensionImage where

-- In a split sequence with cyclic quotient C₂ₘ the suspension
-- image has one extra binary coordinate whenever the next kernel
-- projects into the multiples of two. The surviving lift retains
-- its chosen representative and the lower image may have a kernel.
open import Cubical.Foundations.Prelude hiding (lift; lower)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import CyclicStabilization using (combine)
open import StemSeven.TorsionTransfer using (Comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open IsGroupHom

C₂ = ℤGroup/ 2
bit : fst C₂
bit = 1 , tt

module At {A G Y D : Group₀} (c : Comm D) (k : ℕ)
  (e : GroupEquiv (ℤGroup/ (suc k · 2)) Y)
  (i : GroupHom A G) (f : GroupHom G Y)
  (exact : (x : fst G) → isInKer f x → isInIm i x)
  (kill : (a : fst A) → isInKer f (fst i a))
  (s : GroupHom Y G) (read : (y : fst Y) → fst f (fst s y) ≡ y)
  (u : GroupHom G D) (order : (x : fst G) → Period 2 D (fst u x)) where
  module K = Chart (suc (k · 2)) Y e
  z = fst s K.generator
  v = fst u z
  line = Generated.hom D v 1 (order z)
  lower = compGroupHom i u
  pair : GroupHom (DirProd C₂ A) D
  pair = combine c line lower
  private
    module X = GroupStr (snd G)
    module V = GroupStr (snd Y)
    module P = GroupStr (snd D)
    module I = GroupStr (snd A)
    abstract
      choose : (n : ℕ) → Σ[ d ∈ fst C₂ ] fst line d ≡ pos n ℤ[ D ]· v
      choose zero = (0 , tt) , pres1 (snd line)
      choose (suc n) = let d , q = choose n in GroupStr._·_ (snd C₂) bit d ,
        pres· (snd line) bit d ∙ cong₂ P._·_ (P.·IdR v) q

      realized : (x : fst G) → (d : fst C₂) → fst line d ≡ fst u (fst s (fst f x)) →
        isInIm pair (fst u x)
      realized x d p = T.map (λ { (a , t) → (d , a) , cong₂ P._·_ p
        (cong (fst u) t ∙ pres· (snd u) _ _ ∙ cong (P._· fst u x) (presinv (snd u) y))
          ∙ P.·Assoc _ _ _ ∙ cong (P._· fst u x) (P.·InvR _) ∙ P.·IdL _ })
        (exact (X.inv y X.· x)
          (pres· (snd f) _ _ ∙ cong (V._· fst f x) (presinv (snd f) y
            ∙ cong V.inv (read (fst f x))) ∙ V.·InvL _))
        where
        y : fst G
        y = fst s (fst f x)

  abstract
    image : (x : fst G) → isInIm pair (fst u x)
    image x = let d , q = choose (fst (invEq (fst e) (fst f x)))
      in realized x d (q ∙ sym (homPresℤ· (compGroupHom s u) K.generator (pos (fst (invEq (fst e) (fst f x)))))
        ∙ cong (fst (compGroupHom s u)) (K.generates (fst f x)))

    lift : (x : fst (DirProd C₂ A)) → isInIm u (fst pair x)
    lift (d , a) = T.∣ (pos (fst d) ℤ[ G ]· z X.· fst i a) ,
      pres· (snd u) _ _ ∙ cong (P._· fst lower a) (homPresℤ· u z (pos (fst d))) ∣₁

    at-zero : (a : fst A) → fst pair (GroupStr.1g (snd C₂) , a) ≡ fst lower a
    at-zero a = cong (P._· fst lower a) (pres1 (snd line)) ∙ P.·IdL _

    one : fst pair (bit , I.1g) ≡ v
    one = cong₂ P._·_ (P.·IdR v) (pres1 (snd lower)) ∙ P.·IdR _

  module Detect (nonzero : ¬ Period (suc k) Y K.generator)
    (test : (x : fst G) → isInKer u x → Period (suc k) Y (fst f x)) where
    private
      abstract
        impossible : (a : fst A) → ¬ isInKer pair (bit , a)
        impossible a r = nonzero (cong (pos (suc k) ℤ[ Y ]·_)
          (sym (pres· (snd f) z (fst i a) ∙ cong₂ V._·_ (read K.generator) (kill a) ∙ V.·IdR _))
          ∙ test (z X.· fst i a) (pres· (snd u) _ _
            ∙ cong (P._· fst lower a) (sym (P.·IdR v)) ∙ r))

    abstract
      injective : isInjective lower → isInjective pair
      injective m (d , a) = ℤ/2-elim {A = λ b → isInKer pair (b , a) → (b , a) ≡ ((0 , tt) , I.1g)}
        (λ r → ≡-× refl (m a (sym (at-zero a) ∙ r))) (λ r → Empty.rec (impossible a r)) d
