{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubeGeneration where

-- Reduce a proposition on a binary cube to the origin and the generating axes.

open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import SplitKernel using (C₂; Cube; a₁; a₂; a₃)

private
  module P = GroupStr (snd Cube)
  o = GroupStr.1g (snd C₂)
  open IsGroupHom

abstract
  generate : {A : Group₀} (e : GroupEquiv Cube A) (D : fst A → Type₀) →
    D (GroupStr.1g (snd A)) →
    ((x y : fst A) → D x → D y → D (GroupStr._·_ (snd A) x y)) →
    D (fst (fst e) a₁) → D (fst (fst e) a₂) → D (fst (fst e) a₃) →
    (z : fst A) → D z
  generate {A} e D unit closed p q r z = subst D (secEq (fst e) z) (all (invEq (fst e) z))
    where
    x : fst Cube → fst A
    x = fst (fst e)
    F : fst Cube → Type₀
    F v = D (x v)
    zero : F P.1g
    zero = subst D (sym (pres1 (snd e))) unit
    add : (a b : fst Cube) → F a → F b → F (a P.· b)
    add a b s t = subst D (sym (pres· (snd e) a b)) (closed (x a) (x b) s t)
    all : (v : fst Cube) → F v
    all (a , b , c) = subst F
      (≡-× (GroupStr.·IdR (snd C₂) a) (≡-×
        (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdR (snd C₂) b)
        (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdL (snd C₂) c)))
      (add (a , o , o) ((o , b , o) P.· (o , o , c))
        (ℤ/2-elim {A = λ k → F (k , o , o)} zero p a)
        (add (o , b , o) (o , o , c)
          (ℤ/2-elim {A = λ k → F (o , k , o)} zero q b)
          (ℤ/2-elim {A = λ k → F (o , o , k)} zero r c)))
