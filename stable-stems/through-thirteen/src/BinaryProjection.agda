{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryProjection where

-- Read a homomorphism on a binary chart from its two basis values.
-- The result concerns every class, with no choice of representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom)
open IsGroupHom

C = ℤGroup/ 2
K = DirProd C C
a : fst K
a = (1 , tt) , (0 , tt)
b : fst K
b = (0 , tt) , (1 , tt)

first : GroupHom K C
first = fst , makeIsGroupHom (λ _ _ → refl)
second : GroupHom K C
second = snd , makeIsGroupHom (λ _ _ → refl)

module At {G : Group₀} (e : GroupEquiv K G) where
  read : fst G → fst K
  read = invEq (fst e)
  point : fst K → fst G
  point = fst (fst e)
  opaque
    computes : {D : Group₀} (u : GroupHom G D) (v : GroupHom K D) →
      fst u (point a) ≡ fst v a → fst u (point b) ≡ fst v b →
      (x : fst G) → fst u x ≡ fst v (read x)
    computes {D} u v p q x = cong (fst u) (sym (secEq (fst e) x)) ∙ cases (read x)
      where
      f : GroupHom K D
      f = compGroupHom (GroupEquiv→GroupHom e) u
      cases : (i : fst K) → fst f i ≡ fst v i
      cases ((0 , _) , (0 , _)) = pres1 (snd f) ∙ sym (pres1 (snd v))
      cases ((1 , _) , (0 , _)) = p
      cases ((0 , _) , (1 , _)) = q
      cases ((1 , _) , (1 , _)) = pres· (snd f) a b ∙ cong₂ (GroupStr._·_ (snd D)) p q
        ∙ sym (pres· (snd v) a b)
      cases ((2 , ()) , _)
      cases (_ , (2 , ()))
