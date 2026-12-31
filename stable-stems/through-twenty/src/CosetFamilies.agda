{-# OPTIONS --safe --cubical --guardedness #-}
module CosetFamilies where

-- If f distinguishes a point from the image of h, a family
-- distinguished through both maps doubles in size through f.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInIm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

Family : {G H : Group₀} → ℕ → GroupHom G H → Type
Family {G} n f = Σ[ v ∈ (Fin n → fst G) ]
  ({i j : Fin n} → fst f (v i) ≡ fst f (v j) → i ≡ j)

module Pair {G H : Group₀} (f : GroupHom G H) (x : fst G) (nz : ¬ isInKer f x) where
  private
    v : Fin 2 → fst G
    v (0 , _) = GroupStr.1g (snd G)
    v (1 , _) = x
    v (2 , ())
    inj : (i j : Fin 2) → fst f (v i) ≡ fst f (v j) → i ≡ j
    inj (0 , _) (0 , _) p = refl
    inj (1 , _) (1 , _) p = refl
    inj (0 , _) (1 , _) p = Empty.rec (nz (sym p ∙ pres1 (snd f)))
    inj (1 , _) (0 , _) p = Empty.rec (nz (p ∙ pres1 (snd f)))
    inj (2 , ()) _ p
    inj _ (2 , ()) p

  two : Family 2 f
  two = v , λ {i} {j} → inj i j

module Extend {G H K : Group₀} (f : GroupHom G H) (h : GroupHom K G)
  (x : fst G) (outside : (a : fst K) → ¬ (fst f x ≡ fst f (fst h a)))
  (n : ℕ) (u : Family n (compGroupHom h f)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module C = GroupStr (snd K)
    module I = Iso (Iso-Fin×Fin-Fin· {2} {n})
    g = compGroupHom h f
    y = fst u
    v : Fin 2 × Fin n → fst G
    v ((0 , _) , i) = fst h (y i)
    v ((1 , _) , i) = x A.· fst h (y i)
    v ((2 , ()) , _)

    abstract
      apart : (i j : Fin n) → ¬ (fst f (x A.· fst h (y i)) ≡ fst g (y j))
      apart i j e = outside (y j C.· C.inv (y i)) (sym (B.·IdR _)
        ∙ cong (fst f x B.·_) (sym (B.·InvR _))
        ∙ B.·Assoc _ _ _
        ∙ cong₂ B._·_ (sym (pres· (snd f) x (fst h (y i))) ∙ e)
          (sym (presinv (snd g) (y i))) ∙ sym (pres· (snd g) _ _))

    inj : (i j : Fin 2 × Fin n) → fst f (v i) ≡ fst f (v j) → i ≡ j
    inj ((0 , _) , i) ((0 , _) , j) e = ≡-× refl (snd u e)
    inj ((1 , _) , i) ((1 , _) , j) e = ≡-× refl (snd u (GroupTheory.·CancelL H (fst f x)
      (sym (pres· (snd f) x (fst h (y i))) ∙ e ∙ pres· (snd f) x (fst h (y j)))))
    inj ((1 , _) , i) ((0 , _) , j) e = Empty.rec (apart i j e)
    inj ((0 , _) , i) ((1 , _) , j) e = Empty.rec (apart j i (sym e))
    inj ((2 , ()) , i) _ e
    inj _ ((2 , ()) , j) e

  double : Family (2 · n) f
  double = (λ k → v (I.inv k)) , λ {i} {j} e →
    sym (I.sec i) ∙ cong I.fun (inj (I.inv i) (I.inv j) e) ∙ I.sec j

  abstract
    twice-in : Bound (2 · n) (fst H) → isInIm g (fst f (x A.· x))
    twice-in small = T.map (λ { (i , p) → read (I.inv i) p })
      (exhausts {m = 2 · n} small (λ i → fst f (fst double i)) (snd double) (fst f (x A.· x)))
      where
      read : (i : Fin 2 × Fin n) → fst f (v i) ≡ fst f (x A.· x) →
        Σ[ z ∈ fst K ] fst g z ≡ fst f (x A.· x)
      read ((0 , _) , i) e = y i , e
      read ((1 , _) , i) e = Empty.rec (outside (y i) (GroupTheory.·CancelL H (fst f x)
        (sym (pres· (snd f) x x) ∙ sym e ∙ pres· (snd f) x (fst h (y i)))))
      read ((2 , ()) , i) e
