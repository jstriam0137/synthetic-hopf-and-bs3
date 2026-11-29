{-# OPTIONS --safe --cubical #-}
module HopfStable.OrderTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfStable.QuaternionicOrder

private
  variable ℓ : Level

module _ (G H : Group ℓ) (f : GroupHom G H) where
  hom-power : (n : ℕ) (x : fst G)
    → fst f (pow G n x) ≡ pow H n (fst f x)
  hom-power zero x = IsGroupHom.pres1 (snd f)
  hom-power (suc n) x =
    IsGroupHom.pres· (snd f) x (pow G n x)
    ∙ cong (GroupStr._·_ (snd H) (fst f x)) (hom-power n x)

  -- Only reflection of zero on this finite cyclic subgroup is required.
  -- No injectivity on the entire source group is assumed.
  image-order-from-cycle-reflection : (n : ℕ) (x : fst G)
    → HasExactOrder G n x
    → ((k : Fin n) → isInKer f (pow G (fst k) x)
        → pow G (fst k) x ≡ GroupStr.1g (snd G))
    → HasExactOrder H n (fst f x)
  HasExactOrder.positive (image-order-from-cycle-reflection n x order reflect) =
    HasExactOrder.positive order
  HasExactOrder.annihilates (image-order-from-cycle-reflection n x order reflect) =
    sym (hom-power n x)
    ∙ cong (fst f) (HasExactOrder.annihilates order)
    ∙ IsGroupHom.pres1 (snd f)
  HasExactOrder.minimal (image-order-from-cycle-reflection n x order reflect) k p =
    HasExactOrder.minimal order k (reflect k (hom-power (fst k) x ∙ p))

equivalence-preserves-order : (G H : Group ℓ) (e : GroupEquiv G H)
  (n : ℕ) (x : fst G) → HasExactOrder G n x
  → HasExactOrder H n (equivFun (fst e) x)
equivalence-preserves-order G H e n x order =
  image-order-from-cycle-reflection G H (GroupEquiv→GroupHom e) n x order
    (λ k p → sym (retEq (fst e) (pow G (fst k) x))
      ∙ cong (invEq (fst e)) (p ∙ sym (IsGroupHom.pres1 (snd e)))
      ∙ retEq (fst e) (GroupStr.1g (snd G)))
