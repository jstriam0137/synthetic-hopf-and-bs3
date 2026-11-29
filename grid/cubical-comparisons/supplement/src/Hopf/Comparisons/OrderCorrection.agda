{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.Comparisons.OrderCorrection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfStable.QuaternionicOrder using (pow; pow-two; HasExactOrder)
open import HopfStable.QuaternionicObligations using (orient)
open import HopfStable.OrderTransport using (image-order-from-cycle-reflection)
open import Hopf.Comparisons.EvenOrder using (doubleEvenOrder)

module Correction {ℓ : Level} (G H : Group ℓ) (f : GroupHom G H)
  (w : fst G) (kernel : isInKer f w) (x : fst G) where
  private
    orientedVanishes : (s : Bool) → isInKer f (orient G s w)
    orientedVanishes false = kernel
    orientedVanishes true = IsGroupHom.presinv (snd f) w
      ∙ cong (GroupStr.inv (snd H)) kernel ∙ GroupTheory.inv1g H

  correction : Bool → fst G
  correction s = GroupStr._·_ (snd G) (GroupStr._·_ (snd G) x x)
    (GroupStr.inv (snd G) (orient G s w))

  imageIsDouble : (s : Bool) → fst f (correction s) ≡ pow H 2 (fst f x)
  imageIsDouble s =
    IsGroupHom.pres· (snd f) _ _
    ∙ cong₂ (GroupStr._·_ (snd H))
        (IsGroupHom.pres· (snd f) x x)
        (IsGroupHom.presinv (snd f) (orient G s w)
         ∙ cong (GroupStr.inv (snd H)) (orientedVanishes s)
         ∙ GroupTheory.inv1g H)
    ∙ GroupStr.·IdR (snd H) _
    ∙ sym (pow-two H (fst f x))

  module Even (n : ℕ) where
    private
      d = suc n + suc n
    record Inputs : Type ℓ where
      field
        orientation : Bool
        order : HasExactOrder G d (correction orientation)
        survives : (a : Fin d) → isInKer f (pow G (fst a) (correction orientation)) →
          pow G (fst a) (correction orientation) ≡ GroupStr.1g (snd G)

    orderOfImage : Inputs → HasExactOrder H (d + d) (fst f x)
    orderOfImage inputs = doubleEvenOrder H (fst f x) n
      (subst (HasExactOrder H d) (imageIsDouble orientation)
        (image-order-from-cycle-reflection G H f d (correction orientation) order survives))
      where open Inputs inputs
