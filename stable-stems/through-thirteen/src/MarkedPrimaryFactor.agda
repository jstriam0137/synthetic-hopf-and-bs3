{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedPrimaryFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import ProductLift
import ImageCoordinate

-- Suppose i embeds a group of exponent p in G and contains mG.
-- If m is invertible modulo p, then G splits as this specified
-- subgroup and G[m]. No global finiteness hypothesis is required.
module Split {G A : Group₀} (comm : Comm G) (i : GroupHom A G) (mono : isMono i)
    (p m : ℕ) (u : Inverse p m) (exp : (a : fst A) → Period p G (fst i a))
    (inc : (x : fst G) → isInIm i (pos m ℤ[ G ]· x)) where
  module K = Torsion G comm m
  private
    module X = GroupStr (snd G)
    module V = GroupStr (snd A)
    g = K.scale
    k : GroupHom K.group G
    k = fst , makeIsGroupHom (λ _ _ → refl)

    abstract
      recover : (a : fst A) → pos (fst u) ℤ[ G ]· fst g (fst i a) ≡ fst i a
      recover a = snd u G (fst i a) (exp a)

      detects : isInjective (compGroupHom i g)
      detects a t = mono {a} {V.1g}
        (sym (recover a) ∙ cong (pos (fst u) ℤ[ G ]·_) t
          ∙ rUnitℤ· G (pos (fst u)) ∙ sym (pres1 (snd i)))

      onto : (x : fst G) → isInIm (compGroupHom i g) (fst g x)
      onto x = T.map (λ { (a , t) → pos (fst u) ℤ[ A ]· a ,
        cong (fst g) (homPresℤ· i a (pos (fst u)))
          ∙ homPresℤ· g (fst i a) (pos (fst u)) ∙ recover a ∙ t }) (inc x)

    module Result = ProductLift.Split comm g i k detects (λ x t → kerGroup≡ g t)
      (λ a → snd a) (λ x t → T.∣ (x , t) , refl ∣₁) onto
    module Read = ImageCoordinate.Along g (compGroupHom i g)
      (Cubical.Algebra.Group.MorphismProperties.isInjective→isMono (compGroupHom i g) detects) onto

  chart : GroupEquiv (DirProd A K.group) G
  chart = Result.chart

  projection : GroupHom G A
  projection = Read.coefficient

  abstract
    retract : (a : fst A) → fst projection (fst i a) ≡ a
    retract a = Read.read (fst i a) a refl

    first : (a : fst A) → fst (fst chart) (a , GroupStr.1g (snd K.group)) ≡ fst i a
    first a = X.·IdR _
