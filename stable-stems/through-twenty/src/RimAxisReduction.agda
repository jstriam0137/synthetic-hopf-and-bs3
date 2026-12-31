{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxisReduction where

-- Remove the left variation in the James boundary. The last scale
-- is a unit modulo three, so the resulting relation tests the full
-- primitive part of π₁₇(S¹⁰).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FifthRimGenerator using (K; module At)
open import RimShift using (G; F; J₂; module V; module Hi)
open import RimResidueBasis using (Primitive)
open import RimCubicWitness using (Fibre; exists; right)
import RimPrimitive as P
import RimLeftVariation as W
import RimSeventeen as S
open IsGroupHom
open Hi using (δ)

private
  four = Torsion.scale F (π'-comm 15 {A = M.Q.fib}) 4
  module A = GroupStr (snd F)
  module B = GroupStr (snd S.G)
  scale = Torsion.scale F (π'-comm 15 {A = M.Q.fib}) 32
  p = M.Q.fib→A 16

module Axis (v : Fibre) where
  open At v using (axis; lift-axis)

  private
    abstract
      projected : (z : fst K) → isInKer p (fst axis z)
      projected z = T.rec (B.is-set _ _) (λ { (x , e) →
        cong (fst p) (sym e) ∙ Hi.zero x }) (lift-axis z)

      killed : (z : fst K) (y : fst J₂) (w : fst W.V) →
        (fst W.pre w A.· (pos 2 ℤ[ F ]· fst axis z)) ≡ fst δ y →
        (pos 8 ℤ[ F ]· fst axis z) ≡ fst δ (pos 4 ℤ[ J₂ ]· y)
      killed z y w t = sym (A.·IdL _) ∙ cong₂ A._·_ (sym (W.kill w vanish))
          (multiply F (fst axis z) 4 2)
        ∙ sym (pres· (snd four) (fst W.pre w) (pos 2 ℤ[ F ]· fst axis z))
        ∙ cong (fst four) t ∙ sym (homPresℤ· δ y (pos 4))
        where
        vanish : isInKer p (fst W.pre w)
        vanish = sym (B.·IdR _) ∙ cong (fst p (fst W.pre w) B.·_)
          (sym (homPresℤ· p (fst axis z) (pos 2) ∙ cong (pos 2 ℤ[ S.G ]·_) (projected z)
            ∙ rUnitℤ· S.G (pos 2)))
          ∙ sym (pres· (snd p) (fst W.pre w) (pos 2 ℤ[ F ]· fst axis z))
          ∙ cong (fst p) t ∙ Hi.zero y

      reduce : (z : fst K) (y : fst J₂) (u : fst W.V) →
        (fst W.pre u A.· (pos 2 ℤ[ F ]· fst (π'∘∙Hom 16 v) z)) ≡ fst δ y →
        (pos 8 ℤ[ F ]· fst axis z) ≡ fst δ (pos 128 ℤ[ J₂ ]· y)
      reduce z y u t = killed z (pos 32 ℤ[ J₂ ]· y) (pos 32 ℤ[ W.V ]· u)
        (cong₂ A._·_ (homPresℤ· W.pre u (pos 32))
           (sym (homPresℤ· scale (fst (π'∘∙Hom 16 v) z) (pos 2)))
         ∙ sym (pres· (snd scale) (fst W.pre u) (pos 2 ℤ[ F ]· fst (π'∘∙Hom 16 v) z))
         ∙ cong (fst scale) t ∙ sym (homPresℤ· δ y (pos 32)))
         ∙ cong (fst δ) (sym (multiply J₂ y 4 32))

  abstract
    realize : (w : fst P.V) → fst P.p ∣ v ∣₂ ≡ fst P.E w →
      T.∥ Σ[ z ∈ fst K ] Σ[ y ∈ fst J₂ ] Primitive z ×
         isInIm right (fst V.realize y) ×
         ((pos 8 ℤ[ F ]· fst axis z) ≡ fst δ (pos 128 ℤ[ J₂ ]· y)) ∥₁
    realize w t = T.map (λ { (z , y , u , a , b , e) → z , y , a , b , reduce z y u e })
      (exists v w t)
