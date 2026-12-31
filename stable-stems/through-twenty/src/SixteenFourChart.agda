{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenFourChart where

-- A marked lift of the central involution doubles the first
-- elementary divisor, leaving the second coordinate unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import CyclicDyadic using (module Powers)
open import DyadicPowers using (dyadic; natural)
open import CyclicDyadicPair using (Independent; module Pair)
open import EightFourChart using (module P)
open IsGroupHom

module Q = Pair 3 1 14 2 refl refl
Mark : (G : Group₀) → fst G → Type₀
Mark G x = Σ[ e ∈ GroupEquiv Q.C G ] fst (fst e) ((1 , tt) , (0 , tt)) ≡ x
a b : fst P.C
a = (1 , tt) , (0 , tt)
b = (0 , tt) , (1 , tt)

module At {G : Group₀} (comm : Comm G) (f : GroupHom P.C G) (mono : isMono f)
  (z : fst G) (lifted : pos 8 ℤ[ G ]· z ≡ fst f (pos 4 ℤ[ P.C ]· a)) where
  private
    module A = GroupStr (snd G)
    module V = GroupStr (snd P.C)
    D = dyadic G
    E = dyadic P.C
    t = fst f b

    abstract
      value : D 3 z ≡ fst f (E 2 a)
      value = sym (Powers.read G 3 z) ∙ lifted ∙ cong (fst f) (Powers.read P.C 2 a)
      independent : Independent G 3 1 z t
      independent = order₁ , order₂ ,
        (λ r → snotz (cong (λ w → fst (fst w))
          (mono {E 2 a} {V.1g} (sym value ∙ r ∙ sym (pres1 (snd f)))))) ,
        (λ r → snotz (cong (λ w → fst (snd w))
          (mono {E 1 b} {V.1g} (natural f 1 b ∙ r ∙ sym (pres1 (snd f)))))) ,
        λ r → snotz (cong (λ w → fst (fst w))
          (mono {E 2 a} {E 1 b} (sym value ∙ r ∙ sym (natural f 1 b))))
        where
        order₁ : D 4 z ≡ A.1g
        order₁ = cong₂ A._·_ value value ∙ sym (pres· (snd f) (E 2 a) (E 2 a)) ∙ pres1 (snd f)
        order₂ : D 2 t ≡ A.1g
        order₂ = sym (natural f 2 b) ∙ pres1 (snd f)

  module U = Q.With G comm z t independent
  chart : Bound 64 (fst G) → Mark G z
  chart p = U.chart p , U.first
