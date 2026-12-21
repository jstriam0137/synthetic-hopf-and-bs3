{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthThreePeriod where

-- A uniform exponent bound suffices to discard the infinitely
-- divisible kernel on the 2-primary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv; compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import SuspensionComposition using (iterate; raise; module Post)
open import TwelfthBinary using (D; module Composites)
import TwelfthBinary
import JamesTest
open IsGroupHom
open S using (∣_∣₂)

import TwelfthJamesImage as I
import StemSeven.RimRunJames as Pairs

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import HopfLiftDesuspension using (lift-over-sphere)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import UnstableClient using (quaternionic)
open import BinaryExponent using (times; commute; Exponent)
import StemSeven.EtaPre as Pre
import TwelfthAtTwo
import TwelfthFourthTest as F

private
  module X = GroupStr (snd D)
  s = suspMapπ'Hom {A = S₊∙ 2} 13
  abstract
    eta : (v : π' 14 (S₊∙ 2)) → Period 2 D (fst s v)
    eta = S.elim (λ _ → S.isSetPathImplicit) λ f →
      let (v , t) = lift-over-sphere 11 f
          g = Pre.With.At.by v (S₊∙ 3)
      in cong (pos 2 ℤ[ D ]·_) (cong (fst s) (sym (cong ∣_∣₂ t))
           ∙ Post.natural 13 2 1 HopfMap 1 ∣ v ∣₂)
        ∙ send {n = 2} g ∣ suspMap 2 HopfMap ∣₂ (Chart.period 1 _ (first 0) _)

  module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module J = TwelfthBinary.On h p
    abstract
      four : Exponent D 4
      four k x t = multiply D x 2 2 ∙ T.rec (X.is-set _ _) (λ { (v , e) →
          cong (pos 2 ℤ[ D ]·_) (sym e) ∙ eta v })
        (J.desuspend k _ (times D 2 (2 ^ k) x t) (homPresℤ· J.H x (pos 2)
          ∙ T.rec (S.squash₂ _ _) (λ { (y , r) → cong (pos 2 ℤ[ A 5 ]·_) (sym r)
            ∙ I.two y }) (TwelfthAtTwo.At.image h p k x t)))

  e = quaternionic 14
  f = GroupEquiv→GroupHom e
  g = GroupEquiv→GroupHom (invGroupEquiv e)

bottom : GroupHom F.A D
fst bottom x = snd (fst g x)
snd bottom = makeIsGroupHom λ x y → cong snd (pres· (snd g) x y)

abstract
  on-three : Exponent D 4
  on-three k x t = T.rec (X.is-set _ _) (λ { (h , p) → At.four h p k x t }) Pairs.extension

  fourth : Exponent F.A 4
  fourth k x t =
    let (b , c) = fst g x
        v = on-three k c (send {n = 2 ^ k} bottom x t)
        w = multiply (π'Gr 15 (S₊∙ 7)) b 2 2 ∙ F.Values.binary _
    in cong (pos 4 ℤ[ F.A ]·_) (sym (secEq (fst e) x)) ∙ send {n = 4} f (b , c) (≡-× w v)

-- If halving is possible inside the kernel, a uniform exponent for
-- the primary part forces every primary element of the kernel to vanish.
module Halves {B : Group₀} (i : GroupHom F.A B)
  (divide : (x : fst F.A) → isInKer i x →
    T.∥ Σ[ y ∈ fst F.A ] isInKer i y × (pos 2 ℤ[ F.A ]· y ≡ x) ∥₁) where
  private
    module V = GroupStr (snd F.A)
    step : (n : ℕ) (y x : fst F.A) → pos 2 ℤ[ F.A ]· y ≡ x →
      Period (2 ^ n) F.A x → Period (2 ^ suc n) F.A y
    step n y x p t = multiply F.A y 2 (2 ^ n) ∙ commute F.A 2 (2 ^ n) y
      ∙ cong (pos (2 ^ n) ℤ[ F.A ]·_) p ∙ t

  abstract
    trivial : (k : ℕ) (x : fst F.A) → Period (2 ^ k) F.A x → isInKer i x → x ≡ V.1g
    trivial k x t r = T.rec (V.is-set _ _) (λ { (y , a , p) → T.rec (V.is-set _ _)
      (λ { (z , _ , q) → sym p ∙ cong (pos 2 ℤ[ F.A ]·_) (sym q)
        ∙ sym (multiply F.A z 2 2)
        ∙ fourth (suc (suc k)) z (step (suc k) z y q (step k y x p t)) }) (divide y a) })
      (divide x r)
