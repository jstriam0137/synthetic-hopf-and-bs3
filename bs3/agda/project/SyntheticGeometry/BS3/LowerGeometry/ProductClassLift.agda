{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ProductClassLift where

-- Two specified class-extension lifts are simultaneously realized in
-- the extension of the product representative.  Joint word values retain
-- their exact pair of double loops.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Functions.Fibration as Fib
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.ProductExtensionLifting as PairLift
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

module Product {ℓG ℓY ℓZ : Level} (G : Group ℓG) {Y : Type ℓY} {Z : Type ℓZ}
  (level-Y : isOfHLevel 4 Y) (level-Z : isOfHLevel 4 Z)
  (connected-Y : isConnected 3 Y) (connected-Z : isConnected 3 Z)
  (f : EM.EM₁ G → Y) (h : EM.EM₁ G → Z) where
  private
    T = Y × Z
    level-T = isOfHLevel× 4 level-Y level-Z
    pair : EM.EM₁ G → T
    pair x = f x , h x
    e = FromClass.bundle G T level-T pair
    a = FromClass.bundle G Y level-Y f
    b = FromClass.bundle G Z level-Z h
    l = Post.postcomposition G level-T level-Y pair fst
    r = Post.postcomposition G level-T level-Z pair snd
    module E = Class.Extension G T level-T pair using (surjects)
    module F = Class.Extension G Y level-Y f using (vertical-injective)
    module H = Class.Extension G Z level-Z h using (vertical-injective)
    connected-T : isConnected 3 T
    connected-T = isConnectedFun→isConnected 3
      (isConnectedComp (λ _ → tt) fst 3 (isConnected→isConnectedFun 3 connected-Y)
        (λ y → isConnectedRetractFromIso 3
          (equivToIso (Fib.fiberEquiv (λ (_ : Y) → Z) y)) connected-Z))

  combine : coeff a .fst → coeff b .fst → coeff e .fst
  combine u v i j = u i j , v i j
  left : (u : coeff a .fst) (v : coeff b .fst)
    → map-total l .fst (vert e .fst (combine u v)) ≡ vert a .fst u
  left u v = refl
  right : (u : coeff a .fst) (v : coeff b .fst)
    → map-total r .fst (vert e .fst (combine u v)) ≡ vert b .fst v
  right u v = refl

  module Pair = PairLift.Pair l r combine left right (E.surjects connected-T)
    using (simultaneous)
  open Pair public renaming (simultaneous to prescribe)

  identify : (s : total e .fst) → proj e .fst s ≡ GroupStr.1g (G .snd)
    → (u : coeff a .fst) (v : coeff b .fst)
    → map-total l .fst s ≡ vert a .fst u → map-total r .fst s ≡ vert b .fst v
    → s ≡ vert e .fst (combine u v)
  identify s zero u v ls rs = sym eqv ∙ cong (vert e .fst) (cong₂ combine fst-eq snd-eq)
    where
    w = fiber-at-unit e s zero .fst
    eqv = fiber-at-unit e s zero .snd
    fst-eq = F.vertical-injective (map-coeff l .fst w) u
      (sym (map-vert l w) ∙ cong (map-total l .fst) eqv ∙ ls)
    snd-eq = H.vertical-injective (map-coeff r .fst w) v
      (sym (map-vert r w) ∙ cong (map-total r .fst) eqv ∙ rs)

  joint-words : (x y : G .fst) (s : L.Lifts a x y) (t : L.Lifts b x y)
    → PT.∥ Σ[ u ∈ L.Lifts e x y ]
      ((w : W.Word) (i : coeff a .fst) (j : coeff b .fst)
        → W.value G x y w ≡ GroupStr.1g (G .snd)
        → L.has s w i → L.has t w j → L.has u w (combine i j)) ∥₁
  joint-words x y s t = PT.rec PT.squash₁
    (λ { (u , hu , lu , ru) → PT.map
      (λ { (v , hv , lv , rv) → L.lifts u v hu hv , λ w i j zero si tj →
        identify (L.read (L.lifts u v hu hv) w) (L.over (L.lifts u v hu hv) w ∙ zero) i j
          (W.natural (map-total l) u v w
            ∙ cong₂ (λ u v → W.value (total a) u v w) lu lv ∙ si)
          (W.natural (map-total r) u v w
            ∙ cong₂ (λ u v → W.value (total b) u v w) ru rv ∙ tj) })
      (prescribe y (L.second-lift s) (L.second-lift t) (L.over-second s) (L.over-second t)) })
    (prescribe x (L.first-lift s) (L.first-lift t) (L.over-first s) (L.over-first t))
