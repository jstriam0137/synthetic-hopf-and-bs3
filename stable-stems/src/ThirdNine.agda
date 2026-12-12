{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdNine where

-- The two projective extensions force two successive factors of three.
-- The second factor comes from the nonzero Moore composite.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ThirdExtension using (d3)
open import StemSeven.FixedThird using (α; M)
open import StemSeven.FourthStem using (q; chart; fourth-stem)
open import BS3OctonionicProjection using (projection; spherical)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.SixKernel as Six
import StemSeven.TorsionTransfer as TT
import StemSeven.ThirdWitness as W
open import ThirdTargets
import ThirdBounds as Bounds
import ThirdPairing as Pair
open import ThirdPairing using (D; outer)
import ThirdRestriction as R
import ThirdLift as Lifted
open import ThirdLift using (pre; degree-map)
import MooreBoundary as B
import MooreHit as Hit
import ThirdDivision as Div
open import ThirdDivision using (Divides; unique)

private
  abstract
    kernel : Hit.Kernel
    kernel = Six.On.kernel q chart fourth-stem projection spherical

    represent : {U : Type₀} (x : ST.∥ U ∥₂) → T.∥ Σ[ u ∈ U ] ST.∣ u ∣₂ ≡ x ∥₁
    represent = ST.elim (λ _ → isProp→isSet T.squash₁) λ u → T.∣ u , refl ∣₁

  confirm : {P : Type₀} → Dec P → ¬ ¬ P → P
  confirm (yes p) _ = p
  confirm (no n) e = Cubical.Data.Empty.rec (e n)

  module For (F : Pair.Family) (a : S₊∙ 6 →∙ S₊∙ 3) (rep : ST.∣ a ∣₂ ≡ W.element) where
    open Pair.On F
    module L = Lifted.On F a rep
    open R.On a rep
    module Divide = Div.On p w period nonzero
    first = Divide.divides value L.first

    module Triple (x : fst G) (eq : pos 3 ℤ[ G ]· x ≡ value) where
      y = fst p x
      abstract
        triple : pos 3 ℤ[ H ]· y ≡ 1π' 5
        triple = sym (homPresℤ· p x (pos 3)) ∙ cong (fst p) eq ∙ L.first

      module Test (bad : ¬ y ≡ 1π' 5) (b : S₊∙ 8 →∙ S₊∙ 5) (r : ST.∣ b ∣₂ ≡ fst α)
        (d : (t : S₊ 8) → fst d3 (fst b t) ≡ pt (S₊∙ 5)) (j : Hit.Hit (B.Rim.coextension b r d)) where
        h = fst j
        coeff = Bounds.Target.span y triple bad ST.∣ h ∘∙ Hit.edge∙ ∣₂ (Hit.period h)
        n = fst coeff

        abstract
          choose : T.∥ Σ[ u ∈ (S₊∙ 5 →∙ K) ] ST.∣ u ∣₂ ≡ pos n ℤ[ G ]· x ∥₁
          choose = represent (pos n ℤ[ G ]· x)

        module Read (u : S₊∙ 5 →∙ K) (class : ST.∣ u ∣₂ ≡ pos n ℤ[ G ]· x) where
          lower = bottom ∘∙ degree-map n
          abstract
            on-bottom : T.∥ h ∘∙ Hit.edge∙ ≡ restrict a ∘∙ u ∥₁
            on-bottom = Iso.fun ST.PathIdTrunc₀Iso
              (sym (cong (fst p) class ∙ homPresℤ· p x (pos n) ∙ snd coeff))

            over : T.∥ lower ≡ u ∘∙ d3 ∥₁
            over = let times = TT.Torsion.scale G (π'-comm 3) n in
              Iso.fun ST.PathIdTrunc₀Iso (pre n bottom ∙ cong (fst times) (sym eq)
                ∙ homPresℤ· times x (pos 3) ∙ cong (pos 3 ℤ[ G ]·_) (sym class) ∙ sym (pre 3 u))

          module Data (s : L.Null) (m : h ∘∙ Hit.edge∙ ≡ restrict a ∘∙ u)
            (o : lower ≡ u ∘∙ d3) (close : outer ∘∙ (degree-map n ∘∙ b) ≡ const∙ _ _) where
            z : typ D → Σ[ k ∈ typ K ] fst h B.top ≡ fst (restrict a) k
            z v = lowered v , snd h ∙ s v

            module Check = B.Rim.Test b r d Bounds.shortK Bounds.shortV (fst (restrict a))
              (fst u) (fst h) (λ i → cong (λ f → fst f i) m)
              (z ∘ fst outer ∘ fst (degree-map n)) (λ i → cong (λ f → fst f i) o)
              (z (pt D) , λ t → cong z (cong (λ f → fst f t) close))

            absurd : ⊥
            absurd = T.rec isProp⊥ (snd j) Check.zero

          abstract
            reject : ⊥
            reject = T.rec isProp⊥ (λ s → T.rec isProp⊥ (λ m → T.rec isProp⊥ (λ o →
              T.rec isProp⊥ (Data.absurd s m o) (Lifted.outer-zero b r n)) over) on-bottom) L.inside

        abstract
          reject : ⊥
          reject = T.rec isProp⊥ (λ { (u , c) → Read.reject u c }) choose

      abstract
        second : y ≡ 1π' 5
        second = confirm (Bounds.Target.decide (fst p w) period nonzero y triple)
          (λ bad → T.rec isProp⊥ (λ { (b , r) → T.rec isProp⊥ (λ d →
            T.rec isProp⊥ (Test.reject bad b r d) (Hit.exists kernel (B.Rim.coextension b r d)))
            (B.fill b r) }) (represent (fst α)))

        result : Divides 9 value
        result = let v , e = Divide.divides x second
          in v , multiply G v 3 3 ∙ cong (pos 3 ℤ[ G ]·_) e ∙ eq

    result : Divides 9 value
    result = Triple.result (fst first) (snd first)

abstract
  divisible : (F : Pair.Family) → Σ[ x ∈ fst G ] pos 9 ℤ[ G ]· x ≡ Pair.On.value F
  divisible F = T.rec (unique (Pair.On.value F)) (λ { (a , p) → For.result F a p })
    (represent W.element)
