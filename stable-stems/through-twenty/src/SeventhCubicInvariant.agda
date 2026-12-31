{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCubicInvariant where

-- The external product on S⁶ × S⁶ × S⁶ has coefficient +1 on the
-- third divided power. This fixes the integral sign of the James map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T

private module SeventhTripleTest where
  -- The external product on triples of letters detects an integral class
  -- in three times the dimension of a letter.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
  open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
  open import Cubical.ZCohomology.Properties using (isHomogeneousKn; isConnectedKn)
  open import DividedCoordinates using (cup)
  import JamesWordClasses
  open JamesWordClasses.At 4 using (Words; word₃)
  open import SevenColumnsTest using (two)

  private
    X = S₊∙ 6
    module Read (n : ℕ) (gysin : coHomK n ≃ (X →∙ coHomK-ptd (6 + n))) where
      Y = coHomK-ptd (6 + n)
      R : typ Y → Type₀
      R y = X →∙ (typ Y , y)
      slide : (y : typ Y) → R y ≃ coHomK n
      slide y = compEquiv (pathToEquiv (cong (X →∙_) (sym (isHomogeneousKn (6 + n) y))))
        (invEquiv gysin)

      prefix : (f : Words → typ Y) (w : Words) → R (f w)
      prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

      derive : (Words → typ Y) → Words → coHomK n
      derive f w = fst (slide (f w)) (prefix f w)

      same : (f g : Words → typ Y) (w : Words) →
        ((x : S₊ 6) → f (x J.∷ w) ≡ g (x J.∷ w)) → derive f w ≡ derive g w
      same f g w p = sym (forget (f w) (prefix f w)) ∙ cong read (funExt p)
        ∙ forget (g w) (prefix g w)
        where
        read : (S₊ 6 → typ Y) → coHomK n
        read u = fst (slide (u (pt X))) (u , refl)
        forget : (y : typ Y) (u : R y) → read (fst u) ≡ fst (slide y) u
        forget y (u , q) i = fst (slide (q i)) (u , λ j → q (i ∧ j))

      module Recover (f g : Words → typ Y) (q : derive f ≡ derive g) where
        step : (w : Words) (p : f w ≡ g w) → PathP (λ i → R (p i)) (prefix f w) (prefix g w)
        step w p i = hcomp (λ j → λ
          { (i = i0) → retEq (slide (f w)) (prefix f w) j
          ; (i = i1) → retEq (slide (g w)) (prefix g w) j })
          (invEq (slide (p i)) (q i w))

        go : f J.[] ≡ g J.[] → (w : Words) → f w ≡ g w
        go e J.[] = e
        go e (x J.∷ w) i = fst (step w (go e w) i) x
        go e (J.unit w j) i = snd (step w (go e w) i) (~ j)

      injective : (f g : Words → typ Y) →
        S.∣ derive f ∣₂ ≡ S.∣ derive g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
      injective f g e = T.rec (S.squash₂ _ _) (λ q → Tr.rec (S.squash₂ _ _)
        (λ p → cong S.∣_∣₂ (funExt (Recover.go f g q p)))
        (fst (isConnectedPath 1 (isConnectedSubtr' (5 + n) 2 (isConnectedKn (5 + n))) (f J.[]) (g J.[]))))
        (Iso.fun S.PathIdTrunc₀Iso e)

    abstract
      c₁₂ : coHomK 12 ≃ (X →∙ coHomK-ptd 18)
      c₁₂ = fst (cup 6 12)
    module Third = Read 12 c₁₂

  abstract
    three : (f g : Words → coHomK 18) →
      S.∣ f ∘ word₃ ∣₂ ≡ S.∣ g ∘ word₃ ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
    three f g q = T.rec (S.squash₂ _ _) (λ p → Third.injective f g
      (two (Third.derive f) (Third.derive g)
        (λ y z → Third.same f g (y J.∷ z J.∷ J.[]) (λ x → funExt⁻ p (x , y , z)))))
      (Iso.fun S.PathIdTrunc₀Iso q)

open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import SevenRestriction using (encode)
import EvenWordPowers
module Word = EvenWordPowers.For 4
open Word using (S; W; u; quadratic; linear)
cubic = Word.power 2
open SeventhTripleTest using (three)
import SeventhCubicSmash as Smash
import OrderedJamesTriples
open Smash using (module Target)

private
  open Smash using (X; Y; Triple)
  abstract
    one : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 12
    one z = rUnitₖ 12 _ ∙ ⌣ₖ-0ₖ 6 6 (u z)

    two : (y z : S) → quadratic (y J.∷ z J.∷ J.[]) ≡ u y ⌣ₖ u z
    two y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (rUnitₖ 6 (u z))) (one z) ∙ rUnitₖ 12 _

    vanish : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 18
    vanish y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (one z) ∙ ⌣ₖ-0ₖ 6 12 (u y))
      (rUnitₖ 18 _ ∙ ⌣ₖ-0ₖ 6 12 (u z)) ∙ rUnitₖ 18 _

    evaluate : (x y z : S) → cubic (x J.∷ y J.∷ z J.∷ J.[]) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))
    evaluate x y z = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z)) (vanish y z) ∙ rUnitₖ 18 _

James = Ω (S₊∙ 7) →∙ Ω (S₊∙ 19)
Agreement : James → Type₀
Agreement h = ST.∣ Target.u ∘ fst h ∣₂ ≡ ST.∣ cubic ∘ fst encode ∣₂

private
  module From (h : Triple →∙ Ω Y) (p : Smash.Agreement h) where
    module Read = OrderedJamesTriples.On X Y h

    f : James
    f = Read.triples ∘ fst encode , refl

    abstract
      coefficient : (x y z : S) → Target.u (Read.triples (x J.∷ y J.∷ z J.∷ J.[]))
        ≡ cubic (x J.∷ y J.∷ z J.∷ J.[])
      coefficient x y z = cong Target.u (Read.three x y z) ∙ p x y z ∙ sym (evaluate x y z)

      class : ST.∣ Target.u ∘ Read.triples ∣₂ ≡ ST.∣ cubic ∣₂
      class = three (Target.u ∘ Read.triples) cubic
        (cong ST.∣_∣₂ (funExt λ { (x , y , z) → coefficient x y z }))

      witness : Agreement f
      witness = cong (ST.map (_∘ fst encode)) class

abstract
  exists : T.∥ Σ[ h ∈ James ] Agreement h ∥₁
  exists = T.map (λ { (h , p) → From.f h p , From.witness h p }) Smash.exists

import JamesCupLift
import SevenRestriction as R
import SevenColumnsTest as Test
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
private module Cup = JamesCupLift.At 4
Pairs = Cup.James
Quadratic : Pairs → Type₀
Quadratic p = ST.∣ R.u ∘ fst p ∣₂ ≡ ST.∣ quadratic ∘ fst encode ∣₂

private
  abstract
    along : {X Y : Type₀} (e : X ≃ Y) (f : X → coHomK 12) (g : Y → coHomK 12) →
      ST.∣ f ∘ invEq e ∣₂ ≡ ST.∣ g ∣₂ → ST.∣ f ∣₂ ≡ ST.∣ g ∘ fst e ∣₂
    along e f g p = cong ST.∣_∣₂ (funExt λ x → cong f (sym (retEq e x)))
      ∙ cong (ST.map (_∘ fst e)) p

    pulls : (h : Pairs) → Cup.Agreement encode R.u h → Quadratic h
    pulls h p = along encode (R.u ∘ fst h) quadratic
      (Test.two (R.u ∘ fst h ∘ invEq encode) quadratic
        (λ x y → snd p x y ∙ sym (two x y)))

abstract
  pairs : T.∥ Σ[ h ∈ Pairs ] Quadratic h ∥₁
  pairs = T.map (λ { (h , p) → h , pulls h p }) (Cup.extension encode R.one R.u R.letter)
