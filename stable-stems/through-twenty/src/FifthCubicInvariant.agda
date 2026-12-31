{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicInvariant where

-- The external product on S⁴ × S⁴ × S⁴ has coefficient +1 on the
-- third divided power. This fixes the integral sign of the James map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import FourthWordPower using (cubic)
open import FiveClasses using (encode)
import EvenWordSquare
open EvenWordSquare.Four using (S; W; u; quadratic; linear)
open import FourTripleTest using (three)
import CubicSmash as Smash
import OrderedJamesTriples
import SevenRestriction as Target

private
  open Smash using (X; Y; Triple)
  abstract
    one : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 8
    one z = rUnitₖ 8 _ ∙ ⌣ₖ-0ₖ 4 4 (u z)

    two : (y z : S) → quadratic (y J.∷ z J.∷ J.[]) ≡ u y ⌣ₖ u z
    two y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (rUnitₖ 4 (u z))) (one z) ∙ rUnitₖ 8 _

    vanish : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 12
    vanish y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (one z) ∙ ⌣ₖ-0ₖ 4 8 (u y))
      (rUnitₖ 12 _ ∙ ⌣ₖ-0ₖ 4 8 (u z)) ∙ rUnitₖ 12 _

    evaluate : (x y z : S) → cubic (x J.∷ y J.∷ z J.∷ J.[]) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))
    evaluate x y z = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z)) (vanish y z) ∙ rUnitₖ 12 _

James = Ω (S₊∙ 5) →∙ Ω (S₊∙ 13)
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

import OrderedJamesPairs
import FiveVanishNine as Fourth
import FourTripleTest
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Foundations.Equiv using (fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.HITs.SmashProduct using (_⋀∙_; _⋀→∙_; SmashAdjIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.RingStructure.CupProduct using (⌣ₖ∙∙; _⌣ₖ_)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; along-equiv; sphere)

private
  atom : X →∙ coHomK-ptd 4
  atom = u , refl

  pair : (X ⋀∙ X) →∙ coHomK-ptd 8
  pair = Iso.inv SmashAdjIso (⌣ₖ∙∙ 4 4) ∘∙ (atom ⋀→∙ atom)

  module Orientation {D : Pointed₀} (d : ℕ) (e : Iso (typ D) (S₊ (2 + d)))
    (z : D →∙ coHomK-ptd (2 + d)) (u : typ (Ω (S₊∙ (3 + d))) → coHomK (2 + d))
    (rule : (x : S₊ (2 + d)) → u (toSusp (S₊∙ (2 + d)) x) ≡ Tr.∣ x ∣ₕ) where
    private
      V = Ω (S₊∙ (3 + d))
      Fibre : typ D → Type₀
      Fibre w = fiber (Tr.∣_∣ₕ {A = S₊ (2 + d)} {n = 4 + d}) (fst z w)

      abstract
        dimension : Dimension ℓ-zero (2 + d) (typ D)
        dimension = along-equiv (invEquiv (isoToEquiv e)) (sphere (2 + d))
        section : T.∥ ((w : typ D) → Fibre w) ∥₁
        section = dimension Fibre (λ w → isConnectedSubtr (3 + d) 1
          (truncation-unit-connected (4 + d) (fst z w)))

      pt-t : (t : typ D → typ V) → T.∥ t (pt D) ≡ pt V ∥₁
      pt-t t = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr' (1 + d) 1
        (isConnectedPath (2 + d) (isConnectedPath (3 + d) (sphereConnected (3 + d)) _ _) _ _)))

    abstract
      orientation : T.∥ Σ[ h ∈ D →∙ V ] ((w : typ D) → u (fst h w) ≡ fst z w) ∥₁
      orientation = T.rec T.squash₁ (λ v → let t = λ w → toSusp (S₊∙ (2 + d)) (fst (v w))
        in T.map (λ p → (t , p) , (λ w → rule _ ∙ snd (v w))) (pt-t t)) section

  module Two = Orientation 6 (SphereSmashIso 4 4) pair Fourth.u Fourth.letter

Pairs = Ω (S₊∙ 5) →∙ Ω (S₊∙ 9)
Normalized : Pairs → Type₀
Normalized h = ST.∣ Fourth.u ∘ fst h ∣₂ ≡ ST.∣ quadratic ∘ fst encode ∣₂

private
  module Pair (h : (X ⋀∙ X) →∙ Ω (S₊∙ 9))
    (p : (x y : S) → Fourth.u (fst h (P.inr (x , y))) ≡ (u x ⌣ₖ u y)) where
    module V = OrderedJamesPairs.Pairs X (S₊∙ 9) (λ x y → fst h (P.inr (x , y)))
      (λ x → cong (fst h) (sym (P.push (P.inl x))) ∙ snd h)
      (λ y → cong (fst h) (sym (P.push (P.inr y))) ∙ snd h)

    f : Pairs
    f = V.all-pairs ∘ fst encode , refl

    abstract
      witness : Normalized f
      witness = cong (ST.map (_∘ fst encode)) (FourTripleTest.two (Fourth.u ∘ V.all-pairs) quadratic
        (λ x y → cong Fourth.u (V.two-law x y) ∙ p x y ∙ sym (two x y)))

abstract
  pairs : T.∥ Σ[ h ∈ Pairs ] Normalized h ∥₁
  pairs = T.map (λ { (h , p) → let b = λ x y → p (P.inr (x , y))
    in Pair.f h b , Pair.witness h b }) Two.orientation
