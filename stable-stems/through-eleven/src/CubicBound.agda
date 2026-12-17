{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicBound where

private
  module CubicNormalized where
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

-- Adjunction transports the integral bound back to π₁₆(S⁵).
-- At every odd prime, only the bottom stage contributes to this
-- kernel. We need no identification of the chosen cubic invariant
-- with any other realization of the same cohomology class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SevenFibreHopf using (module Adj)
open import CubicColumn using (Map; Agreement)
open import CubicRelative using (module Relative)
open import ElevenCubic using (A; D; bottom)
open IsGroupHom using (pres1)

private
  module U = Adj (S₊∙ 4) 14
  module V = Adj (S₊∙ 12) 14

  module At (h : Map) (p : Agreement h) where
    H : GroupHom A D
    H = compGroupHom U.down (compGroupHom (π'∘∙Hom 14 h) V.up)
    abstract
      bound : (x : fst A) → isInKer H x → isInIm bottom (pos 4 ℤ[ A ]· x)
      bound x k = T.map (λ { (v , t) → v , cong (fst U.up) t
        ∙ homPresℤ· U.up (fst U.down x) (pos 4)
        ∙ cong (pos 4 ℤ[ A ]·_) (Iso.sec (fst U.adj) x) })
        (Relative.bound h p (fst U.down x)
          (isoFunInjective (fst V.adj) _ _ (k ∙ sym (pres1 (snd V.up)))))

abstract
  upper : T.∥ Σ[ h ∈ GroupHom A D ]
    ((x : fst A) → isInKer h x → isInIm bottom (pos 4 ℤ[ A ]· x)) ∥₁
  upper = T.map (λ { (h , p) → At.H h p , At.bound h p }) CubicNormalized.exists
