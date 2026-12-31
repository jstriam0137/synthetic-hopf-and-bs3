{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EpsilonPreimage where

-- Slide the first ν in ⟨η,2,ν²⟩ to obtain ⟨η,2ν,ν⟩.
-- In a sufficiently connected approximation to S²¹, both translation
-- terms disappear after testing in the cone of η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import SuspensionComposition using (iterate; raise)
open import ReadSuspensions using (on-map)
open import LowProducts using (η; ν)
open import EpsilonLine
import ConeMarked as M
import EpsilonTriple as Triple
import EighthStem as Eight
import StableTodaLift
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaCoset
import TodaLifting
open ST using (∣_∣₂)
open IsGroupHom

d = degree 21 2
v = ν 17
h = ν 20
ν² = v ∘∙ h
middle = raise 13 10 11 Triple.g

private
  module Origin = StableTodaLift.Raise M.η₁₀ Triple.g Triple.h
  module Z = GroupStr (snd D)
  abstract
    twice : ∣ d ∘∙ v ∣₂ ≡ ∣ middle ∣₂
    twice = target-degree (ν 16) 2 ∙ sym (sym (on-map 13 10 11 Triple.g)
      ∙ cong (fst (iterate 13 10 11)) Triple.twice
      ∙ homPresℤ· (iterate 13 10 11) ∣ M.ν₁₁ ∣₂ (pos 2))

module Rim {Y : Pointed₀} (r : S₊∙ 21 →∙ Y) (e : GroupEquiv D (π'Gr 28 Y))
  (agrees : (x : fst D) → fst (π'∘∙Hom 28 r) x ≡ fst (fst e) x)
  (small : isContr (fst (π'Gr 25 Y))) where
  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) test
  private
    module A = TodaCoset.For (r ∘∙ η 18) middle h
    module Push = Natural.Post r (η 18) middle h
    module Slide = TodaLifting.Right (r ∘∙ η 18) d v h
    module Q = GroupStr (snd C)

    abstract
      value : (x : fst D) → fst read (fst (π'∘∙Hom 28 r) x) ≡ fst test x
      value x = cong (fst test) (cong (invEq (fst e)) (agrees x) ∙ retEq (fst e) x)

      left-zero : (x : fst A.L) → isInKer read (fst A.pre x)
      left-zero x = cong (fst read) (cong (fst A.pre) (isContr→isProp small x (1π' 26))
        ∙ pres1 (snd A.pre)) ∙ pres1 (snd read)

      right-zero : (y : fst R) → isInKer read (fst A.post y)
      right-zero = ST.elim (λ x → isProp→isSet (Q.is-set (fst read (fst A.post x)) Q.1g)) λ u →
        cong (fst read) (cong ∣_∣₂ (∘∙-assoc r (η 18) u))
          ∙ value (fst by-η ∣ u ∣₂) ∙ kills ∣ u ∣₂

    module Result = A.Read read left-zero right-zero

    abstract
      detects : (x : fst A.G) → A.B.K.Member x → ¬ isInKer read x
      detects x p z = T.rec isProp⊥ (λ { (a , t) → Triple.detected a t
        (sym (pull a)
          ∙ sym (GroupTheory.invInv C (fst test (fst (fst up) a)))
          ∙ cong Q.inv (sym (presinv (snd test) (fst (fst up) a))
            ∙ sym (value (Z.inv (fst (fst up) a)))
            ∙ Result.independent (_ , Push.member _ (Origin.odd 5 a t)) (x , p) ∙ z)
          ∙ GroupTheory.inv1g C) }) Triple.exists

      convert : (x : fst A.G) → Slide.Source.Member x → A.B.K.Member x
      convert x p = T.rec T.squash₁ (λ q → subst (λ u → Toda.Bracket.Member (r ∘∙ η 18) u h x)
        q (Slide.member x p)) (Iso.fun ST.PathIdTrunc₀Iso twice)

  module Lifted {X : Pointed₀} (b : X →∙ Y) (f : S₊∙ 22 →∙ X)
    (lift : ∣ b ∘∙ f ∣₂ ≡ ∣ r ∘∙ η 18 ∣₂) where
    private module Act = Natural.Post b f d ν²
    module Change = Variation.SameLeftClass (b ∘∙ f) (r ∘∙ η 18) d ν²
    abstract
      detected : (x : Act.Source.Classes) → Act.Source.Member x →
        ¬ isInKer read (fst (π'∘∙Hom 28 b) x)
      detected x p = detects _ (convert _ (Change.member lift _ (Act.member x p)))
