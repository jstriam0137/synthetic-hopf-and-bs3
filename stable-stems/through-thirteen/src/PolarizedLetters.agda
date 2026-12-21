{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PolarizedLetters where

-- The two outside degrees isolate the three-primary parts. Any
-- equivalence of the middle sphere preserves primitivity of the
-- second class, even before its orientation has been computed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (congSuspEquiv; suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; setTruncIso)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.JamesJoin using (up)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.HopfPrimary using (ν; module Three; module Seven)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import SuspensionComposition using (module Along)
open import SuspendedClasses using (normalize)
open import ThreeByThree using (Period)
import CayleyDicksonPointedProjection as Q
import PolarizedProjection as P
import MarkedNullHopf as Mark
import BetaOne as Alpha

first : S₊∙ 21 →∙ S₊∙ 18
first = Along.ordinary 6 3 14 Q.projection-pointed

A : S₊∙ 21 →∙ S₊∙ 18
A = degree 17 16 ∘∙ first

private
  abstract
    quaternion : (k : ℕ) →
      ∣ Along.ordinary 6 3 (suc k) Q.projection-pointed ∣₂ ≡ ∣ ν k ∣₂
    quaternion zero = cong ∣_∣₂ (normalize 6 Q.projection-pointed)
    quaternion (suc k) = cong ∣_∣₂
      (normalize (Three.index k) (Along.ordinary 6 3 (suc k) Q.projection-pointed))
      ∙ cong (fst (fst (Three.step k))) (quaternion k)

    octonion : (k : ℕ) → Σ[ e ∈ GroupEquiv (ℤGroup/ 240) (Seven.G k) ]
      (fst (fst e) (1 , tt) ≡ ∣ Along.ordinary 14 7 (suc k) P.projection ∣₂)
    octonion zero = fst Mark.PrimitiveMark.at-nine ,
      snd Mark.PrimitiveMark.at-nine ∙ cong ∣_∣₂ (sym (normalize 14 P.projection))
    octonion (suc k) = compGroupEquiv (fst (octonion k)) (Seven.step k) ,
      cong (fst (fst (Seven.step k))) (snd (octonion k)) ∙ cong ∣_∣₂
        (sym (normalize (Seven.index k) (Along.ordinary 14 7 (suc k) P.projection)))

    suspension : {X Y : Type₀} (n : ℕ) (e : X ≃ Y) → isEquiv (up n (fst e))
    suspension zero e = snd e
    suspension (suc n) e = snd (congSuspEquiv (up n (fst e) , suspension n e))

abstract
  marked : ∣ A ∣₂ ≡ ∣ Alpha.α₁ 13 ∣₂
  marked = cong (fst (π'∘∙Hom 20 (degree 17 16))) (quaternion 13)
    ∙ target-degree (ν 12) 16 ∙ sym (Alpha.α₁-class 13)

  three : Period 3 (Three.G 13) ∣ A ∣₂
  three = cong (pos 3 ℤ[ Three.G 13 ]·_) marked ∙ Alpha.three 13

  nonzero : ¬ (∣ A ∣₂ ≡ 1π' 21)
  nonzero p = Alpha.nonzero 13 (sym marked ∙ p)

module At (d : S₊ 12 ≃ S₊ 12) where
  change : S₊∙ 21 →∙ S₊∙ 21
  change = suspFun∙ (up 8 (fst d))

  second : S₊∙ 28 →∙ S₊∙ 21
  second = change ∘∙ Along.ordinary 14 7 13 P.projection

  B : S₊∙ 28 →∙ S₊∙ 21
  B = second ∘∙ degree 27 80

  private
    G = Seven.G 12
    post : GroupEquiv G G
    post = isoToEquiv (setTruncIso (pre∘∙equiv {A = S₊∙ 28} {B = S₊∙ 21} {C = S₊∙ 21}
      ((fst change , suspension 9 d) , refl))) , snd (π'∘∙Hom 27 change)

  chart : GroupEquiv (ℤGroup/ 240) G
  chart = compGroupEquiv (fst (octonion 12)) post

  private module C = Chart 239 G chart

  abstract
    at-one : C.generator ≡ ∣ second ∣₂
    at-one = cong (fst (fst post)) (snd (octonion 12))

    coordinate : ∣ B ∣₂ ≡ pos 80 ℤ[ G ]· C.generator
    coordinate = source-degree 27 80 second ∙ cong (pos 80 ℤ[ G ]·_) (sym at-one)

    killed : Period 3 G ∣ B ∣₂
    killed = cong (pos 3 ℤ[ G ]·_) coordinate ∙ sym (multiply G C.generator 3 80)
      ∙ C.period C.generator

    live : ¬ (∣ B ∣₂ ≡ 1π' 28)
    live p = snotz (C.detect 80 (sym coordinate ∙ p))
