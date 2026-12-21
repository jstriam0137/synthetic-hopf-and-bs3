{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenBinaryImage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; image-postcompose)
open import ThirteenJames using (Stable)
open import ThirteenPrimary using (module Binary)
open import NuConeExact using (Cone; bottom)
open import StemSeven.JamesReading using (module M)
import ThirteenOdd
import ThirteenFive as Five
import CircleStableImage as Circle
import CircleFourth as Four
import CirclePostImage
import CirclePostBinary
import CircleJointPeriod
import JamesBinaryDescent as J
import ThirteenConePrimary as P

-- Count the actual image of the 256-fold multiples in the unknown
-- summand. In the cone, nine is a unit on the whole image from S⁴.
private
  module X = GroupStr (snd Stable)
  module B = GroupStr (snd Binary.group)
  power = Torsion.scale Stable ThirteenOdd.sc 256
  raised : fst Binary.group → fst Binary.group
  raised (x , q) = fst power x , times Stable 256 (2 ^ 15) x q
  out = fst P.binary ∘ raised

  abstract
    fourth : (x : fst Binary.group) → isInIm Four.test (out x)
    fourth (x , q) = T.map (λ { (v , t) → v , cong (fst bottom)
      (cong (fst Five.stabilize) (sym (M.InDegree.realize-bottom 16 v)) ∙ t) }) (J.stable x)

    low : ImageBound 256 (fst Four.test)
    low = image-via (fst Four.test) (fst bottom ∘ (pos 9 ℤ[ Stable ]·_) ∘ fst Circle.E)
      (λ v → let y = Four.project v
                 q = pos 57 ℤ[ Circle.G ]· y
        in T.∣ q , homPresℤ· bottom (fst Circle.E q) (pos 9)
          ∙ cong (pos 9 ℤ[ Cone ]·_) (homPresℤ· Four.low y (pos 57))
          ∙ sym (multiply Cone (fst Four.low y) 9 57)
          ∙ multiply Cone (fst Four.low y) 57 9
          ∙ snd (inverse 128 9 57 4 refl) Cone (fst Four.low y) (CircleJointPeriod.low y)
          ∙ sym (Four.compare v) ∣₁)
      (image-postcompose ((pos 9 ℤ[ Stable ]·_) ∘ fst Circle.E) (fst bottom) CirclePostImage.binary)

abstract
  multiples : ImageBound 256 raised
  multiples l u = T.map (λ { (lab , p) → lab , λ i j h →
    isInjective→isMono P.binary P.injective {raised (u i)} {raised (u j)} (p i j h) })
    (image-via out (fst Four.test) fourth low l u)

Small = Σ[ x ∈ fst Binary.group ] Period 2 Stable (fst (raised x))

abstract
  involutions : ImageBound 64 (λ (a : Small) → raised (fst a))
  involutions l u = T.map (λ { (lab , p) → lab , λ i j h →
    isInjective→isMono P.binary P.injective {raised (fst (u i))} {raised (fst (u j))} (cong fst (p i j h)) })
    (CirclePostBinary.fourth l (promote ∘ u))
    where
    promote : Small → Four.Classes
    promote (x , t) = out x , send {n = 2} bottom (fst (raised x)) t , fourth x
