{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenFiniteJames where

-- A fourth multiple on ΩS⁵ comes from J₂(S⁴) in degree 17.
-- The two factors of two come respectively from the fourth
-- word of the James filtration and the mixed third-cell term.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesDimension using
  (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesBoundary as B
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import StemSeven.JamesCover as E
import WordSixteen
import FibreConeExcision
import TwelfthThirdCone as K
import FourthGap
open import StemThree.TwoPrimaryReadout using (multiply)
import CharacteristicCone

X = Ω (S₊∙ 5)
read = π'∘∙Hom 16 J.read-word
third = π'∘∙Hom 16 F.read-three

private
  open Dim using (weaken)

  product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
  product R c = T.map (λ f z → f (fst z) (snd z))
    (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
      (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

  abstract
    third-dimension : Dimension 12 (typ F.three)
    third-dimension = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
      (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
        (weaken (weaken (weaken (weaken dim-stage₂)))))

    dim-two : Dimension 11 (typ J.stage)
    dim-two = Dim.along-equiv (invEquiv B.Two.C≃J₂)
      (weaken (weaken (weaken dim-stage₂)))

    connected : isConnected 3 (typ F.three)
    connected = connectedFunPresConnected 3
      (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 3 13 _ F.read-three-connected)

    stage : isConnectedFun 12 (fst N.include)
    stage = isConnectedComp _ _ 12 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
      (isEquiv→isConnected _ (snd B.Two.C≃J₂) 12)

    cone : isConnected 2 (typ K.R.C)
    cone = isConnectedFun→isConnected 2 (isConnectedFunCancel (fst K.incl) (λ _ → tt) 1
      (inrConnected 1 (λ _ → tt) (fst B.third-attaching)
        (isConnected→isConnectedFun 1 (isConnectedSubtr 1 11 (sphereConnected 11))))
      (isConnected→isConnectedFun 2 (connectedFunPresConnected 2
        (isConnectedSubtr 2 1 connected) (isConnectedFunSubtr 2 10 _ stage))))

  module C = CharacteristicCone.Across 12 (fst N.include) stage (pt F.three)
    (isConnectedSubtr 2 1 connected) (fst E.pointed-cover) E.pointed-cover-connected

  realize : K.R.C →∙ X
  realize = (λ z → fst F.read-three (C.fold z)) , snd F.read-three
  post = π'∘∙Hom 16 realize
  δ = K.L.B→fib 15

  abstract
    section : (x : π' 17 F.three) → isInIm post (fst third x)
    section = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.rec T.squash₁ (λ { (s , _) → T.map
        (λ q → ST.∣ (λ z → fst (s (fst f z))) , q ∣₂ , cong ST.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z → cong (fst F.read-three) (snd (s (fst f z))))))
        (Dim.inhabited (isConnectedPath 1 cone (fst (s (fst f (pt (S₊∙ 17))))) (pt K.R.C))) })
        (C.Split.extend refl dim-two third-dimension)

    agrees : (v : π' 17 J.stage) → fst post (fst (K.L.A→B 16) v) ≡ fst read v
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → cong (λ g → fst g (fst u x)) N.read-agrees))


    doubled : (x : π' 17 X) → isInIm post (pos 2 ℤ[ π'Gr 16 X ]· x)
    doubled x = T.rec T.squash₁ (λ { (v , t) → subst (isInIm post) t (section v) })
      (FourthGap.doubled x)

abstract
  four : (x : π' 17 X) → isInIm read (pos 4 ℤ[ π'Gr 16 X ]· x)
  four x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (z , e) → z , sym (agrees z)
    ∙ cong (fst post) e ∙ homPresℤ· post y (pos 2) ∙ cong (pos 2 ℤ[ π'Gr 16 X ]·_) p
    ∙ sym (multiply (π'Gr 16 X) x 2 2) })
    (K.L.Ker-B→fib⊂Im-A→B 15 _ (homPresℤ· δ y (pos 2) ∙ K.two _)) }) (doubled x)
