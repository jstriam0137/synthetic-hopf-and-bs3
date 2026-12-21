{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthFiniteJames where

-- The fourth word has no spherical image in degree sixteen. The
-- mixed term in the third attachment contributes at most an η.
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
import ThirdConeKernel as K
import CharacteristicCone

X = Ω (S₊∙ 5)
read = π'∘∙Hom 15 J.read-word
third = π'∘∙Hom 15 F.read-three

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

  module Ex = FibreConeExcision.Attachment 15 2 15 refl connected F.read-three F.read-three-connected
  module Q = WordSixteen.Quotient (fst F.read-three) F.read-three-connected third-dimension
  module C = CharacteristicCone.Across 12 (fst N.include) stage (pt F.three)
    (isConnectedSubtr 2 1 connected) (fst E.pointed-cover) E.pointed-cover-connected

  realize : K.R.C →∙ X
  realize = (λ z → fst F.read-three (C.fold z)) , snd F.read-three
  post = π'∘∙Hom 15 realize
  δ = K.L.B→fib 14

  abstract
    collapse : (x : π' 16 X) → isInIm third x
    collapse x = T.rec T.squash₁ (λ h → Ex.kernel x
      (Q.With.detect h _ (Q.With.bottom h Ex.j refl x))) Q.exists

    section : (x : π' 16 F.three) → isInIm post (fst third x)
    section = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.rec T.squash₁ (λ { (s , _) → T.map
        (λ q → ST.∣ (λ z → fst (s (fst f z))) , q ∣₂ , cong ST.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z → cong (fst F.read-three) (snd (s (fst f z))))))
        (Dim.inhabited (isConnectedPath 1 cone (fst (s (fst f (pt (S₊∙ 16))))) (pt K.R.C))) })
        (C.Split.extend refl dim-two third-dimension)

    agrees : (v : π' 16 J.stage) → fst post (fst (K.L.A→B 15) v) ≡ fst read v
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → cong (λ g → fst g (fst u x)) N.read-agrees))

    onto : isSurjective post
    onto x = T.rec T.squash₁ (λ { (y , p) → subst (isInIm post) p (section y) }) (collapse x)

abstract
  doubled : (x : π' 16 X) → isInIm read (pos 2 ℤ[ π'Gr 15 X ]· x)
  doubled x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (z , e) → z , sym (agrees z)
    ∙ cong (fst post) e ∙ homPresℤ· post y (pos 2) ∙ cong (pos 2 ℤ[ π'Gr 15 X ]·_) p })
    (K.L.Ker-B→fib⊂Im-A→B 14 _ (homPresℤ· δ y (pos 2) ∙ K.two _)) }) (onto x)

dim-three : Dimension 12 (typ F.three)
dim-three = third-dimension

-- The characteristic cone admits a retraction relative to the second
-- stage. Only its restriction to that stage is needed for kernels.
abstract
  retract : T.∥ Σ[ r ∈ (typ F.three → typ K.R.C) ]
    ((x : typ J.stage) → r (fst N.include x) ≡ fst K.incl x) ∥₁
  retract = T.map (λ { (s , a) → (λ y → fst (s y)) , λ x → cong fst (a x) })
    (C.Split.extend refl dim-two third-dimension)
