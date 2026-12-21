{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConePeriod where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- The 256-multiples already have period dividing nine, so the
-- remaining factor of four in the image bound is invertible.
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (imGroup; kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import StemSeven.SmallKernel using (module On)
open import NuConeExact using (Cν; Cone; bottom)
open import ThirteenJames using (Stable)
import ConeOddImage
import CircleFourth as Four
import CircleStableImage as S
import CircleOddImage as Odd

module Reduce {A G : Group₀} (c : Comm G) (f : GroupHom A G)
  (period : (v : fst A) → pos 2304 ℤ[ G ]· fst f v ≡ GroupStr.1g (snd G))
  (bound : ImageBound 3 ((pos 1024 ℤ[ G ]·_) ∘ fst f)) where
  private
    module V = GroupStr (snd G)
    q = compGroupHom f (Torsion.scale G c 256)
    big = (pos 1024 ℤ[ G ]·_) ∘ fst f
    seven : fst G → fst G
    seven = (pos 7 ℤ[ G ]·_)
  abstract
    nine : (v : fst A) → pos 9 ℤ[ G ]· fst q v ≡ V.1g
    nine v = sym (multiply G (fst f v) 9 256) ∙ period v

    small : ImageBound 3 (fst q)
    small = image-via (fst q) (seven ∘ big)
      (λ v → T.∣ v , cong seven (multiply G (fst f v) 4 256)
        ∙ snd (inverse 9 4 7 3 refl) G (fst q v) (nine v) ∣₁)
      (image-postcompose big seven bound)

  private
    H = imGroup q
    comm : Comm H
    comm x y = Σ≡Prop (λ _ → T.squash₁) (c (fst x) (fst y))
    module K = On H comm
    include : GroupHom H G
    fst include = fst
    snd include = makeIsGroupHom (λ _ _ → refl)

    read : fst (K.L.group 9) → fst G
    read z = fst (fst z)

    abstract
      size : Bound 3 (fst (K.L.group 9))
      size l u = T.map (λ { (lab , p) → lab , λ i j e → kerGroup≡ (K.L.scale 9)
        (Σ≡Prop (λ _ → T.squash₁) (p i j e)) }) (image-via read (fst q)
        (λ z → snd (fst z)) small l u)

  abstract
    shorten : (v : fst A) → pos 768 ℤ[ G ]· fst f v ≡ V.1g
    shorten v = multiply G (fst f v) 3 256 ∙ sym (homPresℤ· include x (pos 3))
      ∙ cong (fst include) (K.third size x (Σ≡Prop (λ _ → T.squash₁)
        (homPresℤ· include x (pos 9) ∙ nine v)))
      where
      x : fst H
      x = fst q v , T.∣ v , refl ∣₁

private
  abstract
    low-period : (x : fst S.G) → pos 2304 ℤ[ Cone ]· fst Four.low x ≡ 1π' 28
    low-period x = sym (homPresℤ· bottom (fst S.E x) (pos 2304))
      ∙ cong (fst bottom) (Odd.exponent x) ∙ pres1 (snd bottom)
  module L = Reduce (π'-comm 26 {A = Cν}) Four.low low-period ConeOddImage.image

abstract
  low : ImageBound 3 ((pos 256 ℤ[ Cone ]·_) ∘ fst Four.low)
  low = L.small

  fourth : ImageBound 3 ((pos 256 ℤ[ Cone ]·_) ∘ fst Four.test)
  fourth = image-via _ ((pos 256 ℤ[ Cone ]·_) ∘ fst Four.low)
    (λ x → T.∣ Four.project x , cong (pos 256 ℤ[ Cone ]·_) (sym (Four.compare x)) ∣₁) low

  exponent : (x : fst Four.G) → pos 768 ℤ[ Cone ]· fst Four.test x ≡ 1π' 28
  exponent x = cong (pos 768 ℤ[ Cone ]·_) (Four.compare x) ∙ L.shorten (Four.project x)
