{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeIntegral where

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

-- Combine the binary and odd image bounds by restricting the
-- second measurement to the kernel of the first.
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import NuConeExact using (Cν; Cone)
import ConeOddImage
import CircleFourth as Four

module Combine {A G : Group₀} (c : Comm G) (f : GroupHom A G)
  (d e l h : ℕ) (u : Inverse d e)
  (lo : ImageBound l ((pos d ℤ[ G ]·_) ∘ fst f)) (hi : ImageBound h ((pos e ℤ[ G ]·_) ∘ fst f)) where
  module N = Torsion G c d
  module V = GroupStr (snd G)
  q = compGroupHom f N.scale
  read = kernel-read f q
  scale : fst G → fst G
  scale = (pos (fst u) ℤ[ G ]·_)
  large = (pos e ℤ[ G ]·_) ∘ fst f
  P : fst G → Type₀
  P x = isInKer N.scale x × isInIm f x
  Classes = Σ (fst G) P

  abstract
    bound : ImageBound h read
    bound = image-via read (scale ∘ large)
      (λ { (v , t) → T.∣ v , snd u G (fst f v) t ∣₁ })
      (image-postcompose large scale hi)

    total : ImageBound (l · h) (fst f)
    total = extension f q {m = l} {n = h} lo bound

    kernel : Bound h Classes
    kernel n w = T.map (λ { (lab , p) → lab , λ i j t → Σ≡Prop
      (λ _ → isProp× (V.is-set _ _) T.squash₁) (p i j t) }) (small n w)
      where
      small : ImageBound h (fst {B = P})
      small = image-via (fst {B = P}) read (λ { (x , t , m) → T.map
        (λ { (v , p) → (v , cong (fst N.scale) p ∙ t) , p }) m }) bound

module Result = Combine (π'-comm 26 {A = Cν}) Four.test 9 1024 512 3
  (inverse 9 1024 4 455 refl) Four.multiples ConeOddImage.fourth

open Result public using (Classes)
abstract
  fourth : ImageBound 1536 (fst Four.test)
  fourth = Result.total

  nine : Bound 3 Classes
  nine = Result.kernel
