{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveJoint where

-- The only possible common kernel is the central involution of
-- W₁₂(15σ). It does lie in the common kernel by the η test.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)

private module CyclicKernelMidpoint where
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import ChosenCharts using (C)
  import CyclicInvolutionLine
  open IsGroupHom

  module Bit = CyclicInvolutionLine.At {C 16} +ₘ-comm 15 8 idGroupEquiv refl using (cases; involution)

  module At {G B Z F : Group₀} (E : GroupHom G B) (H : GroupHom G Z)
      (Q : GroupHom F G) (f : GroupHom (C 16) F) (z : fst F)
      (line : fst f fone ≡ pos 15 ℤ[ F ]· z)
      (let P = compGroupHom f Q)
      (mono : isInjective P)
      (image : (x : fst G) → isInKer E x → Period 2 G x → isInIm P x)
      (killed : Period 120 Z (fst H (fst Q z))) where
    private
      module A = GroupStr (snd G)
    m = fst P Bit.involution
    abstract
      zero : isInKer H m
      zero = homPresℤ· (compGroupHom P H) fone (pos 8)
        ∙ cong (pos 8 ℤ[ Z ]·_) (cong (fst (compGroupHom Q H)) line
          ∙ homPresℤ· (compGroupHom Q H) z (pos 15))
        ∙ sym (multiply Z (fst H (fst Q z)) 8 15) ∙ killed

      cases : (x : fst G) → isInKer E x → Period 2 G x → T.∥ (x ≡ A.1g) ⊎ (x ≡ m) ∥₁
      cases x p q = T.map (λ { (i , t) → from i t }) (image x p q)
        where
        from : (i : fst (C 16)) → fst P i ≡ x → (x ≡ A.1g) ⊎ (x ≡ m)
        from i t with Bit.cases (i , mono _
          (homPresℤ· P i (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) t ∙ q))
        ... | inl a = inl (sym t ∙ cong (fst P) (cong fst a) ∙ pres1 (snd P))
        ... | inr a = inr (sym t ∙ cong (fst P) (cong fst a))

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ChosenCharts using () renaming (C to Cyclic)
open import StemSeven.TorsionTransfer using (two)
open import StableStems.Range using (module Stem)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import EighteenTwelveDouble
open import EighteenTwelveEta using (even-at-kernel)
open import EighteenBinaryBounds using (module Twelve; module Seventh; c)
open import EighteenOrders using (twelve-mono)
open import EighteenAttachingOrders using (P₁₂)
import CyclicHopfPeriod

open IsGroupHom

P = Twelve.Current.attaching
private
  module Test = CyclicHopfPeriod.At 239 (seventh-stem 14) (seventh-stem 12)
    (c 12) (π'-comm 26 {A = S₊∙ 21}) P E₁₂ H₁₂
    (Twelve.Current.preimage (4 , refl) (3 , refl))
private

  abstract
    hit : T.∥ Σ[ k ∈ ℤ ] k ℤ[ J.Z ]· fst H₁₂ (fst P Test.A.generator)
        ≡ pos 2 ℤ[ J.Z ]· C.generator ∥₁
    hit = T.map (λ { (k , p) → k , cong (k ℤ[ J.Z ]·_)
      (cong (fst H₁₂) (cong (fst P) (seventh-stem-at-one 14))) ∙ p }) twice

  module Bound = Test.Given hit using (joint)

open Bound public using (joint)
private
  abstract
    image : (x : fst A₁₂) → isInKer E₁₂ x → Period 2 A₁₂ x → isInIm P₁₂ x
    image x p q = Seventh.At.binary (two 7) (π'-comm 28 {A = S₊∙ 23}) P 1 x q
      (Twelve.Current.preimage (4 , refl) (3 , refl) x p)

  module M = CyclicKernelMidpoint.At E₁₂ H₁₂ P Seventh.line Test.A.generator
    (GroupStr.·IdR (snd (Stem.G 7 14)) Seventh.g) twelve-mono image
    (even-at-kernel (fst P Test.A.generator) (Twelve.Current.killed Test.A.generator))
    using (cases; m; zero)

open M public using (m; zero; cases)
