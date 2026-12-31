{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEtaLift where

-- Lift every η-product from stem seventeen with period two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import NuStarSuspension using (compare; through; early; late)
import Cubical.HITs.PropositionalTruncation as PT
import SeventeenCritical
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import SuspensionComposition using (S; iterate; raise)
open import SpectrumDescent using (outer)
open import SuspendedEtaChain using (η₃)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
import RightSuspension
import StemSeven.EtaPre as Pre

private
  module A = RightSuspension.Along 32 33 16 (raise 3 2 30 η₃) using (by; after; natural)
  module C = Chart 1 (Stem.G 1 31) (first 31) using (period)

X = π'Gr 33 (S₊∙ 17)
Y = π'Gr 34 (S₊∙ 17)
y = fst A.by
to-stable = iterate 33 16 2
f = fst (fst (Stem.stabilize 17 27))
η₆₂ = raise 3 2 59 η₃
mul = Pre.With.At.by η₆₂ (S₊∙ 46)
private
  abstract
    raised : (x : fst X) → fst (outer 32 16 29) x ≡ f (fst to-stable x)
    raised x = I.Classes.unpack 62 45 (fst (outer 32 16 29) x) (f (fst to-stable x))
      (sym (compare 32 16 29 x) ∙ split 33 16 2 27 x
        ∙ sym (I.through 17 0 27 (fst to-stable x)))

    mark : raise 33 32 29 (raise 3 2 30 η₃) ≡ η₆₂
    mark = I.Maps.unpack 62 61 (raise 33 32 29 (raise 3 2 30 η₃)) η₆₂
      (sym (I.combine 3 2 30 29 η₃))

abstract
  two : (x : fst X) → Period 2 Y (y x)
  two = T.elim (λ _ → T.isSetPathImplicit) λ g →
    send {n = 2} (π'∘∙Hom 34 g) T.∣ raise 3 2 31 η₃ ∣₂ (C.period _)

  read : (x : fst X) → fst late (fst early (y x)) ≡ fst mul (f (fst to-stable x))
  read x = sym (through (y x)) ∙ A.natural 29 x ∙ cong (fst (A.after 29)) (raised x)
    ∙ cong (λ g → fst (Pre.With.At.by g (S₊∙ 46)) (f (fst to-stable x))) mark

abstract
  lifts : (v : fst (Stem.G 17 27)) →
    PT.∥ Σ[ u ∈ fst Y ] Period 2 Y u × (fst late (fst early u) ≡ fst mul v) ∥₁
  lifts v = PT.map (λ { (x , q) → y x , two x ,
    read x ∙ cong (fst mul) (cong f q ∙ secEq (fst (Stem.stabilize 17 27)) v) })
    (SeventeenCritical.double (invEq (fst (Stem.stabilize 17 27)) v))
