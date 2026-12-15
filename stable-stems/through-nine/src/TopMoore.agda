{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TopMoore where

-- The fibre of the bottom inclusion agrees with S⁹ far enough to
-- kill the boundary of twice every class. A further factor of four
-- kills classes from the bottom sphere by precomposing with suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; secEq; invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.MooreTop using (Degree; top)
open import StemSeven.JamesBound using (eleven-nine)
open import StemSeven.JamesDescent using (module Tiny)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.MooreCone as Cone
import StemSeven.EtaPre as Pre

private
  open IsGroupHom
  A = S₊∙ 9
  abstract
    two : Exponent 2 (π'Gr 10 A)
    two x = cong (GroupStr._·_ (snd (π'Gr 10 A)) x) (GroupStr.·IdR (snd (π'Gr 10 A)) x)
      ∙ Tiny.square (π'Gr 10 A) eleven-nine x

  module At (f : A →∙ A) (deg : Degree f 4) where
    open Cone.On 8 (fst f)
    send = π'∘∙Hom 10 rim
    boundary = Q.B→fib 10
    entry = Q.A→B 11
    G = π'Gr 11 Y
    adjust : A ≃∙ X
    adjust = idEquiv _ , sym (snd f)
    i = bottom ∘∙ ≃∙map adjust
    e = fst (π'Iso 11 adjust)

    abstract
      fibre : Exponent 2 (π'Gr 10 Q.fib)
      fibre x = T.rec (ST.squash₂ _ _) (λ { (z , p) →
        cong (pos 2 ℤ[ π'Gr 10 Q.fib ]·_) (sym p)
        ∙ sym (homPresℤ· send z (pos 2)) ∙ cong (fst send) (two z) ∙ pres1 (snd send) })
        (post-surjective 10 rim (isConnectedFunSubtr 12 5 _ connected) x)

      four : (z : π' 12 A) → pos 4 ℤ[ G ]· fst (π'∘∙Hom 11 i) z ≡ 1π' 12
      four = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
        T.rec (ST.squash₂ _ _) (λ { (β , p) →
          let by = Pre.With.At.by β Y in
          cong (λ v → pos 4 ℤ[ G ]· ST.∣ i ∘∙ v ∣₂) (sym p)
          ∙ sym (homPresℤ· by ST.∣ i ∣₂ (pos 4))
          ∙ cong (fst by) (top f 4 deg ST.∣ i ∣₂) ∙ pres1 (snd by) })
          (isConnectedSuc→isSurjection {n = 0}
            (isConnectedFunSubtr 1 4 _ (isConnectedSuspMap 10 7)) a)

      bottom-four : (z : π' 12 X) → pos 4 ℤ[ G ]· fst entry z ≡ 1π' 12
      bottom-four z = cong (λ v → pos 4 ℤ[ G ]· fst entry v) (sym (secEq e z)) ∙ all (invEq e z)
        where
        all : (y : π' 12 A) → pos 4 ℤ[ G ]· fst entry (fst e y) ≡ 1π' 12
        all = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
          cong (pos 4 ℤ[ G ]·_) (cong ST.∣_∣₂ (sym (∘∙-assoc bottom (≃∙map adjust) a)))
          ∙ four ST.∣ a ∣₂

      kill : Exponent 8 G
      kill x = multiply G x 4 2 ∙ T.rec (ST.squash₂ _ _)
        (λ { (z , p) → cong (pos 4 ℤ[ G ]·_) (sym p) ∙ bottom-four z })
        (Q.Ker-B→fib⊂Im-A→B 10 (pos 2 ℤ[ G ]· x)
          (homPresℤ· boundary x (pos 2) ∙ fibre (fst boundary x)))

eight : (f : S₊∙ 9 →∙ S₊∙ 9) → Degree f 4 → Exponent 8 (π'Gr 11 (P.cofib∙ (fst f)))
eight = At.kill
