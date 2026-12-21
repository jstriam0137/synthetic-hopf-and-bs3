{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeInvolutions where

-- To define the fourfold bracket we only need the involutions.
-- The bottom-cell map has odd kernel, and any involution in its
-- image has a lift killed by two: triple an arbitrary lift.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import ThreeByThree using (send; Period)
open import NuConeExact using (Cν; Nine; Cone; top; bottom; kernel; onward)
open import NuConeChoice using (include; retract)
open import NuConeSize using (module TwoCopies; count; weaken)
open import ThirteenJames using (Stable)
open import EpsilonObstruction using (Defined)
import KappaImage as K
import ConeCriterion
import ThirteenCollapse
import NineClassification as N
import BinaryExponent
open IsGroupHom

module I = Torsion Cone (π'-comm 26 {A = Cν}) 2
Involutions = I.group
NoTwo = (x : fst Stable) → Period 2 Stable x → x ≡ GroupStr.1g (snd Stable)

private
  module A = GroupStr (snd Stable)
  module X = GroupStr (snd Cone)
  module V = GroupStr (snd Nine)
  module W = GroupStr (snd I.group)

  F = ℤGroup/ 2
  bit : (x : fst F) → Period 2 F x
  bit = ℤ/2-elim {A = Period 2 F} refl refl

  abstract
    twice : (x : fst Nine) → Period 2 Nine x
    twice x = T.rec (V.is-set _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Nine ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 8)

  p : GroupHom I.group Nine
  p = (λ x → fst top (fst x)) , makeIsGroupHom (λ x y → pres· (snd top) (fst x) (fst y))

  s : GroupHom Nine I.group
  s = (λ y → fst include y , send {n = 2} include y (twice y)) ,
    makeIsGroupHom (λ x y → kerGroup≡ I.scale (pres· (snd include) x y))

  module Size = TwoCopies p s retract

  abstract
    lower : Bound 15 (fst I.group) → isInjective p
    lower b x z = T.rec (W.is-set _ _) (λ e → Size.upper e b x z) count

    sharp : isInjective p → Bound 8 (fst I.group)
    sharp m = T.rec (isPropBound 8 _) (λ e → Size.sharp e m) count

    odd-kernel : (x : fst Stable) → fst bottom x ≡ X.1g → Period 3 Stable x
    odd-kernel x p = T.rec (A.is-set _ _) (λ { (v , t) →
      cong (pos 3 ℤ[ Stable ]·_) (sym t) ∙ K.exponent v })
      (transport (ThirteenCollapse.S.exact x) p)

    transfer : NoTwo → (x : fst Stable) → Period 2 Cone (fst bottom x) → fst bottom x ≡ X.1g
    transfer no x h = sym (X.·IdR _) ∙ cong (fst bottom x X.·_) (sym h)
      ∙ sym (homPresℤ· bottom x (pos 3))
      ∙ cong (fst bottom) (no (pos 3 ℤ[ Stable ]· x)
        (BinaryExponent.commute Stable 2 3 x ∙ odd-kernel (pos 2 ℤ[ Stable ]· x)
          (homPresℤ· bottom x (pos 2) ∙ h))) ∙ pres1 (snd bottom)

    detects : NoTwo → isInjective p
    detects no x z = kerGroup≡ I.scale (T.rec (X.is-set _ _) (λ { (v , t) →
      sym t ∙ transfer no v (cong (pos 2 ℤ[ Cone ]·_) t ∙ snd x) }) (transport (kernel (fst x)) z))

abstract
  eliminate : Bound 15 (fst Involutions) → NoTwo
  eliminate b x h = sym (A.·IdR x) ∙ cong (x A.·_) (sym h)
    ∙ odd-kernel x (cong fst (lower b (fst bottom x , send {n = 2} bottom x h) (onward x)))

  sharpen : NoTwo → Bound 8 (fst Involutions)
  sharpen no = sharp (detects no)

  criterion : NoTwo ≡ Bound 8 (fst Involutions)
  criterion = hPropExt (isPropΠ λ _ → isPropΠ λ _ → A.is-set _ _) (isPropBound 8 _)
    sharpen (λ b → eliminate (weaken b))

  kappa : Bound 15 (fst Involutions) → Defined
  kappa b = transport (sym ConeCriterion.kappa)
    (cong (fst bottom) (eliminate b K.δ K.two) ∙ pres1 (snd bottom))
