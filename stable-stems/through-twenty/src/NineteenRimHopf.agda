{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenRimHopf where

-- H₁₄ descends to S¹⁷. The only possible ambiguity is W₁₄ν².
-- Its first ν gives a class of period twelve. Its Hopf value is
-- therefore even in C₂₄ and dies on multiplication by the second ν.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_) renaming (zero to z)
import IndexedSuspensions as I
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import WhiteheadReadout using (module TwoCases)
open import LowProducts using (module StableRight; ν; ν·ν; module νν)
open import ThreeByThree using (send)
open import NineteenMiddleColumns
import SixteenRimDouble as O
import SixteenRimColumn
import FifteenUpperClosed
import JamesInvariant
import JamesDifferential
import JamesSuspension
open ST using (∣_∣₂)
open IsGroupHom

private
  module X = JamesSuspension.Next 12 30 using (module J)
  module Y = JamesInvariant.With 11 26 (8 , refl) (7 , refl) (ν 22) (5 , refl) (4 , refl)
    using (natural)
  module Z = TwoCases (sixth-stem 19) using (cases; one)
  p = Fourteen.Current.attaching
  q = StableRight.precompose 3 23 (ν 23) (S₊∙ 25)

  abstract
    even : isInKer q (fst O.H₁₄ O.wν)
    even =
      let v , t = O.C.divide 11 2 refl (fst O.H₁₄ O.wν) (send {n = 12} O.H₁₄ O.wν
            (SixteenRimColumn.At.period FifteenUpperClosed.mono))
      in cong (fst q) (sym t) ∙ homPresℤ· q v (pos 2)
        ∙ Chart.period 1 _ (sixth-stem 17) _

    left : (k : ℕ) → I.Maps.pack (k + 10) (suc (k + 6)) (νν.left k)
      ≡ I.Maps.pack (suc ((k + 3) + 6)) (suc ((k + 3) + 3)) (ν (k + 3))
    left z = refl
    left (suc k) = cong I.Maps.step (left k)

    right : (k : ℕ) → I.Maps.pack (suc (k + 12)) (k + 10) (νν.right k)
      ≡ I.Maps.pack (suc ((k + 6) + 6)) (suc ((k + 6) + 3)) (ν (k + 6))
    right z = refl
    right (suc k) = cong I.Maps.step (right k)

    zero : isInKer H₁₄ (fst p Z.one)
    zero = cong (fst H₁₄) (cong (fst p) (sixth-stem-at-one 19 ∙ sym (ν·ν 19)
        ∙ cong ∣_∣₂ (cong₂ _∘∙_ (I.Maps.unpack 29 26 (νν.left 19) (ν 22) (left 19))
          (I.Maps.unpack 32 29 (νν.right 19) (ν 25) (right 19))))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc X.J.W.w (ν 22) (ν 25))))
      ∙ Y.natural O.wν ∙ even

    same : (x : fst A₁₄) → isInKer E₁₄ x → isInKer H₁₄ x
    same x t = T.rec (ST.squash₂ _ _) (λ { (v , e) → cong (fst H₁₄) (sym e) ∙ Sum.rec
      (λ a → cong (fst H₁₄) (cong (fst p) a ∙ pres1 (snd p)) ∙ pres1 (snd H₁₄))
      (λ a → cong (fst H₁₄) (cong (fst p) a) ∙ zero) (Z.cases v) })
      (Fourteen.Current.preimage (7 , refl) (6 , refl) x t)

private module D = JamesDifferential.Along.Onto E₁₄ H₁₄ same fourteen
rise = compGroupHom E₁₄ (GroupEquiv→GroupHom pair)
parity = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv pair)) D.hom
from-thirteen = compGroupHom E₁₃ rise

abstract
  triangle : (x : fst A₁₄) → fst parity (fst rise x) ≡ fst H₁₄ x
  triangle x = cong (fst D.hom) (retEq (fst pair) (fst E₁₄ x)) ∙ D.triangle x

  onto : isSurjective parity
  onto y = T.map (λ { (x , t) → fst rise x , triangle x ∙ t }) (hopf y)

  earlier : (x : fst A₁₃) → isInKer parity (fst from-thirteen x)
  earlier x = triangle (fst E₁₃ x) ∙ Thirteen.suspends x
