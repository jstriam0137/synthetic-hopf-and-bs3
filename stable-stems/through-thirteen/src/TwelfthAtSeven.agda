{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthAtSeven where

-- The two-primary subgroup itself vanishes on S⁷, S⁸ and S⁹.
-- In particular the image of E₁₀ on the next sphere has no
-- nontrivial element of two-power order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
import TwelfthLower
import TwelfthUpper
import TwelfthTen
import TwelfthAtTwo
import TwelfthFifthKernel as Five
import TwelfthSeventhKernel as Seven
import TwelfthTransfer
open TwelfthLower.AtSix using (E₅; E₆)
open TwelfthLower.Middle using (A₇; A₈; seven; double)
open TwelfthUpper.Diagram using (A₉; A₁₀; A₁₁; E₉; E₁₀)
open IsGroupHom

NoTwoTorsion : Group₀ → Type₀
NoTwoTorsion G = (k : ℕ) (x : fst G) → Period (2 ^ k) G x → x ≡ GroupStr.1g (snd G)

private
  module M = TwelfthTransfer.At (π'-comm 15 {A = S₊∙ 5}) E₅ E₆
    TwelfthLower.AtSeven.onto Five.multiple Five.killed Seven.roots (TwelfthAtTwo.binary 6)
  abstract
    push : {G H : Group₀} → GroupEquiv G H → NoTwoTorsion G → NoTwoTorsion H
    push e a k x t = sym (secEq (fst e) x)
      ∙ cong (fst (fst e)) (a k _ (send {n = 2 ^ k} (GroupEquiv→GroupHom (invGroupEquiv e)) x t))
      ∙ pres1 (snd e)

abstract
  on-seven : NoTwoTorsion A₇
  on-seven = M.complete

  on-eight : NoTwoTorsion A₈
  on-eight = push seven on-seven

  on-nine : NoTwoTorsion A₉
  on-nine = push double on-seven

  image : (k : ℕ) (x : fst A₁₀) → Period (2 ^ k) A₁₁ (fst E₁₀ x) → isInKer E₁₀ x
  image k x t = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q
    ∙ cong (fst (compGroupHom E₉ E₁₀)) (on-nine k v (TwelfthTen.Decomposition.double-mono _
        (homPresℤ· (compGroupHom E₉ E₁₀) v (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ A₁₁ ]·_) q ∙ t)))
    ∙ pres1 (snd (compGroupHom E₉ E₁₀)) }) (TwelfthTen.EvenImage.descend x)
