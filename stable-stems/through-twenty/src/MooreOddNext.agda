{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreOddNext where

-- For odd incidence the first group above the bottom of the
-- Moore space vanishes. The two inputs are πₙ(Sⁿ) ≅ ℤ and 2η = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; snotz)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (pos; isIntegralℤ; injPos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import ThreeByThree using (send; Period)
import MooreCyclic
open IsGroupHom

private
  module Free (m k : ℕ) where
    G = π'Gr m (S₊∙ (suc m))
    e = πₙ'Sⁿ≅ℤ m
    f = GroupIso→GroupHom e
    abstract
      cancel : (x : fst G) → Period (suc k) G x → x ≡ 1π' _
      cancel x t = isoFunInjective (fst e) x (1π' _)
        (isIntegralℤ (pos (suc k)) (fst f x)
          (ℤ·≡· (pos (suc k)) (fst f x) ∙ send {n = suc k} f x t)
          (λ z → snotz (injPos z)) ∙ sym (pres1 (snd f)))

module At (m k : ℕ) (r : 2 + m + 1 ≤ (2 + m + suc m)) (s : 3 + m + 1 ≤ (2 + m + suc m))
  (u : 1 ≤ ((m + suc m) ∸ m)) (v : 1 ≤ ((m + suc m) ∸ suc m))
  (odd : Inverse 2 (suc k)) where
  module M = MooreCyclic.Model.At m (suc k) m r s u v
  open M using (F; G; H; b)

  abstract
    zero : ((x : fst F) → Period 2 F x) → (x : fst G) → x ≡ 1π' _
    zero two x = sym (GroupStr.·IdR (snd G) x) ∙ T.rec (S.squash₂ _ _)
      (λ { (w , t) → sym t ∙ sym (cong (fst b) (snd odd F w (two w)))
        ∙ homPresℤ· b (pos (suc k) ℤ[ F ]· w) (pos (fst odd))
        ∙ cong (pos (fst odd) ℤ[ G ]·_) (M.kill w) ∙ rUnitℤ· G (pos (fst odd)) })
      (M.B.lift-bottom 1 (λ y a → GroupStr.·IdR (snd H) y ∙
        Free.cancel (suc m) k y (M.high y a)) x)
