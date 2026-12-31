{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackArithmetic where

-- Combining and cancelling marked summands.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (add)
open import AdamsTerms using (H)
open IsGroupHom
import EMTrackMark as Marks
import EMTrackReindex
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ)
import EMTrackTransport

open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)

module On (k : ℕ) (X : Pointed₀) (ψ : AbGroupHom (H X (suc k)) Scalars) where
  module A = Marks.Over k X
  module M = A.AtTest ψ
  module R = EMTrackReindex.On.AtMark k X ψ
  open A using (U; plus)
  n = 2 + k
  abstract
    drop-left : {a b c : U} → M.Null a → M.Mark b c → M.Mark (plus a b) c
    drop-left m l = M.connect (M.sum m l) (M.fixed λ _ → lUnitₖ n _)
    drop-right : {a b c : U} → M.Mark a b → M.Null c → M.Mark (plus a c) b
    drop-right m l = M.connect (M.sum m l) (M.fixed λ _ → rUnitₖ n _)

    cancel : {a b c : U} → M.Mark a c → M.Mark b c → M.Null (plus a b)
    cancel m l = M.connect (M.sum m l) (M.fixed λ _ → +ₖ≡id-ℤ/2 n _)

    equal : {a b : U} → M.Null (plus a b) → M.Mark a b
    equal {a} {b} m = M.connect
      (M.fixed λ x → sym (rUnitₖ n (a x))
        ∙ cong (add n (a x)) (sym (+ₖ≡id-ℤ/2 n (b x))) ∙ assocₖ n _ _ _)
      (drop-left m (M.fixed λ _ → refl))

    compare : {a b : U} → M.Null a → M.Null b → M.Mark a b
    compare m l = M.connect m (EMTrackTransport.On.Along.reverse k X ψ l)
