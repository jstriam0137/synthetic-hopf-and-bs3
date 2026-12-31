{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HopfScalar where

-- On suspensions, applying H after w acts by the degree of H(w).
-- One nonzero involution killed by w determines this composite
-- on all suspended involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
import StemSeven.EtaPre as Pre
import LoopHopf
import InvolutionScalar
open ST using (∣_∣₂)
open IsGroupHom

module At (X : Pointed₀) (n : ℕ) (w : S₊∙ (suc (suc n)) →∙ Susp∙ (typ X)) where
  module L = LoopHopf.Between X (S₊∙ (suc n))
  private
    Y = S₊∙ (suc (suc n))
    I₀ = π'Gr (suc n) Y
    e = degree-basis (suc n)
  module With (h : L.James) where
    z = invEq (fst e) (fst (L.H h n) ∣ w ∣₂)
    private
      abstract
        coordinate : z ℤ[ I₀ ]· ∣ idfun∙ Y ∣₂ ≡ fst (L.H h n) ∣ w ∣₂
        coordinate = cong (z ℤ[ I₀ ]·_) (sym (degree-basis-at-one (suc n)))
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (pos 1) z)
          ∙ cong (fst (fst e)) (rUnitℤ·ℤ z) ∙ secEq (fst e) _

    module Degree (m : ℕ) where
      E = suspMapπ'Hom {A = S₊∙ (suc n)} m
      H = L.H h m
      P = π'∘∙Hom (suc m) w
      D = π'Gr (suc m) Y

      private
        abstract
          suspended : (x : π' (suc m) (S₊∙ (suc n))) →
            fst H (fst P (fst E x)) ≡ z ℤ[ D ]· fst E x
          suspended = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            let g = Pre.With.At.by u Y in
            L.Right.natural m n u h ∣ w ∣₂ ∙ cong (fst g) (sym coordinate)
              ∙ homPresℤ· g ∣ idfun∙ Y ∣₂ z
              ∙ cong (z ℤ[ D ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap m u)))
      abstract
        scalar : (v : fst D) → isInIm E v → fst H (fst P v) ≡ z ℤ[ D ]· v
        scalar v = T.rec (ST.squash₂ _ _) λ { (u , t) →
          cong (λ x → fst H (fst P x)) (sym t) ∙ suspended u ∙ cong (z ℤ[ D ]·_) t }

    module Test (m : ℕ) (x : fst (Degree.D m)) (p : isInIm (Degree.E m) x)
      (nz : ¬ (x ≡ 1π' _)) (t : pos 2 ℤ[ Degree.D m ]· x ≡ 1π' _)
      (k : isInKer (Degree.P m) x) where
      abstract
        zero : (r : ℕ) (y : fst (Degree.D r)) → isInIm (Degree.E r) y →
          pos 2 ℤ[ Degree.D r ]· y ≡ 1π' _ → isInKer (Degree.H r) (fst (Degree.P r) y)
        zero r y q u = Degree.scalar r y q ∙
          InvolutionScalar.At.With.transfer {Degree.D m} {Degree.D r} x y nz t u z
          (sym (Degree.scalar m x p) ∙ cong (fst (Degree.H m)) k ∙ pres1 (snd (Degree.H m)))
