{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WedgeSquares where

-- Squares on a wedge are detected one summand at a time. In the
-- range above the base of a cone, the connecting homomorphism
-- transports these detections to the next cohomological degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.HLevels using (isSet×; isOfHLevelPath)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import ConeSquareTransfer using (H; Detects; EmptyAt)
import FourCell
open IsGroupHom

module Pair (A B : Pointed₀) where
  W = A ⋁∙ₗ B
  l : A →∙ W
  l = inl , refl
  r : B →∙ W
  r = inr , sym (push tt)

  module At (d : ℕ) where
    private
      module Theory = coHomTheory (satisfies-ES {ℓ' = ℓ-zero} ℤ/2)
      e = fst (Theory.BinaryWedge (pos d) {A = A} {B = B})

      restrict : (x : H d W) → fst e x ≡ (coHomFun∙ d l x , coHomFun∙ d r x)
      restrict = ST.elim (λ _ → isOfHLevelPath 2 (isSet× ST.squash₂ ST.squash₂) _ _) λ _ → refl

    abstract
      joint : (x : H d W) → coHomFun∙ d l x ≡ 0ₕ∙ d → coHomFun∙ d r x ≡ 0ₕ∙ d → x ≡ 0ₕ∙ d
      joint x p q = sym (retEq e x) ∙ cong (invEq e)
        (restrict x ∙ cong₂ _,_ (p ∙ sym (pres1 (snd (coHomHom∙ d l))))
          (q ∙ sym (pres1 (snd (coHomHom∙ d r)))) ∙ sym (restrict (0ₕ∙ d))) ∙ retEq e (0ₕ∙ d)

      gap : EmptyAt d A → EmptyAt d B → EmptyAt d W
      gap a b x = joint x (a _) (b _)

      detect : (i : ℕ) → Detects d i A → Detects d i B → Detects d i W
      detect i a b x z = joint x (a _ (sym (SqRed⁺-natural d i l x)
        ∙ cong (coHomFun∙ (d + i) l) z ∙ pres1 (snd (coHomHom∙ (d + i) l))))
        (b _ (sym (SqRed⁺-natural d i r x)
        ∙ cong (coHomFun∙ (d + i) r) z ∙ pres1 (snd (coHomHom∙ (d + i) r))))

abstract
  rise : (d i : ℕ) {A B : Pointed₀} (f : A →∙ B) → EmptyAt (suc d) B →
    EmptyAt (d + i) B → Detects d i A → Detects (suc d) i (PointedArrow.Cofiber f)
  rise d i f input output detect x z = T.rec (ST.squash₂ _ _) (λ { (t , p) →
    sym p ∙ cong (fst L.connecting)
      (detect t (FourCell.At.connect-inj f (d + i) output _
        (sym (Connecting.Sq-connecting f d i t) ∙ cong (SqRed⁺ (suc d) i) p ∙ z)))
      ∙ pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x (input _))
    where module L = LES.Sequence f ℤ/2 d
