{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenResidueImages where

-- An estimate for every exponent-two observation of stem fourteen.
-- Killing νd suffices to kill all classes coming from S⁵.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)

private module ResidueEvaluation where
  -- Evaluate a homomorphism on a coset without selecting a representative.
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  import MarkedCoset
  open IsGroupHom

  module Through {X Y Z : Group₀} (d : GroupHom X Y) (f : GroupHom Y Z)
    (zero : (x : fst X) → isInKer f (fst d x)) where
    private
      module A = GroupStr (snd Y)
      module B = GroupStr (snd Z)
      module M = MarkedCoset.For d
      abstract
        same : (u v : fst Y) → M.Same u v → fst f u ≡ fst f v
        same u v = T.rec (B.is-set _ _) λ { (x , t) → sym (B.·IdL _)
          ∙ cong (B._· fst f u) (sym (zero x)) ∙ sym (pres· (snd f) (fst d x) u)
          ∙ cong (fst f) t }

    evaluate : M.Quotient → fst Z
    evaluate = Q.rec B.is-set (fst f) same

    hom : (q : GroupStr M.Quotient) →
      ((x y : fst Y) → GroupStr._·_ q (M.project x) (M.project y) ≡ M.project (x A.· y)) →
      GroupHom (M.Quotient , q) Z
    hom q law = evaluate , makeIsGroupHom (Q.elimProp2 (λ _ _ → B.is-set _ _)
      (λ x y → cong evaluate (law x y) ∙ pres· (snd f) x y))

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import FourteenthDescent using (Stable)
open import FourteenthUpper using (from-five; reduce; module Along)
open import FourteenthBinaryBound using (cases)
open import FourteenQuaternionicAxis using (νd)
open import FourteenthCriterion using (Bottom)
open import KappaIndependence using (residues; inclusion; first; second)
open import KappaMark using (κ₂; detects)
open import KappaConstruction using (Kappa)
import MarkedSigmaSquare as Square

open IsGroupHom

module For {Y : Group₀} (f : GroupHom Stable Y) (two : (x : fst Stable) → Period 2 Y (fst f x)) where
  private
    module A = GroupStr (snd Y)
    double = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2
    module Descend = ResidueEvaluation.Through double f
      (λ x → homPresℤ· f x (pos 2) ∙ two x)

  residual : GroupHom residues Y
  residual = Descend.hom (snd residues) (λ _ _ → refl)

  κ-image : fst Y
  κ-image = fst residual κ₂

  abstract
    on-kappa : (x : fst Stable) → Kappa x → fst f x ≡ κ-image
    on-kappa x m = cong (fst residual) (transport (detects x) m)

    square-axis : fst residual (fst inclusion ((1 , tt) , (0 , tt))) ≡ fst f Square.value
    square-axis = cong (fst residual) first

    kappa-axis : fst residual (fst inclusion ((0 , tt) , (1 , tt))) ≡ κ-image
    kappa-axis = cong (fst residual) second

    triple : (x : fst Stable) → fst f (pos 3 ℤ[ Stable ]· x) ≡ fst f x
    triple x = homPresℤ· f x (pos 3) ∙ cong (fst f x A.·_) (two x) ∙ A.·IdR _

  module Kills (z : isInKer f νd) where
    abstract
      five : (x : Bottom) → isInKer f (fst from-five x)
      five x = T.rec (A.is-set _ _) (Sum.rec
        (λ p → cong (fst residual) p ∙ pres1 (snd residual))
        (λ p → cong (fst residual) p ∙ z)) (cases x)

      bound : ImageBound 4 (fst f)
      bound = Along.Via.bound f f triple 1 (reduce f 1
        (λ l g → T.∣ (λ _ → 0 , tt) , (λ i j _ → five (g i) ∙ sym (five (g j))) ∣₁))
