{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthBinaryChart where

-- The binary conclusion is independent of any odd-primary tests.
-- The two marks are recovered by reflecting residues on G[2].
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isInIm; isInKer; isInjective; isSurjective; GroupHom; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; makeIsGroupHom; BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FourteenthUpper using (from-five; six-from-five)
open import FourteenthDescent using (Stable)
open import FifthJamesDescent using (C; E)
open import FourteenQuaternionicAxis using (νd; module Binary) renaming (scale to times45)
open import FourteenthPrimaryBound using (module Primary; module Lower)
open import KappaIndependence using (projection; residues; first; second)
open import KappaConstruction using (Kappa)
open import KappaMark using (detects)
open import EighthClassification using (Klein)
import FourteenthBinaryBound as Residue
import SigmaResidue
import MarkedSigmaSquare as Square
open IsGroupHom

private module Two = Torsion Stable (π'-comm 28 {A = S₊∙ 16}) 2

private
  module A = GroupStr (snd Stable)
  module B = GroupStr (snd residues)
  open Primary using (scale)
  include : GroupHom Two.group Stable
  include = fst , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom include projection
  abstract
    odd : (n : ℕ) (x : fst Stable) → fst projection (fst (scale (suc (2 · n))) x) ≡ fst projection x
    odd n x = homPresℤ· projection x (pos (suc (2 · n)))
      ∙ cong (fst projection x B.·_) (cong (λ k → pos k ℤ[ residues ]· fst projection x) (·-comm 2 n)
        ∙ multiply residues (fst projection x) n 2
        ∙ cong (pos n ℤ[ residues ]·_) (cong (fst projection x B.·_) (B.·IdR _) ∙ B.·InvR _)
        ∙ rUnitℤ· residues (pos n)) ∙ B.·IdR _

module At (n : ℕ) (down : (x : fst C) → isInIm E (pos (suc (2 · n)) ℤ[ C ]· x))
  (zero : νd ≡ 1π' 30) where
  private
    open Lower n down using (m; r; h; from-bottom)
    detect : Primary.Detects h
    detect = Primary.compose (scale 3) r (Primary.odd 1)
      (Primary.compose (scale m) times45 (Primary.odd n) (Primary.odd 22))

    abstract
      dies : (x : fst C) → isInKer r (fst from-five x)
      dies x = T.rec (A.is-set _ _) (λ { (v , t) → cong (fst times45) (sym t)
        ∙ Sum.rec (λ q → q) (λ q → q ∙ cong (fst times45) zero ∙ pres1 (snd times45))
          (Binary.cases v) }) (from-bottom x)

      doubles : (x : fst Stable) → isInKer h (fst Two.scale x)
      doubles x = T.rec (A.is-set _ _) (λ { (v , t) →
        cong (fst r) (sym (multiply Stable x 3 2) ∙ sym t) ∙ dies v }) (six-from-five x)

      small : (x : fst Stable) → isInKer Two.scale (fst h x)
      small x = sym (homPresℤ· h x (pos 2)) ∙ doubles x

      mono : isInjective project
      mono (x , p) q = kerGroup≡ Two.scale (detect x T.∣ 1 , p ∣₁
        (T.rec (A.is-set _ _) (λ { (v , t) → cong (fst h) (sym t) ∙ doubles v })
          (transport (SigmaResidue.divisible x) (sym q))))

      onto : isSurjective project
      onto z = T.map (λ { (x , t) → (fst h x , small x) ,
        odd 22 (fst (scale m) (fst (scale 3) x)) ∙ odd n (fst (scale 3) x) ∙ odd 1 x ∙ t })
        (Q.[]surjective z)

    eq = BijectionIsoToGroupEquiv (bijIso project mono onto)
    residue = Residue.classify (cong (fst projection) zero ∙ pres1 (snd projection))

  chart : GroupEquiv Klein Two.group
  chart = compGroupEquiv residue (invGroupEquiv eq)

  abstract
    exponent : (x : fst Stable) → Primary.Binary x → isInKer Two.scale x
    exponent x p = detect _ (Primary.stable Two.scale x p) (doubles x)

    square : fst (fst (fst chart) ((1 , tt) , (0 , tt))) ≡ Square.value
    square = cong fst (cong (invEq (fst eq)) first ∙ retEq (fst eq) (Square.value , Square.twice-σ²))

    bracket : Kappa (fst (fst (fst chart) ((0 , tt) , (1 , tt))))
    bracket = transport (sym (detects _)) (secEq (fst eq) _ ∙ second)
