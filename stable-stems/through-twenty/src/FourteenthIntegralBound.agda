{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthIntegralBound where

-- Lifting doubles and the kernel of the binary James coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SevenRestriction using (encode; u)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven; Covered)
open import EighthClassification using (C₂; Klein; eighth-stem)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
import Cubical.HITs.SetTruncation as ST
open import SevenFibreHopf using (module Source)
import JamesCupLift
import FourteenthSixDescent as D
import FourteenthJamesImage as J
import FourteenthHopfAxis as Axis
import MarkedSigmaSquare as Square
open IsGroupHom

double = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2

private
  module Cup = JamesCupLift.At 4
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd Stable)
  module K = GroupStr (snd Klein)
  e = eighth-stem 3

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  module M = D.At h p
  private module L = J.At h p
  from-kernel = compGroupHom M.project from-seven

  abstract
    square : (x : fst D.A₆) → fst D.E₆ x ≡ fst M.project (fst M.include x)
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (bot□ {A = S₊∙ 6} 19 f)
      ∙ cong (fst (Source.up 19)) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

  private
    same : (i : fst C₂) → Σ[ a ∈ fst A₇ ] isInKer from-seven a × (fst L.coords a ≡ ((0 , tt) , i))
    same = ℤ/2-elim {A = λ i → Σ[ a ∈ fst A₇ ] isInKer from-seven a × (fst L.coords a ≡ ((0 , tt) , i))}
      (A.1g , pres1 (snd from-seven) , pres1 (snd L.coords)) (Axis.axis , Axis.killed , L.axis)

    abstract
      remove : (x a : fst A₇) → isInKer from-seven a → fst L.coords a ≡ fst L.coords x →
        isInIm from-kernel (fst from-seven x)
      remove x a k t = T.map (λ { (z , r) → z , cong (fst from-seven) r
        ∙ pres· (snd from-seven) x (A.inv a)
        ∙ cong (fst from-seven x B.·_) (presinv (snd from-seven) a
          ∙ cong B.inv k ∙ GroupTheory.inv1g Stable) ∙ B.·IdR _ })
        (M.exact y death)
        where
        y : fst A₇
        y = x A.· A.inv a
        death : isInKer L.james y
        death = sym (secEq (fst e) (fst L.james y))
          ∙ cong (fst (fst e)) (pres· (snd L.coords) x (A.inv a)
            ∙ cong (fst L.coords x K.·_) (presinv (snd L.coords) a ∙ cong K.inv t)
            ∙ K.·InvR _) ∙ pres1 (snd e)

  abstract
    lift-bit : (x : fst A₇) → L.bit x ≡ (0 , tt) → isInIm from-kernel (fst from-seven x)
    lift-bit x q = let a , k , t = same (snd (fst L.coords x))
      in remove x a k (t ∙ ≡-× (sym q) refl)

    twice : (x : fst Stable) → Covered x → isInIm from-kernel (fst double x)
    twice x (y , p) = subst (isInIm from-kernel)
      (homPresℤ· from-seven y (pos 2) ∙ sym (Sum.rec (cong (fst double))
        (λ q → cong (fst double) q ∙ pres· (snd double) Square.value (fst from-seven y)
          ∙ cong (B._· fst double (fst from-seven y)) Square.twice-σ² ∙ B.·IdL _) p))
      (lift-bit _ (homPresℤ· L.read y (pos 2)
        ∙ ℤ/2-elim {A = λ x → pos 2 ℤ[ C₂ ]· x ≡ (0 , tt)} refl refl (L.bit y)))
