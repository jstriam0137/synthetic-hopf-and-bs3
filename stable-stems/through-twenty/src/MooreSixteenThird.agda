{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreSixteenThird where

-- The order-three class on S¹⁶ survives in its degree-three cofiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (target-degree)
open import HopfKernel.AttachmentKernel using (post-injective)
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Data.Empty using (isProp⊥)
import MooreSixteen as M
open ST using (∣_∣₂)
G = Stem.G 3 11
module U = Chart 23 G (third-stem 11)
α = pos 8 ℤ[ G ]· U.generator
private
  module A = M.C.In 18 (11 , refl)
  s = fst (Stem.step 3 10)
  abstract
    acts : (z : fst (Stem.G 3 10)) → fst A.u (fst s z) ≡ pos 3 ℤ[ G ]· fst s z
    acts = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 3

    eight : (x : fst G) → pos 8 ℤ[ G ]· fst A.u x ≡ 1π' 19
    eight x = cong (pos 8 ℤ[ G ]·_) (cong (fst A.u) (sym (secEq s x))
      ∙ acts (invEq s x) ∙ cong (pos 3 ℤ[ G ]·_) (secEq s x))
      ∙ sym (multiply G x 8 3) ∙ U.period x

abstract
  live : ¬ isInKer (M.C.L.A→B 18) α
  live p = T.rec isProp⊥ (λ { (v , t) → snotz (U.detect 64
    (multiply G U.generator 8 8 ∙ cong (pos 8 ℤ[ G ]·_) (sym t) ∙ eight v)) }) (A.exact α p)

  detects : {X : Pointed₀} (i : M.M.X →∙ X) → isConnectedFun 21 (fst i) →
    ¬ isInKer (π'∘∙Hom 18 (i ∘∙ M.C.j)) α
  detects i c p = live (post-injective 18 i c _ (sym (assoc α) ∙ p))
    where
    assoc : (u : fst G) → fst (π'∘∙Hom 18 (i ∘∙ M.C.j)) u ≡
      fst (π'∘∙Hom 18 i) (fst (M.C.L.A→B 18) u)
    assoc = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (∘∙-assoc i M.C.j v)
