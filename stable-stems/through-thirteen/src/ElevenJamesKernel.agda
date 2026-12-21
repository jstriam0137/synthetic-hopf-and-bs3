{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenJamesKernel where

-- The quadratic James map relates a lift of 2d in π₁₄(S³) to the
-- missing coordinate in π₁₂(S³).
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; rCancelIsEquiv; isEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.JamesDescent using (module Tiny)
open import StemThree.FiniteFamilyBound using (Bound; image-via)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import StableStems.Range using (module Stem)
open import StableEtaBound using (Source; Stable; D; two; read; module High)
open import ElevenCanonicalTwo using (candidate; d)
open import ElevenJamesMap using (h; agreement)
open import ThirdAxes using (up)
import ElevenComplete as Full
import ElevenLowChoices as L
import StableEtaKernel
import ThirdJamesMark
import PrimaryStable
import NineSplitting as N
import NineDetector as Nine
open IsGroupHom using (pres·; presinv; pres1)

H = ThirdJamesMark.L.H h 12
s = PrimaryStable.stable
S = compGroupHom H s
private
  module A = GroupStr (snd Source)
  module B = GroupStr (snd Stable)
  module G = GroupStr (snd (Stem.G 9 0))
  module W = GroupStr (snd (π'Gr 13 (S₊∙ 5)))
  module E = Full.Two
  t = pos 2 ℤ[ Stable ]· d

  abstract
    stable-equiv : isEquiv (fst s)
    stable-equiv = rCancelIsEquiv (fst s) (fst (fst N.five)) (snd (fst N.stable)) (snd (fst N.five))

    small : Bound 2 (fst (imGroup D))
    small l f = T.map (λ { (c , e) → c , λ i j p → Σ≡Prop (λ _ → T.squash₁) (e i j p) })
      (image-via (λ (x : fst (imGroup D)) → fst x) (fst D) snd two l f)

    twice : (x : fst Stable) → isInIm D x → Period 2 Stable x
    twice x p = cong (x B.·_) (B.·IdR x) ∙ cong fst (Tiny.square (imGroup D) small (x , p))

    clean : (z : fst Stable) → Period 4 Stable z → fst High.clean z ≡ z
    clean z p = cong (fst (High.scale 21)) (sym (B.·IdR _) ∙ snd (inverse 4 9 1 2 refl) Stable z p)
      ∙ sym (B.·IdR _) ∙ snd (inverse 4 21 1 5 refl) Stable z p

    descend : (x : fst Source) (z : fst Stable) → Period 4 Stable z → fst up x ≡ z
      → isInKer H x → Period 2 Stable z
    descend x z q e p = cong (pos 2 ℤ[ Stable ]·_) (sym (cong (fst High.clean) e ∙ clean z q))
      ∙ twice (fst read x) (T.rec T.squash₁ (λ a → StableEtaKernel.On.lift-kernel h a x p) agreement)


abstract
    reflect : (x : fst Source) → isInKer S x → isInKer H x
    reflect x p = sym (retEq e (fst H x)) ∙ cong (invEq e) (p ∙ sym (pres1 (snd s))) ∙ retEq e W.1g
      where
      e : fst (π'Gr 13 (S₊∙ 5)) ≃ fst (Stem.G 9 0)
      e = fst s , stable-equiv

abstract
  nonzero : (l : L.Choice) → ¬ isInKer S (fst l)
  nonzero (x , q , e) p = E.nonzero (sym (E.identity candidate) ∙ multiply Stable d 2 2
    ∙ descend x t (sym (multiply Stable d 4 2) ∙ E.eight candidate) e (reflect x p))
