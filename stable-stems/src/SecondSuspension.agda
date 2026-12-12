{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SecondSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Structures.Pointed using (pointed-sip)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CayleyDicksonPointedProjection as CD
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import StableStems.Range as Range
import HopfKernel.Brunerie as Kernel
import Hopf.Homotopy.TranslationHopf as Hopf

-- On a sphere of dimension d = r + 2, the Hopf family splits the
-- suspension unit. In degree 2d − 1 this gives the missing injectivity.
-- The multiplication need not have the standard point as its unit.
module Critical (r : ℕ) (e : S₊ (2 + r)) (mul : S₊ (2 + r) → S₊ (2 + r) → S₊ (2 + r))
  (left : (a : S₊ (2 + r)) → isEquiv (mul a))
  (right : (a : S₊ (2 + r)) → isEquiv (λ x → mul x a))
  (lunit : (x : S₊ (2 + r)) → mul e x ≡ x)
  (runit : (x : S₊ (2 + r)) → mul x e ≡ x) where
  private
    d = 2 + r
    n = suc r + suc r
  module H = Hopf.Invertible (S₊ d , e) mul left right
  X = S₊∙ d
  u = toSuspPointed X
  m = merid (pt X)

  -- Append the base meridian before transporting the unit.
  read : typ (Ω (S₊∙ (suc d))) → S₊ d
  read p = subst H.family (p ∙ m) e

  retract-unit : (x : S₊ d) → read (fst u x) ≡ x
  retract-unit x = cong (λ p → subst H.family p e)
    (sym (assoc (merid x) (sym m) m) ∙ cong (merid x ∙_) (lCancel m)
      ∙ sym (rUnit (merid x)))
    ∙ H.meridian-transport x e ∙ lunit x

  read∙ : Ω (S₊∙ (suc d)) →∙ X
  read∙ = read , sym (cong read (snd u)) ∙ retract-unit (pt X)

  homogeneous : isHomogeneous X
  homogeneous x = sym (from-unit (pt X)) ∙ from-unit x
    where
    from-unit : isHomogeneous (S₊ d , e)
    from-unit y = pointed-sip _ _ ((mul y , left y) , runit y)

  adj = ST.setTruncIso (botᵣIso {A = X} (suc n))
  E = suspMapπ'Hom {A = X} n
  unsuspend : π' (suc (suc n)) (S₊∙ (suc d)) → π' (suc n) X
  unsuspend y = fst (π'∘∙Hom n read∙) (Iso.inv adj y)

  retraction : (a : π' (suc n) X) → unsuspend (fst E a) ≡ a
  retraction = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong (fst (π'∘∙Hom n read∙)) (cong (Iso.inv adj) (sym (adjoints f)) ∙ Iso.ret adj _)
    ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ homogeneous (funExt λ s → retract-unit (fst f s)))
    where
    adjoints : (f : S₊∙ (suc n) →∙ X) → Iso.fun adj ST.∣ u ∘∙ f ∣₂ ≡ fst E ST.∣ f ∣₂
    adjoints f = cong ST.∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl))

  suspension-equiv : GroupEquiv (π'Gr n X) (π'Gr (suc n) (S₊∙ (suc d)))
  suspension-equiv = (fst E , isEmbedding×isSurjection→isEquiv
    (injEmbedding ST.squash₂ (λ {x} {y} p → sym (retraction x) ∙ cong unsuspend p ∙ retraction y)
      , Kernel.Critical.suspension-onto r)) , snd E

module Split = Critical 1

critical-suspension : GroupEquiv (π'Gr 4 (S₊∙ 3)) (π'Gr 5 (S₊∙ 4))
critical-suspension = Split.suspension-equiv (ptSn 3) Stage.sphere3-multiply
  CD.Q.Hopf.Uniform.left CD.Q.Hopf.Uniform.right Stage.sphere3-unit-left Stage.sphere3-unit-right

-- From S⁴ on the mapping-space suspension is at least 2-connected.
stable-suspension : (k : ℕ) → GroupEquiv (π'Gr (5 + k) (S₊∙ (4 + k)))
                                         (π'Gr (6 + k) (S₊∙ (5 + k)))
stable-suspension k = Range.suspension-step (5 + k) (3 + k) k
  (cong (_∸ (5 + k)) expanded ∙ +∸ (k + 2) (5 + k))
  where
  expanded : (3 + k) + (4 + k) ≡ (k + 2) + (5 + k)
  expanded = solveℕ!
