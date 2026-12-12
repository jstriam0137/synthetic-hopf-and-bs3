{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerThirdRead where

-- The class on the triple loop space detects the bottom generator
-- and all positive multiples. The coordinate may have either sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int using (ℤ; pos; abs)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅HⁿSⁿ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; GroupIso→GroupEquiv; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (absℤEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import StemThree.MixedCoverSphereDegree as C
open import PowerThirdUnit
open import PowerThirdScalar

H = π'Gr 5 Target
G = coHomGr 6 (S₊ 6)
test : fst H → fst G
test = ST.map (λ f → read ∘ fst f)

private
  K = π'Gr 5 (S₊∙ 6)
  E = πₙSⁿ≅HⁿSⁿ 5
  i : fst K
  i = ST.∣ id∙ _ ∣₂
  j = π'∘∙Hom 5 bottom
  c = GroupIso→GroupEquiv (C.degree 5)

  abstract
    triangle : (a : fst K) → test (fst j a) ≡ fst (fst E) a
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ x → unit (fst f x))

    multiple : (k : ℕ) → test (scalar H k ST.∣ bottom ∣₂) ≡ scalar G k (fst (fst E) i)
    multiple k = cong test (cong (scalar H k) (cong ST.∣_∣₂ (sym (∘∙-idˡ bottom)))
      ∙ sym (natural j k i)) ∙ triangle (scalar K k i) ∙ natural (GroupEquiv→GroupHom E) k i

    orientation : (a : GroupEquiv G ℤGroup) (v : fst G) → abs (fst (fst c) v) ≡ abs (fst (fst a) v)
    orientation a v = absℤEquiv (compGroupEquiv (invGroupEquiv c) a) (fst (fst c) v)
      ∙ cong (abs ∘ fst (fst a)) (retEq (fst c) v)

    one : fst (fst c) (fst (fst E) i) ≡ pos 1
    one = C.generator-unit 5

abstract
  detected : (a : GroupEquiv G ℤGroup) (k : ℕ) → ¬ (k mod 3 ≡ 0) →
    ¬ (abs (fst (fst a) (test (scalar H k ST.∣ bottom ∣₂))) mod 3 ≡ 0)
  detected a k u p = survives k u
    (cong (_mod 3) (sym (cong abs
      (cong (fst (fst c)) (multiple k)
        ∙ natural (GroupEquiv→GroupHom c) k (fst (fst E) i)
        ∙ cong (scalar ℤGroup k) one))
       ∙ orientation a (test (scalar H k ST.∣ bottom ∣₂))) ∙ p)
