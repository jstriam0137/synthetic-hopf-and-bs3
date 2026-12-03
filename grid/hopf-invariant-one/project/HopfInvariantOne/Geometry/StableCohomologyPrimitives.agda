{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableCohomologyPrimitives where

-- Every stable-range class satisfies the actual primitive equation for
-- addition on K(F₂,n), and therefore acts additively on every space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomHom)
import HopfInvariantOne.Geometry.EMAdmissiblePrimitive as Primitive
import HopfInvariantOne.Geometry.ProjectiveBlockInput as Classifier
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.RepresentedCohomologyOperations as Operations

module At (k d : ℕ) (small : d < suc k) where
  n = suc k
  t = n + d
  module S = Stable.InWindow k d small using (equivalence; on-word; module B; module E)
  module P = Primitive.At n using (X; Primitive; add; word)
  private
    H = S.E.H
    Both = coHomGr t ℤ/2 (P.X × P.X)
    left right : AbGroupHom H Both
    left = coHomHom t P.add
    right = addGroupHom H Both (coHomHom t fst) (coHomHom t snd)
    source = GroupEquiv→GroupHom S.equivalence
    lhs rhs : AbGroupHom S.B.B.Total Both
    lhs = compGroupHom source left
    rhs = compGroupHom source right
    on : ∀ i b → lhs .fst (S.B.B.basis i .fst b) ≡ rhs .fst (S.B.B.basis i .fst b)
    on i true = subst P.Primitive (sym (S.on-word i)) (P.word (i .fst))
    on i false = cong (lhs .fst) (IsGroupHom.pres1 (S.B.B.basis i .snd)) ∙ IsGroupHom.pres1 (lhs .snd)
      ∙ sym (cong (rhs .fst) (IsGroupHom.pres1 (S.B.B.basis i .snd)) ∙ IsGroupHom.pres1 (rhs .snd))
    agrees = S.B.B.hom-agreement Both lhs rhs on
  all : (c : H .fst) → P.Primitive (t , c)
  all c = cong (left .fst) (sym at-c) ∙ agrees (invEq (S.equivalence .fst) c) ∙ cong (right .fst) at-c
    where at-c = secEq (S.equivalence .fst) c
  module Op = Operations.At n t using (Operation; evaluate; realize; classifying)
  action : (X : Type₀) (c : H .fst) → AbGroupHom (coHomGr n ℤ/2 X) (coHomGr t ℤ/2 X)
  action X c = Classifier.Classified.action X n (t , c) (all c)
  additive : (op : Op.Operation) (X : Type₀) → IsGroupHom
    (AbGroup→Group (coHomGr n ℤ/2 X) .snd) (op .fst X) (AbGroup→Group (coHomGr t ℤ/2 X) .snd)
  additive op X = subst (λ z → IsGroupHom (AbGroup→Group (coHomGr n ℤ/2 X) .snd) (z .fst X)
    (AbGroup→Group (coHomGr t ℤ/2 X) .snd)) (secEq Op.classifying op) (action X (Op.evaluate op) .snd)
