{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthFiveChart where

-- The two bounds match without choosing a ninth-stem basis. A choice
-- of basis is needed only to write the source as three copies of C₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Fin.Base using (Fin; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Nat using (injSuc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv; isSurjective; isMono; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; isInjective→isMono; compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
import TwelfthLower
open TwelfthLower.AtSix using (A; B)
open import TwelfthQuaternionicTest using (include; injective)
open import SixClassification using (A₆; P; fifteen-six)
import TwelfthQuaternionicTest as Q
import TwelfthFourthTest as F
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom
import TwelfthBinary
import SplitKernel
import TwelfthSixChart as Six

private
  mono : isMono include
  mono = isInjective→isMono include injective

  module With (t : GroupEquiv P A₆) where
    e : Iso (Fin 8) (fst A₆)
    e = compIso (invIso SplitKernel.code) (equivToIso (fst t))
    send : Fin 8 → fst A
    send i = fst include (Iso.fun e i)
    cancel : {i j : Fin 8} → send i ≡ send j → i ≡ j
    cancel {i} {j} q = isoFunInjective e i j (mono {Iso.fun e i} {Iso.fun e j} q)
    big : ¬ Bound 4 (fst A)
    big sm = T.rec Empty.isProp⊥ (λ { (c , same) →
      let (i , j , different , hit) = pigeonhole-special c
      in different (toℕ-injective (injSuc (injSuc (injSuc (cong fst
        (cancel {fsuc (fsuc (fsuc i))} {fsuc (fsuc (fsuc j))} (same i j hit))))))) })
      (sm 5 (λ i → send (fsuc (fsuc (fsuc i)))))

    onto : isSurjective include
    onto y = T.map (λ { (i , p) → Iso.fun e i , p }) (exhausts Six.eight send cancel y)

abstract
  live : Six.Live
  live = Six.live (λ sm → T.rec Empty.isProp⊥ (λ t → With.big t sm) fifteen-six)

  onto : isSurjective include
  onto y = T.rec T.squash₁ (λ t → With.onto t y) fifteen-six

equivalence : GroupEquiv A₆ A
equivalence = BijectionIsoToGroupEquiv (bijIso include injective onto)

five : T.∥ GroupEquiv P A ∥₁
five = T.map (λ t → compGroupEquiv t equivalence) fifteen-six

six : GroupEquiv (ℤGroup/ 240) B
six = Six.chart live

at-one = Six.at-one live

private
  module A₄ = GroupStr (snd F.A)
  module A₅ = GroupStr (snd A)
  module C = GroupStr (snd Q.C)

-- The test is exact. In particular E² from the three-sphere vanishes.
abstract
  exact : (x : fst F.A) → isInKer Q.read x → isInKer F.E x
  exact x u = T.rec (A₅.is-set _ _) (λ { (v , t) →
    sym t ∙ cong (fst include) (Q.reflect v (test v t)) ∙ pres1 (snd include) })
    (onto (fst F.E x))
    where
    test : (v : fst A₆) → fst include v ≡ fst F.E x → isInKer Q.read (fst Q.axis v)
    test v t = sym (C.·IdR _)
      ∙ cong (fst Q.read (fst Q.axis v) C.·_) (sym (presinv (snd Q.read) x
        ∙ cong C.inv u ∙ GroupTheory.inv1g Q.C))
      ∙ sym (pres· (snd Q.read) _ _)
      ∙ Q.kills (fst Q.axis v A₄.· A₄.inv x) (pres· (snd F.E) _ _
        ∙ cong₂ A₅._·_ t (presinv (snd F.E) x) ∙ A₅.·InvR _)

  double : (x : fst TwelfthBinary.D) → isInKer F.E (fst Q.E₃ x)
  double x = exact _ (Q.on-susp x)
