{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJamesOrder where

-- Conversely every product H⁸(ΩS³) ⌣ H²(ΩS³) has coordinate divisible
-- by five. Gysin shows that reduction of the degree-ten coordinate
-- detects all five residues on the total space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; isSetℕ; snotz; module PlusBis)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ; gen₁-by)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
import StemThree.CyclicPower as Powers
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.JamesPowers using (mul; fifth)
open import StemSeven.WordCoordinates
open import StemSeven.MooreJamesGysin
open PlusBis

private
  Z = ℤGroup/ 5
  module V = GroupStr (snd Z)
  G = coHomGr 10 R
  module P = Powers.Generated G class₅ 4 killed

  read : GroupHom (coHomGr 10 L) Z
  read = compGroupHom (GroupIso→GroupHom (fst tenth)) (ℤ→Fin 4 , isHomℤ→Fin 4)

  abstract
    value : (m : ℕ) → fst read (mul m D₅) ≡ ℤ→Fin 4 (pos m)
    value m = cong (ℤ→Fin 4)
      (homPresℤ· (GroupIso→GroupHom (fst tenth)) D₅ (pos m)
       ∙ cong (pos m ℤ[ ℤGroup ]·_) (snd tenth)
       ∙ rUnitℤ·ℤ (pos m))

    extend : (A : Group₀) (a : fst A) → gen₁-by A a →
      (p : GroupHom A Z) → isInKer p a → (x : fst A) → isInKer p x
    extend A a gen p h x = cong (fst p) (snd (gen x))
      ∙ homPresℤ· p a (fst (gen x)) ∙ cong (fst (gen x) ℤ[ Z ]·_) h
      ∙ rUnitℤ· Z (fst (gen x))

    swap : (a : coHom 8 L) (b : coHom 2 L) → a ⌣ b ≡ b ⌣ a
    swap a b = gradedComm-⌣ 8 2 a b
      ∙ cong (λ p → subst (λ n → coHom n L) p (b ⌣ a))
        (isSetℕ _ _ (+'-comm 2 8) refl) ∙ transportRefl _

    hit : isInKer read (D₄ ⌣ D₁)
    hit = cong (fst read) (swap D₄ D₁ ∙ fifth (fst encode)) ∙ value 5

  lc : GroupHom (coHomGr 2 L) (coHomGr 10 L)
  lc = (D₄ ⌣_) , makeIsGroupHom (leftDistr-⌣ 8 2 D₄)

  rc : coHom 2 L → GroupHom (coHomGr 8 L) (coHomGr 10 L)
  rc b = (_⌣ b) , makeIsGroupHom (λ x y → rightDistr-⌣ 8 2 x y b)

  abstract
    product : (a : coHom 8 L) (b : coHom 2 L) → isInKer read (a ⌣ b)
    product a b = extend (coHomGr 8 L) D₄ (generated 8 D₄ eighth)
      (compGroupHom (rc b) read)
      (extend (coHomGr 2 L) D₁ (generated 2 D₁ bottom)
        (compGroupHom lc read) hit b) a

    detects : (x : coHom 10 L) → isInKer (Bundle.p-hom 10) x → isInKer read x
    detects x p = PT.rec (V.is-set _ _) (λ { (y , q) →
      cong (fst read) (sym q) ∙ product y Bundle.e }) (Bundle.Ker-p⊂Im-⌣e 8 x p)

    injective : isInjective P.hom
    injective i p = sym (toℕ-injective {k = 5} {fj = ℤ→Fin 4 (pos (fst i))} {fk = i}
      (<→mod≡id (fst i) 5 (<ᵗ→< {n = fst i} {m = 5} (snd i))))
      ∙ sym (value (fst i)) ∙ detects (mul (fst i) D₅)
        (homPresℤ· (Bundle.p-hom 10) D₅ (pos (fst i)) ∙ p)

    unit : P.map (1 , tt) ≡ class₅
    unit = rUnitₕ 10 class₅

    onto : isSurjective P.hom
    onto x = PT.map (λ { (k , q) → (k ℤ[ Z ]· (1 , tt)) ,
      (homPresℤ· P.hom (1 , tt) k ∙ cong (k ℤ[ G ]·_) unit ∙ sym q) }) (generator x)

  bij : BijectionIso Z G
  BijectionIso.fun bij = P.hom
  BijectionIso.inj bij = injective
  BijectionIso.surj bij = onto

equivalence : GroupEquiv (ℤGroup/ 5) (coHomGr 10 R)
equivalence = BijectionIsoToGroupEquiv bij

at-one : fst (fst equivalence) (1 , tt) ≡ class₅
at-one = unit

abstract
  nonzero : ¬ class₅ ≡ 0ₕ 10
  nonzero p = snotz (cong fst (injective (1 , tt) (unit ∙ p)))

