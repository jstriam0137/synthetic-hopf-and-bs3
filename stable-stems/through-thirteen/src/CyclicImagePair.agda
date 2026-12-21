{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicImagePair where

-- Combine readings of orders two and three on a common cyclic quotient.
-- Once the two readings are determined on one residue, the joint image
-- has an actual chart, even when that residue has no specified lift.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInKer; isSurjective; isMono; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; BijectionIsoToGroupEquiv; isMono→isInjective; idGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
import MarkedLift
import CyclicTests
open IsGroupHom

C = ℤGroup/ 6

module Factor {A B : Group₀} (q : GroupHom A C) (onto : isSurjective q)
  (f : GroupHom A B) (kill : (x : fst A) → isInKer q x → isInKer f x) where
  open MarkedLift.Descend q onto f kill public using (hom; along)

  abstract
    reads : (x : fst A) → fst f x ≡ pos (fst (fst q x)) ℤ[ B ]· fst hom fone
    reads x = sym (along x) ∙ cong (fst hom)
      (sym (Chart.generates 5 C idGroupEquiv (fst q x)))
      ∙ homPresℤ· hom fone (pos (fst (fst q x)))

module Pair {A B D : Group₀} (q : GroupHom A C) (onto : isSurjective q)
  (b : fst B) (d : fst D) (two : Period 2 B b) (three : Period 3 D d)
  (live : ¬ (b ≡ GroupStr.1g (snd B))) (nz : ¬ (d ≡ GroupStr.1g (snd D))) where

  target = DirProd B D
  private
    module V = GroupStr (snd B)
    module W = GroupStr (snd D)
    module U = Generated B b 5 (multiply B b 3 2 ∙ cong (pos 3 ℤ[ B ]·_) two ∙ rUnitℤ· B _)
    module Z = Generated D d 5 (multiply D d 2 3 ∙ cong (pos 2 ℤ[ D ]·_) three ∙ rUnitℤ· D _)

  encode : GroupHom C target
  fst encode i = U.map i , Z.map i
  snd encode = makeIsGroupHom λ i j →
    ≡-× (pres· (snd U.hom) i j) (pres· (snd Z.hom) i j)

  abstract
    one : fst encode fone ≡ (b , d)
    one = ≡-× (V.·IdR _) (W.·IdR _)

    first : fst encode (3 , tt) ≡ (b , W.1g)
    first = ≡-× (cong (b V.·_) two ∙ V.·IdR _) three

    second : fst encode (4 , tt) ≡ (V.1g , d)
    second = ≡-× (multiply B b 2 2 ∙ cong (pos 2 ℤ[ B ]·_) two ∙ rUnitℤ· B _)
      (cong (d W.·_) three ∙ W.·IdR _)

    separates : isMono encode
    separates = CyclicTests.Test6.For.mono CyclicTests.covers6 encode
      (λ p → live (cong fst (sym first ∙ p))) (λ p → nz (cong snd (sym second ∙ p)))

  module Read (f : GroupHom A target) (agree : (x : fst A) → fst f x ≡ fst encode (fst q x)) where
    private
      into : GroupHom C (imGroup f)
      fst into i = fst encode i , T.map (λ { (x , p) → x , agree x ∙ cong (fst encode) p }) (onto i)
      snd into = makeIsGroupHom λ i j → Σ≡Prop (λ _ → T.squash₁) (pres· (snd encode) i j)

      abstract
        covers : isSurjective into
        covers (y , p) = T.map (λ { (x , t) → fst q x , Σ≡Prop (λ _ → T.squash₁)
          (sym (agree x) ∙ t) }) p

    chart : GroupEquiv C (imGroup f)
    chart = BijectionIsoToGroupEquiv (bijIso into (isMono→isInjective into
      (λ {x} {y} p → separates {x} {y} (cong fst p))) covers)

    abstract
      mark : fst (fst (fst chart) fone) ≡ (b , d)
      mark = one

      reflects : (x : fst A) → isInKer f x → isInKer q x
      reflects x p = separates {fst q x} {GroupStr.1g (snd C)}
        (sym (agree x) ∙ p ∙ sym (pres1 (snd encode)))

module Binary {A B : Group₀} (q : GroupHom A C) (onto : isSurjective q)
  (f : GroupHom A B) (kill : (x : fst A) → isInKer q x → isInKer f x)
  (two : (x : fst A) → Period 2 B (fst f x)) (b : fst B)
  (sample : T.∥ Σ[ x ∈ fst A ] (¬ Period 3 C (fst q x)) × (fst f x ≡ b) ∥₁) where
  private
    module F = Factor q onto f kill
    module Y = GroupStr (snd B)

    abstract
      parity : (i : Fin 6) → ¬ Period 3 C i → pos 3 ℤ[ C ]· i ≡ (3 , tt)
      parity (0 , _) p = Empty.rec (p refl)
      parity (1 , _) p = refl
      parity (2 , _) p = Empty.rec (p refl)
      parity (3 , _) p = refl
      parity (4 , _) p = Empty.rec (p refl)
      parity (5 , _) p = refl
      parity (6 , ())

      odd : (x : fst A) → fst f (pos 3 ℤ[ A ]· x) ≡ fst f x
      odd x = homPresℤ· f x (pos 3) ∙ cong (fst f x Y.·_) (two x) ∙ Y.·IdR _

      triple : fst F.hom (3 , tt) ≡ b
      triple = T.rec (Y.is-set _ _) (λ { (x , p , t) →
        cong (fst F.hom) (sym (homPresℤ· q x (pos 3) ∙ parity (fst q x) p))
          ∙ F.along (pos 3 ℤ[ A ]· x) ∙ odd x ∙ t }) sample

      mark : fst F.hom fone ≡ b
      mark = T.rec (Y.is-set _ _) (λ { (x , p) → cong (fst F.hom) (sym p)
        ∙ F.along x ∙ sym (odd x) ∙ sym (F.along (pos 3 ℤ[ A ]· x))
        ∙ cong (fst F.hom) (homPresℤ· q x (pos 3) ∙ cong (pos 3 ℤ[ C ]·_) p)
        ∙ triple }) (onto fone)

  abstract
    reads : (x : fst A) → fst f x ≡ pos (fst (fst q x)) ℤ[ B ]· b
    reads x = F.reads x ∙ cong (pos (fst (fst q x)) ℤ[ B ]·_) mark
