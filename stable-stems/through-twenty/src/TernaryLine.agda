{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryLine where

-- For a cyclic 3-torsion subgroup, a single nonzero value detects
-- injectivity and a single nonzero class in the kernel detects zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty
import Cubical.Data.Int.Properties
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period; Reflects)
open import PrimaryHeight using (powers)
open import CubicImageKernel using (thirds)
open import ChosenCharts using (C)
import CyclicPrimaryImage as I

module At (A : Group₀) (c : Comm A) where
  module K = Torsion A c 3
  private module A = GroupStr (snd A)

  module From (n m : ℕ) (size : 3 · m ≡ suc n)
      (e : GroupEquiv (C (suc n)) A) where
    private module U = Chart n A e
    t = pos m ℤ[ A ]· U.generator

    abstract
      three : Period 3 A t
      three = sym (multiply A U.generator 3 m) ∙ cong (λ j → pos j ℤ[ A ]· U.generator) size
        ∙ U.period U.generator

      span : (x : fst A) → Period 3 A x → Σ[ k ∈ ℕ ] pos k ℤ[ A ]· t ≡ x
      span x h = let z , r = U.divide 2 m size x h
                     k = fst (invEq (fst e) z)
        in k , powers A U.generator k m ∙ cong (pos m ℤ[ A ]·_) (U.generates z) ∙ r

      chart : (x : fst A) → Period 3 A x → ¬ (x ≡ A.1g) → GroupEquiv (C 3) K.group
      chart x h nz = I.Three.chart A c t three live (λ y a → T.∣ span y a ∣₁)
        where
        live : ¬ (t ≡ A.1g)
        live p = let k , r = span x h in nz (sym r ∙ cong (pos k ℤ[ A ]·_) p ∙ rUnitℤ· A _)

  module Read {B : Group₀} (f : GroupHom A B) (e : GroupEquiv (C 3) K.group) where
    private
      module B = GroupStr (snd B)
      module U = Chart 2 K.group e
      t = fst U.generator
      i : GroupHom K.group A
      i = fst , makeIsGroupHom (λ _ _ → refl)

      abstract
        span : (x : fst A) → Period 3 A x → Σ[ k ∈ ℕ ] pos k ℤ[ A ]· t ≡ x
        span x r = let k = fst (invEq (fst e) (x , r))
          in k , sym (homPresℤ· i U.generator (pos k)) ∙ cong fst (U.generates (x , r))

        detect : ¬ isInKer f t → Reflects 3 f
        detect nz x r q = let k , a = span x r
                              j , b = thirds B (fst f t) (send {n = 3} f t (snd U.generator)) nz k
                                (sym (homPresℤ· f t (pos k)) ∙ cong (fst f) a ∙ q)
          in sym a ∙ cong (λ l → pos l ℤ[ A ]· t) b ∙ multiply A t j 3
            ∙ cong (pos j ℤ[ A ]·_) (snd U.generator) ∙ rUnitℤ· A _

    abstract
      reflects : (x : fst A) → Period 3 A x → ¬ isInKer f x → Reflects 3 f
      reflects x r nz = detect (λ q → let k , a = span x r in nz
        (cong (fst f) (sym a) ∙ homPresℤ· f t (pos k)
          ∙ cong (pos k ℤ[ B ]·_) q ∙ rUnitℤ· B _))

      kills : (x : fst A) → Period 3 A x → ¬ (x ≡ A.1g) → isInKer f x →
        (y : fst A) → Period 3 A y → isInKer f y
      kills x r nz q y h = let k , a = span x r
                               m , b = span y h
        in value k a m b
        where
        value : (k : ℕ) → pos k ℤ[ A ]· t ≡ x → (m : ℕ) → pos m ℤ[ A ]· t ≡ y →
          isInKer f y
        value k a m b = cong (fst f) (sym b) ∙ homPresℤ· f t (pos m)
          ∙ cong (pos m ℤ[ B ]·_) (reduce k a) ∙ rUnitℤ· B _
          where
          reduce : (k : ℕ) → pos k ℤ[ A ]· t ≡ x → isInKer f t
          reduce 0 r = Cubical.Data.Empty.rec (nz (sym r))
          reduce 1 r = cong (fst f) (sym (A.·IdR _) ∙ r) ∙ q
          reduce 2 r = sym (B.·IdR _) ∙ cong (fst f t B.·_)
            (sym (sym (homPresℤ· f t (pos 2)) ∙ cong (fst f) r ∙ q))
              ∙ send {n = 3} f t (snd U.generator)
          reduce (suc (suc (suc k))) r = reduce k (sym (A.·IdL _)
            ∙ cong (A._· (pos k ℤ[ A ]· t)) (sym (snd U.generator))
            ∙ sym (Cubical.Algebra.Group.ZAction.distrℤ· A t (pos 3) (pos k))
            ∙ cong (_ℤ[ A ]· t) (sym (Cubical.Data.Int.Properties.pos+ 3 k)) ∙ r)
