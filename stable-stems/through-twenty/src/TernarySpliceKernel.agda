{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySpliceKernel where

-- After a right-hand bracket becomes divisible by three, its
-- image in the Moore space vanishes. The shuffle gives a lift t of
-- the seventh-stem axis with tα₁ = 0. Every π₂₁ class has this
-- property since the kernel of the top projection is 2-primary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import TernarySplice using (Letters; A; F)
open import MooreThirteen using (M; inc; q; G; Z; module Top)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
import StemSeven.EtaPre as Pre
import MooreTopDesuspension
import TodaCoset

P = π'Gr 20 M
D = π'Gr 20 (S₊∙ 14)
Q = π'∘∙Hom 20 q
U = S₊∙ 17 →∙ M
E = suspMapπ'Hom {A = S₊∙ 13} 19
T₇ = π'Gr 23 (S₊∙ 17)
Spans = (v w : fst D) → Period 3 D v → (¬ (v ≡ 1π' _)) → Period 3 D w →
  Σ[ n ∈ ℕ ] pos n ℤ[ D ]· v ≡ w

module At (u : Letters) where
  open Letters u
  module Right = Toda.Bracket (α 12) (α 15) (degree 22 3)
  module Start (f : F) = Toda.Bracket f (α 15) (degree 22 3)
  pre = Pre.With.At.by (α 15) M
  module On (v : U) where
    act = π'∘∙Hom 23 v
    Shuffle : fst A → Right.Candidate → Type₀
    Shuffle β r = Σ[ t ∈ fst P ]
      (pos 80 ℤ[ D ]· fst Q t ≡ fst E β) ×
      (pos 80 ℤ[ Z ]· fst pre t ≡ GroupStr.inv (snd Z) (fst act (pos 80 ℤ[ T₇ ]· fst r)))

    module Given (span : Spans)
      (two : (x : fst (π'Gr 20 (S₊∙ 13))) → Period 2 (π'Gr 20 (S₊∙ 13)) x)
      (four : isContr (fst (π'Gr 23 (S₊∙ 20))))
      (period : (x : fst Z) → Period 3 Z x) where
      private
        module J = MooreTopDesuspension.At.InDegree 11 3 18
          (snd (fst (Stem.step 7 3))) (snd (fst (Stem.step 7 4))) using (torsion)
        module B = GroupStr (snd Z)
        module R = GroupStr (snd D)
        module L = GroupStr (snd P)
        module C = TodaCoset.For (v ∘∙ α 12) (α 15) (degree 22 3) using (module Read; post; pre)
        module From = Natural.Post v (α 12) (α 15) (degree 22 3) using (member)

        abstract
          zero : (x : fst Z) → fst C.pre x ≡ 1π' 24
          zero x = S.elim {B = λ z → fst C.pre z ≡ pos 3 ℤ[ Z ]· z}
            (λ _ → S.isSetPathImplicit) (suspended-source-degree 22 3) x ∙ period x

        module Read = C.Read idGroupHom zero
          (λ x → cong (fst C.post) (isContr→isProp four x _) ∙ pres1 (snd C.post)) using (independent)

        abstract
          in-kernel : (x : fst P) → isInKer Q x → isInKer pre x
          in-kernel x p = sym (B.·IdR _) ∙ cong (fst pre x B.·_) (sym twice) ∙ period _
            where
            twice : Period 2 Z (fst pre x)
            twice = T.rec (S.squash₂ _ _) (λ { (z , e) →
              cong (λ j → pos 2 ℤ[ Z ]· fst pre j) (sym e) ∙ send {n = 2} pre _
                (send {n = 2} (π'∘∙Hom 20 inc) z (two z)) }) (Top.kernel 20 9 4 refl refl x p)

          generate : (t : fst P) → (¬ (fst Q t ≡ 1π' 21)) → isInKer pre t →
            (w : fst P) → isInKer pre w
          generate t live z w = prove (span _ _ (J.torsion t) live (J.torsion w))
            where
            prove : (Σ[ n ∈ ℕ ] pos n ℤ[ D ]· fst Q t ≡ fst Q w) → isInKer pre w
            prove (n , a) = GroupTheory.·CancelR Z (B.inv (fst pre y))
              (sym (cong (fst pre w B.·_) (presinv (snd pre) y))
                ∙ sym (pres· (snd pre) _ _) ∙ in-kernel (w L.· L.inv y)
                  (pres· (snd Q) w (L.inv y) ∙ cong₂ R._·_ (sym a ∙ sym (homPresℤ· Q t (pos n)))
                    (presinv (snd Q) y) ∙ R.·InvR _)
                ∙ sym (B.·IdL _ ∙ cong B.inv (homPresℤ· pre t (pos n)
                  ∙ cong (pos n ℤ[ Z ]·_) z ∙ rUnitℤ· Z (pos n)) ∙ GroupTheory.inv1g Z))
              where
              y : fst P
              y = pos n ℤ[ P ]· t

      module FromRight (β : fst A) (live : ¬ (fst E β ≡ 1π' 21))
        (f : F) (e : ∣ inc ∘∙ f ∣₂ ≡ ∣ v ∘∙ α 12 ∣₂)
        (r : Right.Candidate) (shuffle : Shuffle β r)
        (x : fst G) (m : Start.Member f x) where
        private
          module Post = Natural.Post inc f (α 15) (degree 22 3) using (member)
          module Move = SameLeftClass (inc ∘∙ f) (v ∘∙ α 12) (α 15) (degree 22 3) using (member)
          i = π'∘∙Hom 23 inc
          t = fst shuffle
          abstract
            image : fst act (fst r) ≡ fst i x
            image = Read.independent (_ , From.member _ (snd r)) (_ , Move.member e _ (Post.member x m))

            lifted : ¬ (fst Q t ≡ 1π' 21)
            lifted j = live (sym (fst (snd shuffle)) ∙ cong (pos 80 ℤ[ D ]·_) j ∙ rUnitℤ· D (pos 80))

            zero-at : isInKer i x → isInKer pre t
            zero-at z = sym (snd (inverse 3 80 2 53 refl) Z _ (period _))
              ∙ cong (pos 2 ℤ[ Z ]·_) (snd (snd shuffle)
                ∙ cong B.inv (homPresℤ· act _ (pos 80)
                  ∙ cong (pos 80 ℤ[ Z ]·_) (image ∙ z) ∙ rUnitℤ· Z (pos 80)) ∙ GroupTheory.inv1g Z)
              ∙ rUnitℤ· Z (pos 2)

        abstract
          vanish : (y : fst G) → pos 3 ℤ[ G ]· y ≡ x → (w : fst P) → isInKer pre w
          vanish y p = generate t lifted (zero-at (cong (fst i) (sym p)
            ∙ homPresℤ· i y (pos 3) ∙ period _))
