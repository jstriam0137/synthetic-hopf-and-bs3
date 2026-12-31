{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSeventeenAction where

-- The stable ν-action on π₂₀(S³) can be tested at S²². The
-- suspension through S⁹ ensures that no odd torsion remains.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import SuspensionComposition using (iterate; raise; module Post)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; idGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (send; Period)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
open import ReadSuspensions using (on-map)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

X = π'Gr 41 (S₊∙ 22)
up = iterate 19 2 22
G = π'Gr 19 (S₊∙ 3)
Y = π'Gr 25 (S₊∙ 9)
j = compGroupHom (π'∘∙Hom 18 HopfMap) (suspMapπ'Hom 18)
a₃ = suspMap 2 HopfMap

module At (v : S₊∙ 25 →∙ S₊∙ 22) where
  post = π'∘∙Hom 41 v
  product = compGroupHom up post
  private
    next = compGroupHom (iterate 25 8 16) post
    module A = GroupStr (snd X)
    module B = GroupStr (snd G)
  module With (two : (x : fst Y) → Period 2 Y x) where
    abstract
      odd : (x : fst G) → fst product (pos 3 ℤ[ G ]· x) ≡ fst product x
      odd x = Cubical.Algebra.Group.ZAction.homPresℤ· product x (pos 3)
        ∙ cong (fst product x A.·_) (cong (pos 2 ℤ[ X ]·_)
          (cong (fst post) (I.Classes.unpack 41 24 _ _ (split 19 2 6 16 x)))
          ∙ send {n = 2} next _ (two (fst (iterate 19 2 6) x))) ∙ A.·IdR _

      detects : (x : fst G) → Period 3 X (fst product (B.inv x)) → isInKer product x
      detects x p = GroupTheory.·CancelL X (A.inv (fst product x))
        (A.·InvL _ ∙ sym p ∙ sym (Cubical.Algebra.Group.ZAction.homPresℤ· product (B.inv x) (pos 3))
          ∙ odd (B.inv x) ∙ presinv (snd product) x ∙ sym (A.·IdR _))

  abstract
    eta : isContr (π' 26 (S₊∙ 22)) → (u : π' 19 (S₊∙ 3)) → isInKer product (fst j u)
    eta four = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let a = suspMap 18 g
          h = raise 18 2 22 g
          pre = Pre.With.At.by h (S₊∙ 22)
      in cong (fst product) (cong ∣_∣₂ (suspend-composite-at 2 18 HopfMap g))
        ∙ cong (fst post) (Post.natural 19 3 2 a₃ 22 ∣ a ∣₂
          ∙ cong (fst (π'∘∙Hom 41 (raise 3 2 22 a₃))) (on-map 19 3 22 a ∙ cong ∣_∣₂
            (sym (I.Maps.unpack 41 25 _ _ (I.combine 18 2 1 22 g)))))
        ∙ cong ∣_∣₂ (sym (∘∙-assoc v (raise 3 2 22 a₃) (suspMap 40 h)))
        ∙ cong (fst pre) (isContr→isProp four ∣ v ∘∙ raise 3 2 22 a₃ ∣₂ (1π' 26))
        ∙ pres1 (snd pre)
