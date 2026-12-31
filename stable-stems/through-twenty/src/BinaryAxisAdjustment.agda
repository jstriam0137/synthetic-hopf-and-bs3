{-# OPTIONS --safe --cubical --guardedness #-}
module BinaryAxisAdjustment where

-- Two successive kernels of size at most two. If a binary
-- coordinate detects the first kernel and vanishes on a class y,
-- then 2y lies in the second kernel. When that double is nonzero
-- it corrects the order of the class detected by the coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import StemSeven.TorsionTransfer using (Comm)
open import DyadicPowers using (module Op; module At)
import SmallKernel
import DivisibleKernel
open IsGroupHom

module Along {A B C R : Group₀} (comm : Comm A)
  (p : GroupHom A B) (q : GroupHom B C) (r : GroupHom A R)
  (small : SmallKernel.For.Small p) (few : SmallKernel.For.Small q)
  (kills : (u : fst A) → isInKer p u → Op.twice A u ≡ Op.1g A)
  (zero : (v : fst B) → isInKer q v → Op.twice B v ≡ Op.1g B)
  (invisible : (u : fst A) → isInKer p u → isInKer r u) where
  module U = GroupStr (snd A)
  module H = GroupStr (snd R)
  module P = At (Group→AbGroup A comm)
  double = Op.twice A
  Mark : fst A → Type
  Mark z = (¬ isInKer r z) × (double z ≡ U.1g)

  module Given (x : fst A) (live : ¬ isInKer r x) (early : isInKer q (fst p x))
    (y : fst A) (off : isInKer r y) (late : isInKer q (fst p (double y))) where
    private
      abstract
        same : fst p x ≡ fst p (double y) → Empty.⊥
        same e = live (DivisibleKernel.Compare.equal p r invisible x (double y) e
          ∙ pres· (snd r) y y ∙ cong₂ H._·_ off off ∙ H.·IdR _)

        kernel : isInKer p (double y)
        kernel = T.rec (isPropIsInKer p _) (λ where
          (inl h) → Empty.rec (live (invisible _ h))
          (inr (inl h)) → h
          (inr (inr h)) → Empty.rec (same h)) (few (fst p x) (fst p (double y)) early late)

        twice : isInKer p (double x)
        twice = pres· (snd p) x x ∙ zero _ early

        move : double x ≡ double y → Mark (x U.· U.inv y)
        move e = (λ h → live (sym (H.·IdR _) ∙ cong (fst r x H.·_)
          (sym (sym (pres· (snd r) y (U.inv y)) ∙ cong (fst r) (U.·InvR _) ∙ pres1 (snd r)) ∙
           cong (H._· fst r (U.inv y)) off ∙ H.·IdL _) ∙ sym (pres· (snd r) x (U.inv y)) ∙ h))
          , pres· (snd (P.mul 1)) x (U.inv y)
            ∙ cong₂ U._·_ e (presinv (snd (P.mul 1)) y) ∙ U.·InvR _

    abstract
      four : double (double y) ≡ U.1g
      four = kills _ kernel

      choose : ¬ (double y ≡ U.1g) → T.∥ Σ[ z ∈ fst A ] Mark z ∥₁
      choose h = T.rec T.squash₁ (λ where
        (inl e) → T.∣ x , live , e ∣₁
        (inr (inl e)) → Empty.rec (h e)
        (inr (inr e)) → T.∣ x U.· U.inv y , move e ∣₁) (small (double x) (double y) twice kernel)
