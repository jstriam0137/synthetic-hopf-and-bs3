{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicKernelAdjustment where

-- For a simultaneous kernel of order two, a lift with sufficiently
-- long Hopf image supplies its involution. Subtracting a quarter of
-- that involution shortens other lifts without changing their doubled
-- suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At {G B Z : Group₀} (c : Comm G) (E : GroupHom G B) (H : GroupHom G Z)
  (joint : (u : fst G) → isInKer E u → isInKer H u → Period 2 G u)
  (m : fst G) (zero : isInKer H m)
  (cases : (u : fst G) → isInKer E u → Period 2 G u →
    T.∥ (u ≡ GroupStr.1g (snd G)) ⊎ (u ≡ m) ∥₁)
  (x : fst G) (short : Period 8 B (fst E x))
  (length : Period 16 Z (fst H x)) (long : ¬ Period 8 Z (fst H x)) where
  private
    module A = GroupStr (snd G)
    module V = GroupStr (snd B)
    scale : _ → GroupHom G G
    scale = Torsion.scale G c

    abstract
      short₈ : isInKer E (pos 8 ℤ[ G ]· x)
      short₈ = homPresℤ· E x (pos 8) ∙ short

  abstract
    short₁₆ : isInKer E (pos 16 ℤ[ G ]· x)
    short₁₆ = cong (fst E) (multiply G x 2 8)
      ∙ homPresℤ· E _ (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) short₈ ∙ rUnitℤ· B (pos 2)

    order : Period 32 G x
    order = multiply G x 2 16 ∙ joint _ short₁₆ (homPresℤ· H x (pos 16) ∙ length)

    exact : ¬ Period 16 G x
    exact p = T.rec Empty.isProp⊥ (λ where
      (inl t) → long (sym (homPresℤ· H x (pos 8)) ∙ cong (fst H) t ∙ pres1 (snd H))
      (inr t) → long (sym (homPresℤ· H x (pos 8)) ∙ cong (fst H) t ∙ zero))
      (cases _ short₈ (sym (multiply G x 2 8) ∙ p))

    midpoint : pos 16 ℤ[ G ]· x ≡ m
    midpoint = T.rec (A.is-set _ _) (λ where
      (inl t) → Empty.rec (exact t)
      (inr t) → t) (cases _ short₁₆ (sym (multiply G x 2 16) ∙ order))

  Adjusted : fst B → Type₀
  Adjusted a = Σ[ v ∈ fst G ] (Period 4 G v × (fst E (pos 2 ℤ[ G ]· v) ≡ pos 4 ℤ[ B ]· a))

  abstract
    select : (a : fst B) → Period 8 B a → (u : fst G) → isInKer H u →
      fst E u ≡ pos 2 ℤ[ B ]· a → Adjusted a
    select a t u h e = choose (T.rec (isProp⊎ (A.is-set _ _) (A.is-set _ _)
      (λ p q → exact (midpoint ∙ sym q ∙ p))) (λ r → r) (cases _ lookup (joint _ lookup vanish)))
      where
      lookup : isInKer E (pos 4 ℤ[ G ]· u)
      lookup = homPresℤ· E u (pos 4) ∙ cong (pos 4 ℤ[ B ]·_) e ∙ sym (multiply B a 4 2) ∙ t

      vanish : isInKer H (pos 4 ℤ[ G ]· u)
      vanish = homPresℤ· H u (pos 4) ∙ cong (pos 4 ℤ[ Z ]·_) h ∙ rUnitℤ· Z (pos 4)

      q : fst E (pos 2 ℤ[ G ]· u) ≡ pos 4 ℤ[ B ]· a
      q = homPresℤ· E u (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) e ∙ sym (multiply B a 2 2)

      d : fst G
      d = pos 4 ℤ[ G ]· x
      r : GroupHom G B
      r = compGroupHom (scale 2) E

      choose : (pos 4 ℤ[ G ]· u ≡ A.1g) ⊎ (pos 4 ℤ[ G ]· u ≡ m) → Adjusted a
      choose (inl p) = u , p , q
      choose (inr p) = u A.· A.inv d ,
        (pres· (snd (scale 4)) u _ ∙ cong₂ A._·_ (p ∙ sym midpoint ∙ multiply G x 4 4)
          (presinv (snd (scale 4)) d) ∙ A.·InvR _) ,
        (pres· (snd r) u _ ∙ cong₂ V._·_ q (presinv (snd r) d
          ∙ cong V.inv (cong (fst E) (sym (multiply G x 2 4)) ∙ short₈)
          ∙ sym (V.·IdL _) ∙ V.·InvR _) ∙ V.·IdR _)

    adjust : (a : fst B) → Period 8 B a → (u : fst G) → isInKer H u →
      fst E u ≡ pos 2 ℤ[ B ]· a → T.∥ Adjusted a ∥₁
    adjust a t u h e = T.∣ select a t u h e ∣₁
