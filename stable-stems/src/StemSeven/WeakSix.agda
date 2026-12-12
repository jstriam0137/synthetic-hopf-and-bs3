{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.WeakSix where

-- The ambiguity in the sixth stem matters only after postcomposition.
-- The quaternionic summand is killed by the fourth stem, so it suffices
-- to test the five-fold suspensions of π₉(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.LowerStableStems using (Fourth; Fifth; Sixth)
open import StemSeven.FourthThrough using (module At)
import StemSeven.JamesCoordinates as C

open import Cubical.Foundations.HLevels using (isPropΠ)
open import StemSeven.TwoLowerStems as TLS using (Five; Six; lift-six)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import StemSeven.FourthThrough as Up

Post = S₊∙ 8 →∙ S₊∙ 7
Last : Type₀
Last = (p : Post) (x : π' 14 (S₊∙ 8)) → isInKer (π'∘∙Hom 13 p) x
Nine : Type₀
Nine = (p : Post) (x : π' 9 (S₊∙ 3)) → isInKer (compGroupHom (At.E 2 8)
  (compGroupHom (Up.Four.E 9) (π'∘∙Hom 13 p))) x

module On (q : Map) (s : Chart q) where
  open C.On q s 8
  module U = GroupStr (snd A)
  module V = GroupStr (snd D)
  module W = GroupStr (snd (π'Gr 13 (S₊∙ 7)))
  H = Up.Four.E 9
  inc = Q.A→B 9
  open IsGroupHom
  private
    abstract
      via-q : Fourth → (p : Post) (b : π' 10 (S₊∙ 7)) →
        isInKer (π'∘∙Hom 13 p) (fst H (fst inc b))
      via-q c p b = T.rec (ST.squash₂ _ _) (λ { (a , d , eq) →
        cong (fst (π'∘∙Hom 13 p)) (sym eq)
        ∙ cong ST.∣_∣₂ (sym (∘∙-assoc p a d))
        ∙ cong (ST.map (_∘∙ d)) (isContr→isProp c ST.∣ p ∘∙ a ∣₂ (1π' 11))
        ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))) })
        (Up.Four.through 9 6 (fst inc b) (top b))
        where
        top : (v : π' 10 (S₊∙ 7)) → At.Via 3 9 6 (fst inc v)
        top = ST.elim (λ _ → isProp→isSet T.squash₁) λ v → T.∣ q , v , refl ∣₁

      factor : Fourth → Nine → (p : Post) (y : fst A) →
        isInKer (π'∘∙Hom 13 p) (fst H y)
      factor c n p y = T.rec (ST.squash₂ _ _) (λ { (b , eq) →
        sym same ∙ cong (fst h) (sym eq) ∙ via-q c p b })
        (Q.Ker-B→fib⊂Im-A→B 8 diff null)
        where
        h : GroupHom A (π'Gr 13 (S₊∙ 7))
        h = compGroupHom H (π'∘∙Hom 13 p)
        x : fst D₃
        x = fst (representative y)
        z : fst A
        z = fst E x
        diff : fst A
        diff = y U.· U.inv z
        null : isInKer ∂ diff
        null = pres· (snd ∂) y _ ∙ cong (fst ∂ y V.·_)
          (presinv (snd ∂) z ∙ cong V.inv (snd (representative y))) ∙ V.·InvR _
        same : fst h diff ≡ fst h y
        same = pres· (snd h) y _ ∙ cong (fst h y W.·_)
          (presinv (snd h) z ∙ cong W.inv (n p x)
            ∙ GroupTheory.inv1g (π'Gr 13 (S₊∙ 7))) ∙ W.·IdR _
  abstract
    result : Fourth → Nine → TLS.Four → Five → Six → Last
    result c n a b d p y = T.rec (ST.squash₂ _ _) (λ { (x , eq) →
      cong (fst (π'∘∙Hom 13 p)) (sym eq) ∙ factor c n p x }) (lift-six a b d y)
