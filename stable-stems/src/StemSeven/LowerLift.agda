{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowerLift where

-- The contribution of the quaternionic line to the fifth stem
-- is zero, and its contribution to the sixth stem factors through S¹¹.
-- Remaining input at S³ is isolated in dimensions eight and nine.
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
open import StemSeven.FourthThrough using (module At; module Four; kill; post; raise; nine)
import StemSeven.JamesCoordinates as C

Eight : Type₀
Eight = (x : π' 8 (S₊∙ 3)) → At.Via 2 7 6 x

Nine : Type₀
Nine = (x : π' 9 (S₊∙ 3)) → isInKer (compGroupHom (At.E 2 8) (At.E 3 9)) x

module On (q : Map) (s : Chart q) where
  private
    module In (n : ℕ) where
      open C.On q s n
      module U = GroupStr (snd A)
      module V = GroupStr (snd D)
      module W = GroupStr (snd (π'Gr (5 + n) (S₊∙ 8)))
      H = Four.E (suc n)
      p = Q.A→B (suc n)
      open IsGroupHom

      abstract
        factor : ((x : fst D₃) → isInKer H (fst E x)) → (y : fst A) →
          T.∥ Σ[ b ∈ π' (2 + n) (S₊∙ 7) ] fst H (fst p b) ≡ fst H y ∥₁
        factor low y = T.map (λ { (b , r) → b , cong (fst H) r ∙ same })
          (Q.Ker-B→fib⊂Im-A→B n diff null)
          where
          x : fst D₃
          x = fst (representative y)
          z : fst A
          z = fst E x
          diff : fst A
          diff = y U.· U.inv z
          null : isInKer ∂ diff
          null = pres· (snd ∂) y _ ∙ cong (fst ∂ y V.·_)
            (presinv (snd ∂) z ∙ cong V.inv (snd (representative y))) ∙ V.·InvR _
          same : fst H diff ≡ fst H y
          same = pres· (snd H) y _ ∙ cong (fst H y W.·_)
            (presinv (snd H) z ∙ cong W.inv (low x)
              ∙ GroupTheory.inv1g (π'Gr (5 + n) (S₊∙ 8))) ∙ W.·IdR _

    module A = In 7
    module B = In 8
    tail = compGroupHom (At.E 4 10) (compGroupHom (At.E 5 11) (At.E 6 12))

    abstract
      top : (b : π' 10 (S₊∙ 7)) → At.Via 3 9 6 (fst B.p b)
      top = ST.elim (λ _ → isProp→isSet T.squash₁) λ b → T.∣ q , b , refl ∣₁

      vanish : Fourth → Eight → (x : π' 9 (S₊∙ 4)) → isInKer (Four.E 8) x
      vanish four e x = T.rec (ST.squash₂ _ _) (λ { (b , r) →
        sym r ∙ kill four _ (post 6 8 7 3 q b (nine b)) })
        (A.factor (λ y → kill four _ (raise 2 7 6 y (e y))) x)

      through : Nine → (x : π' 10 (S₊∙ 4)) → At.Via 7 13 10 (fst (Four.E 9) x)
      through n x = T.rec T.squash₁ (λ { (b , r) →
        subst (At.Via 7 13 10) r (Four.through 9 6 _ (top b)) })
        (B.factor (λ y → cong (fst tail) (n y) ∙ IsGroupHom.pres1 (snd tail)) x)

  abstract
    fifth : Fourth → Eight → isSurjective (Four.E 8) → Fifth
    fifth four e onto = 1π' 13 , λ y → T.rec (ST.squash₂ _ _)
      (λ { (x , r) → sym (vanish four e x) ∙ r }) (onto y)

    sixth : Nine → isSurjective (Four.E 9) → Sixth
    sixth n onto y = T.rec T.squash₁
      (λ { (x , r) → subst (At.Via 7 13 10) r (through n x) }) (onto y)

