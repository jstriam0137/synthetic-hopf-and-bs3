{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicSeparation where

-- A cyclic image of exponent three that is not contained in a
-- given subgroup injects and meets the subgroup trivially.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open IsGroupHom

C = ℤGroup/ 3

module At {A B X Y : Group₀} (k : GroupHom A X) (p : GroupHom B X)
    (h : GroupHom X Y) (exact : (x : fst X) → isInKer h x → isInIm k x)
    (x : fst X) (outside : ¬ isInIm p x) (hit : isInIm (compGroupHom p h) (fst h x)) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    module X = GroupStr (snd X)
    module Y = GroupStr (snd Y)

    abstract
      contained : ((v : fst A) → isInIm p (fst k v)) → Empty.⊥
      contained sub = outside (T.rec T.squash₁ (λ { (b , t) →
        let y = fst p b
            z = x X.· X.inv y
        in T.rec T.squash₁ (λ { (v , q) → T.map
          (λ { (d , r) → d B.· b , pres· (snd p) d b ∙ cong (X._· y) (r ∙ q)
            ∙ sym (X.·Assoc x (X.inv y) y) ∙ cong (x X.·_) (X.·InvL y) ∙ X.·IdR x }) (sub v) })
          (exact z (pres· (snd h) _ _ ∙ cong (fst h x Y.·_)
            (presinv (snd h) _ ∙ cong Y.inv t) ∙ Y.·InvR _)) }) hit)

  module By (g : GroupHom C A) (onto : isSurjective g) where
    private
      f = compGroupHom g k
      abstract
        square : (i j : fst C) → isInIm p (fst f i) → isInIm p (fst f j)
          → isInIm p (fst f (GroupStr._·_ (snd C) i j))
        square i j a b = T.rec T.squash₁ (λ { (d , t) → T.map
          (λ { (v , q) → d B.· v , pres· (snd p) d v ∙ cong₂ X._·_ t q
            ∙ sym (pres· (snd f) i j) }) b }) a

        one : ¬ isInIm p (fst f (1 , tt))
        one live = contained (λ v → T.rec T.squash₁ (λ { (i , t) →
          subst (λ u → isInIm p (fst k u)) t (all i) }) (onto v))
          where
          all : (i : fst C) → isInIm p (fst f i)
          all (0 , _) = T.∣ B.1g , pres1 (snd p) ∙ sym (pres1 (snd f)) ∣₁
          all (1 , _) = live
          all (2 , _) = square (1 , tt) (1 , tt) live live
          all (suc (suc (suc _)) , ())

        separate : (i : fst C) → isInIm p (fst f i) → i ≡ (0 , tt)
        separate (0 , _) _ = refl
        separate (1 , _) a = Empty.rec (one a)
        separate (2 , _) a = Empty.rec (one (square (2 , tt) (2 , tt) a a))
        separate (suc (suc (suc _)) , ())

    abstract
      chart : GroupEquiv C A
      chart = BijectionIsoToGroupEquiv (record { fun = g ; inj = λ i t →
        separate i T.∣ B.1g , pres1 (snd p) ∙ sym (cong (fst k) t ∙ pres1 (snd k)) ∣₁ ; surj = onto })

      trivial : (v : fst A) → isInIm p (fst k v) → v ≡ A.1g
      trivial v im = T.rec (A.is-set _ _) (λ { (i , t) →
        sym t ∙ cong (fst g) (separate i (subst (λ u → isInIm p (fst k u)) (sym t) im))
          ∙ pres1 (snd g) }) (onto v)

      inject : isInjective k
      inject v t = trivial v T.∣ B.1g , pres1 (snd p) ∙ sym t ∣₁

      preserve : (b : fst B) → isInKer h (fst p b) → isInKer p b
      preserve b r = T.rec (X.is-set _ _) (λ { (v , t) → sym t
          ∙ cong (fst k) (trivial v T.∣ b , sym t ∣₁) ∙ pres1 (snd k) })
        (exact _ r)
