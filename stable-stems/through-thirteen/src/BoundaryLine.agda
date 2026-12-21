{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BoundaryLine where

-- An n-element family in the image of d and a nonzero kernel
-- element account for a source of size 2n. We only need a finite
-- family bound on the source. Equality on the target is immaterial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import StemThree.BoundExhaustion using (exhausts)
open IsGroupHom

module At {n : ℕ} {G K : Group₀} (d : GroupHom G K) (small : Bound (2 · n) (fst G))
  (f : Fin n → fst K) (unique : {i j : Fin n} → f i ≡ f j → i ≡ j)
  (hit : (i : Fin n) → isInIm d (f i)) (q : fst G) (killed : isInKer d q)
  (twice : GroupStr._·_ (snd G) q q ≡ GroupStr.1g (snd G)) (live : ¬ (q ≡ GroupStr.1g (snd G))) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd K)
    u : Fin 2 → fst G
    u (0 , _) = A.1g
    u (1 , _) = q
    u (2 , ())
    zero : (a : Fin 2) → isInKer d (u a)
    zero (0 , _) = pres1 (snd d)
    zero (1 , _) = killed
    zero (2 , ())
    distinguish : (a b : Fin 2) → u a ≡ u b → a ≡ b
    distinguish (0 , _) (0 , _) p = refl
    distinguish (0 , _) (1 , _) p = Empty.rec (live (sym p))
    distinguish (1 , _) (0 , _) p = Empty.rec (live p)
    distinguish (1 , _) (1 , _) p = refl
    distinguish (2 , ()) _ p
    distinguish _ (2 , ()) p

    code : Iso (Fin (2 · n)) (Fin 2 × Fin n)
    code = invIso Iso-Fin×Fin-Fin·
    module With (s : (i : Fin n) → Σ[ a ∈ fst G ] fst d a ≡ f i) where
      value : Fin 2 × Fin n → fst G
      value (a , i) = u a A.· fst (s i)
      read : (z : Fin 2 × Fin n) → fst d (value z) ≡ f (snd z)
      read (a , i) = pres· (snd d) _ _ ∙ cong₂ B._·_ (zero a) (snd (s i)) ∙ B.·IdL _
      second : (x y : Fin 2 × Fin n) → fst d (value x) ≡ fst d (value y) → snd x ≡ snd y
      second x y p = unique {snd x} {snd y} (sym (read x) ∙ p ∙ read y)
      distinct : (x y : Fin 2 × Fin n) → value x ≡ value y → x ≡ y
      distinct x@(a , i) y@(b , j) p = ≡-× (distinguish a b (GroupTheory.·CancelR G (fst (s i))
        (p ∙ cong (λ z → value (b , z)) (sym r)))) r
        where r = second x y (cong (fst d) p)
      cover : (x : fst G) → T.∥ Σ[ z ∈ Fin 2 × Fin n ] value z ≡ x ∥₁
      cover x = T.map (λ { (k , p) → Iso.fun code k , p })
        (exhausts small (λ k → value (Iso.fun code k))
          (λ {i} {j} p → isoFunInjective code i j (distinct _ _ p)) x)

      cancel : (i j : Fin n) → i ≡ j → q A.· fst (s j) ≡ A.1g → q ≡ fst (s i)
      cancel i j l t = GroupTheory.·CancelL G q (twice ∙ sym t ∙ cong (λ z → q A.· fst (s z)) (sym l))
      combine : {x : fst G} (a b : Fin 2) (i j : Fin n) → i ≡ j → value (a , i) ≡ x → value (b , j) ≡ A.1g →
        T.∥ Σ[ c ∈ Fin 2 ] u c ≡ x ∥₁
      combine a (0 , _) i j l r t = T.∣ a , sym (A.·IdR _) ∙ cong (u a A.·_)
        (sym t ∙ A.·IdL _ ∙ cong (λ z → fst (s z)) (sym l)) ∙ r ∣₁
      combine (0 , _) (1 , _) i j l r t = T.∣ (1 , tt) , cancel i j l t ∙ sym (A.·IdL _) ∙ r ∣₁
      combine (1 , _) (1 , _) i j l r t = T.∣ (0 , tt) , sym t ∙ cong (λ z → q A.· fst (s z)) (sym l) ∙ r ∣₁
      combine (2 , ()) _ i j l r t
      combine _ (2 , ()) i j l r t
      relative : (x : fst G) → isInKer d x → T.∥ Σ[ a ∈ Fin 2 ] u a ≡ x ∥₁
      relative x p = T.rec2 T.squash₁ (λ { ((a , i) , r) ((b , j) , t) →
        let l = second (a , i) (b , j) (cong (fst d) r ∙ p ∙ sym (pres1 (snd d)) ∙ cong (fst d) (sym t))
        in combine {x} a b i j l r t })
        (cover x) (cover A.1g)

  abstract
    cases : (x : fst G) → isInKer d x → T.∥ (x ≡ A.1g) ⊎ (x ≡ q) ∥₁
    cases x p = T.rec T.squash₁ (λ s → T.map
      (λ { ((0 , _) , r) → inl (sym r) ; ((1 , _) , r) → inr (sym r) ; ((2 , ()) , _) })
      (With.relative s x p)) (finite-choice hit)
