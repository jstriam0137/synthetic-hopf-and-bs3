{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteKernelOrder where

-- For a surjection between enumerated groups, count the kernel
-- by translating all fibres. The choice of representatives stays
-- inside a proposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.SumFin using (SumFin≃Fin)
open import Cubical.Data.Nat using (ℕ; suc; _·_; inj-·sm)
open import Cubical.Data.Fin using (Fin; Fin-inj; factorEquiv)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.Sigma using (_×_; ≡-×; ≃-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open IsGroupHom

module Along {G H : Group₀} (f : GroupHom G H) (onto : isSurjective f)
  {m n : ℕ} (a : Fin (m · suc n) ≃ fst G) (b : Fin (suc n) ≃ fst H) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

    Lifts = (i : Fin (suc n)) → Σ[ x ∈ fst G ] fst f x ≡ fst b i
    lifts : T.∥ Lifts ∥₁
    lifts = finite-choice {l = suc n} {P = λ i → Σ[ x ∈ fst G ] fst f x ≡ fst b i}
      (λ i → onto (fst b i))

    module Split (s : Lifts) where
      v : fst H → fst G
      v x = fst (s (invEq b x))
      law : (x : fst H) → fst f (v x) ≡ x
      law x = snd (s (invEq b x)) ∙ secEq b x

      send : Ker f × fst H → fst G
      send (x , y) = fst x A.· v y
      read : (x : Ker f) (y : fst H) → fst f (send (x , y)) ≡ y
      read x y = pres· (snd f) _ _ ∙ cong₂ B._·_ (snd x) (law y) ∙ B.·IdL _

      back : fst G → Ker f × fst H
      back x = (x A.· A.inv (v y) , pres· (snd f) _ _
        ∙ cong (y B.·_) (presinv (snd f) _ ∙ cong B.inv (law y))
        ∙ B.·InvR y) , y where y = fst f x
      sec : (x : fst G) → send (back x) ≡ x
      sec x = sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL _) ∙ A.·IdR _
      ret : (z : Ker f × fst H) → back (send z) ≡ z
      ret (x , y) = ≡-× (kerGroup≡ f (cong (λ w → send (x , y) A.· A.inv (v w)) (read x y)
        ∙ sym (A.·Assoc _ _ _) ∙ cong (fst x A.·_) (A.·InvR _) ∙ A.·IdR _)) (read x y)

      chart : Ker f × fst H ≃ fst G
      chart = isoToEquiv (iso send back sec ret)

    finite : isFinSet (Ker f)
    finite = isFinSetFiber (fst G , m · suc n , T.∣ invEquiv (compEquiv (SumFin≃Fin _) a) ∣₁)
      (fst H , suc n , T.∣ invEquiv (compEquiv (SumFin≃Fin _) b) ∣₁) (fst f) B.1g

    order : (s : Lifts) (r : ℕ) → Ker f ≃ Fin r → r ≡ m
    order s r u = inj-·sm {r} {n} {m} (Fin-inj _ _
      (ua (compEquiv (invEquiv factorEquiv)
        (compEquiv (≃-× (invEquiv u) b) (compEquiv (Split.chart s) (invEquiv a))))))

  abstract
    bound : Bound m (Ker f)
    bound = T.rec2 (isPropBound _ _) (λ s e → subst (λ l → Bound l (Ker f))
      (order s (fst finite) e) (equivalence-bound (invEquiv e) (fin-bound _))) lifts (T.map (λ e → compEquiv e (SumFin≃Fin _)) (snd finite))
