{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryAscent where

-- Counting in the other direction. Distinct images can be
-- translated along a family seen by the next homomorphism.
open import Cubical.Foundations.Prelude
open import FiniteUpper using (large)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _+_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Discrete; Dec)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import ThreeByThree using (send; Period)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach; restricted; widen)
import FibreSelection
open IsGroupHom

Lower : {G : Group₀} → ℕ → Comm G → Type₀
Lower {G} m c = T.∥ Σ[ r ∈ ℕ ] Family m (fst (Torsion.group G c (2 ^ r))) ∥₁

private
  module Rows {H K : Group₀} (d : Comm H) (h : GroupHom H K) (m l r : ℕ)
    (b : Family m (fst H)) (p : (i : Fin m) → Period (2 ^ r) H (fst b i))
    (q : (i : Fin m) → isInKer h (fst b i)) (a : Family l (fst K))
    (v : (j : Fin l) → Σ[ x ∈ fst H ] (fst h x ≡ fst a j) × (Σ[ k ∈ ℕ ] Period (2 ^ k) H x)) where
    module A = GroupStr (snd H)
    module B = GroupStr (snd K)
    module I = Iso (Iso-Fin×Fin-Fin· {m} {l})
    k = large l (λ j → fst (snd (snd (v j))))
    t = r + fst k
    module T₀ = Torsion H d (2 ^ t)
    module X = GroupStr (snd T₀.group)
    row : Fin m → Fin l → fst T₀.group
    row i j = (fst b i , widen H r t ≤SumLeft _ (p i)) X.·
      (fst (v j) , widen H _ t (≤-trans (snd k j) ≤SumRight) _ (snd (snd (snd (v j)))))

    read : (i : Fin m) (j : Fin l) → fst h (fst (row i j)) ≡ fst a j
    read i j = pres· (snd h) _ _ ∙ cong₂ B._·_ (q i) (fst (snd (v j))) ∙ B.·IdL _

    unique : (i u : Fin m) (j w : Fin l) → row i j ≡ row u w → Path (Fin m × Fin l) (i , j) (u , w)
    unique i u j w e = ≡-× (snd b (GroupTheory.·CancelR H (fst (v w))
      (cong (λ z → fst (row i z)) (sym a₀) ∙ cong fst e))) a₀
      where a₀ = snd a (sym (read i j) ∙ cong (λ z → fst h (fst z)) e ∙ read u w)

    result : Family (m · l) (fst T₀.group)
    result = (λ i → row (fst (I.inv i)) (snd (I.inv i))) ,
      λ {i} {j} e → sym (I.sec i) ∙ cong I.fun (unique _ _ _ _ e) ∙ I.sec j

module _ {G H K : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H) (h : GroupHom H K)
  (vanish : (x : fst G) → isInKer h (fst f x)) (n m l : ℕ)
  (bound : (r : ℕ) → Bound n (Ker (restricted c f r))) where
  private
    module A (r : ℕ) = Torsion G c (2 ^ r)
    Compare = (r : ℕ) (x y : fst (A.group r)) → Dec (fst f (fst x) ≡ fst f (fst y))

  abstract
    through : Compare → Lower {G} (n · m) c →
      (a : Family l (fst K)) → ((i : Fin l) → Reach h (fst a i)) → Lower {H} (m · l) d
    through eq lower a reach = T.map2 (λ { (r , u) v → result r u v }) lower
      (finite-choice {l = l} {P = Lifts} reach)
      where
      Lifts : Fin l → Type₀
      Lifts i = Σ[ x ∈ fst H ] (fst h x ≡ fst a i) × (Σ[ k ∈ ℕ ] Period (2 ^ k) H x)

      result : (r : ℕ) → Family (n · m) (fst (A.group r)) → ((i : Fin l) → Lifts i)
        → Σ[ t ∈ ℕ ] Family (m · l) (fst (Torsion.group H d (2 ^ t)))
      result r u v = let
        w , inject = FibreSelection.At.choose (restricted c f r) n m (bound r) u
          (λ i j → eq r (fst u i) (fst u j))
        b : Family m (fst H)
        b = (λ i → fst f (fst (fst u (w i)))) , λ {i} {j} → inject i j
        module R = Rows d h m l r b
          (λ i → send {n = 2 ^ r} f _ (snd (fst u (w i)))) (λ i → vanish _) a v
        in R.t , R.result

    advance : Discrete (fst H) → Lower {G} (n · m) c →
      (a : Family l (fst K)) → ((i : Fin l) → Reach h (fst a i)) → Lower {H} (m · l) d
    advance dec = through (λ _ _ _ → dec _ _)
