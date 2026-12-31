{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KernelLabels where

-- A lower bound on the number of cosets is an upper bound on the
-- kernel. We translate a finite list by representatives and compress
-- one row, so no finite enumeration or decidable equality is required.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)

private module KernelRows where
  -- Given a finite array with disjoint label sets on the rows,
  -- at least one row uses at most the average number of labels.
  -- Equality is tested only on labels, never in the labelled type.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; ·-suc; +-suc)
  open import Cubical.Data.Fin.Base using (Fin; fsuc; any?)
  open import Cubical.Data.Fin.Properties using (discreteFin; fsuc-inj; pigeonhole; Iso-Fin×Fin-Fin·)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Sigma using (_×_; ≡-×)
  open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
  import Cubical.Data.Empty as Empty
  open import StemThree.FiniteFamilyBound using (Labels)

  private
    neg : {A : Type₀} → Dec A → Dec (¬ A)
    neg (yes p) = no (λ q → q p)
    neg (no f) = yes f

    module Scan {l r : ℕ} (f : Fin l → Fin r) where
      List : ℕ → Type₀
      List n = Σ[ v ∈ (Fin n → Fin l) ] ((i j : Fin n) → f (v i) ≡ f (v j) → i ≡ j)

      module More (n : ℕ) (u : List n) where
        v = fst u
        Seen : Fin l → Type₀
        Seen x = Σ[ i ∈ Fin n ] f (v i) ≡ f x
        test : (x : Fin l) → Dec (Seen x)
        test x = any? {n = n} (λ i → discreteFin (f (v i)) (f x))
        force : (x : Fin l) → ¬ (¬ Seen x) → Seen x
        force x p with test x
        ... | yes t = t
        ... | no t = Empty.rec (p t)

        add : (x : Fin l) → ¬ Seen x → List (suc n)
        add x t = w , unique
          where
          w : Fin (suc n) → Fin l
          w (zero , tt) = x
          w (suc i , p) = v (i , p)
          unique : (i j : Fin (suc n)) → f (w i) ≡ f (w j) → i ≡ j
          unique (zero , tt) (zero , tt) _ = refl
          unique (zero , tt) (suc j , q) p = Empty.rec (t ((j , q) , sym p))
          unique (suc i , q) (zero , tt) p = Empty.rec (t ((i , q) , p))
          unique (suc i , p) (suc j , q) e = cong fsuc (snd u (i , p) (j , q) e)

        next : Labels n f ⊎ List (suc n)
        next with any? {n = l} {P = λ x → ¬ Seen x} (λ x → neg (test x))
        ... | yes (x , t) = inr (add x t)
        ... | no miss = inl ((λ x → fst (a x)) , λ i j p →
          sym (snd (a i)) ∙ cong (λ z → f (v z)) p ∙ snd (a j))
          where
          a : (x : Fin l) → Seen x
          a x = force x (λ t → miss (x , t))

      split : (n : ℕ) → Labels n f ⊎ List (suc n)
      split zero = More.next zero ((λ ()) , λ ())
      split (suc n) with split n
      ... | inl (v , t) = inl ((λ x → fsuc (v x)) , λ i j p →
        t i j (fsuc-inj {n} {v i} {v j} p))
      ... | inr u = More.next (suc n) u

  module At (m n l : ℕ) (a : Fin (suc m) → Fin l → Fin (suc m · n))
    (apart : (i j : Fin (suc m)) (x y : Fin l) → a i x ≡ a j y → i ≡ j) where
    private
      module I = Iso (Iso-Fin×Fin-Fin· {suc m} {suc n})

      test : (i : Fin (suc m)) → Dec (Labels n (a i))
      test i with Scan.split (a i) n
      ... | inl v = yes v
      ... | inr (v , t) = no λ { (g , r) →
        let x , y , d , e = pigeonhole {m = n} {n = suc n} (0 , refl) (λ j → g (v j))
        in d (t x y (r (v x) (v y) e)) }

      full : (i : Fin (suc m)) → ¬ Labels n (a i) → Scan.List (a i) (suc n)
      full i p with Scan.split (a i) n
      ... | inl v = Empty.rec (p v)
      ... | inr u = u

      module All (p : ¬ (Σ[ i ∈ Fin (suc m) ] Labels n (a i))) where
        row : (i : Fin (suc m)) → Scan.List (a i) (suc n)
        row i = full i (λ v → p (i , v))
        label : Fin (suc m) × Fin (suc n) → Fin (suc m · n)
        label (i , j) = a i (fst (row i) j)
        unique : (x y : Fin (suc m) × Fin (suc n)) → label x ≡ label y → x ≡ y
        unique (i , x) (j , y) e = ≡-× r (snd (row j) x y
          (cong (λ k → label (k , x)) (sym r) ∙ e))
          where r = apart i j (fst (row i) x) (fst (row j) y) e

        impossible : Empty.⊥
        impossible = let i , j , d , e = pigeonhole {m = suc m · n} {n = suc m · suc n}
                            (m , +-suc m _ ∙ sym (·-suc (suc m) n)) (λ k → label (I.inv k))
          in d (sym (I.sec i) ∙ cong I.fun (unique (I.inv i) (I.inv j) e) ∙ I.sec j)

    abstract
      compress : Σ[ i ∈ Fin (suc m) ] Labels n (a i)
      compress with any? {n = suc m} test
      ... | yes u = u
      ... | no p = Empty.rec (All.impossible p)

open import FiniteUpper using (large)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _+_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fsuc)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; Labels; finite-choice; isPropBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import FiniteKernelLift using (Family)

open IsGroupHom

private
  module Row {G H : Group₀} (h : GroupHom G H) (m n : ℕ) (a : Family (suc m) (fst H))
    (s : (i : Fin (suc m)) → Σ[ x ∈ fst G ] fst h x ≡ fst a i)
    (l : ℕ) (f : Fin l → Ker h) where
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module I = Iso (Iso-Fin×Fin-Fin· {suc m} {l})

    row : Fin (suc m) → Fin l → fst G
    row i x = fst (s i) A.· fst (f x)
    read : (i : Fin (suc m)) (x : Fin l) → fst h (row i x) ≡ fst a i
    read i x = pres· (snd h) _ _ ∙ cong₂ B._·_ (snd (s i)) (snd (f x)) ∙ B.·IdR _
    all : Fin (suc m · l) → fst G
    all i = row (fst (I.inv i)) (snd (I.inv i))

    module Label (t : Labels (suc m · n) all) where
      lab : Fin (suc m) → Fin l → Fin (suc m · n)
      lab i x = fst t (I.fun (i , x))
      recover : (i j : Fin (suc m)) (x y : Fin l) → lab i x ≡ lab j y → row i x ≡ row j y
      recover i j x y p = sym (cong (λ u → row (fst u) (snd u)) (I.ret (i , x)))
        ∙ snd t (I.fun (i , x)) (I.fun (j , y)) p
        ∙ cong (λ u → row (fst u) (snd u)) (I.ret (j , y))

      apart : (i j : Fin (suc m)) (x y : Fin l) → lab i x ≡ lab j y → i ≡ j
      apart i j x y p = snd a (sym (read i x) ∙ cong (fst h) (recover i j x y p) ∙ read j y)

      result : Labels n f
      result = let i , v , t = KernelRows.At.compress m n l lab apart
        in v , λ x y p → kerGroup≡ h (GroupTheory.·CancelL G (fst (s i))
          (recover i i x y (t x y p)))

abstract
  bound : {G H : Group₀} (h : GroupHom G H) (m n : ℕ) → Bound (suc m · n) (fst G) →
    (a : Family (suc m) (fst H)) → ((i : Fin (suc m)) → isInIm h (fst a i)) → Bound n (Ker h)
  bound {G} h m n small a hit l f = T.rec T.squash₁ (λ s →
    T.map (Row.Label.result h m n a s l f) (small (suc m · l) (Row.all h m n a s l f)))
    (finite-choice {l = suc m} {P = λ i → Σ[ x ∈ fst G ] fst h x ≡ fst a i} hit)

restricted : {G H : Group₀} (c : Comm G) (h : GroupHom G H) (r : ℕ) →
  GroupHom (Torsion.group G c (2 ^ r)) H
restricted c h r = (λ x → fst h (fst x)) , makeIsGroupHom (λ x y → pres· (snd h) (fst x) (fst y))

Reach : {G H : Group₀} (h : GroupHom G H) → fst H → Type₀
Reach {G} h y = T.∥ Σ[ x ∈ fst G ] (fst h x ≡ y) × (Σ[ k ∈ ℕ ] Period (2 ^ k) G x) ∥₁

private
  up : (G : Group₀) (m k : ℕ) (x : fst G) → Period (2 ^ k) G x → Period (2 ^ (m + k)) G x
  up G zero k x t = t
  up G (suc m) k x t = multiply G x 2 (2 ^ (m + k)) ∙ cong (pos 2 ℤ[ G ]·_) (up G m k x t)
    ∙ rUnitℤ· G (pos 2)

abstract
  widen : (G : Group₀) (k r : ℕ) → k ≤ r → (x : fst G) → Period (2 ^ k) G x → Period (2 ^ r) G x
  widen G k r (m , p) x t = subst (λ u → Period (2 ^ u) G x) p (up G m k x t)

  binary : {G H : Group₀} (c : Comm G) (h : GroupHom G H) (m n : ℕ) →
    ((r : ℕ) → Bound (suc m · n) (fst (Torsion.group G c (2 ^ r)))) →
    (a : Family (suc m) (fst H)) → ((i : Fin (suc m)) → Reach h (fst a i)) →
    (r : ℕ) → Bound n (Ker (restricted c h r))
  binary {G} c h m n small a hit r = T.rec (isPropBound _ _) given
    (finite-choice {l = suc m} {P = λ i → Σ[ x ∈ fst G ] (fst h x ≡ fst a i) ×
      (Σ[ k ∈ ℕ ] Period (2 ^ k) G x)} hit)
    where
    given : ((i : Fin (suc m)) → Σ[ x ∈ fst G ] (fst h x ≡ fst a i) ×
      (Σ[ k ∈ ℕ ] Period (2 ^ k) G x)) → Bound n (Ker (restricted c h r))
    given s l f = T.map (λ { (v , t) → v , λ i j p → kerGroup≡ (restricted c h r)
        (kerGroup≡ (Torsion.scale G c (2 ^ r)) (cong (λ w → fst (fst w)) (t i j p))) })
      (bound (restricted c h top) m n (small top) a lifts l (λ j → let x , u = f j
        in (fst x , widen G r top ≤SumLeft (fst x) (snd x)) , u))
      where
      k : Fin (suc m) → ℕ
      k i = fst (snd (snd (s i)))
      d : Σ[ v ∈ ℕ ] ((i : Fin (suc m)) → k i ≤ v)
      d = large (suc m) k
      top : ℕ
      top = r + fst d
      lifts : (i : Fin (suc m)) → isInIm (restricted c h top) (fst a i)
      lifts i = let x , e , j , p = s i in
        T.∣ (x , widen G j top (≤-trans (snd d i) ≤SumRight) x p) , e ∣₁
