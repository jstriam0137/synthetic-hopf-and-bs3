{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryReach where

-- A lift of finite order can be replaced by one of 2-power order
-- if its projection has 2-power order. Only the order of this one
-- lift is needed, with no known prime factorization.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; _+_; zero; suc; _·_; _^_; ·-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤SumRight; ≤-refl; ≤-trans; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse; compose)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import KernelLabels using (Reach; widen; restricted)
open import PrimaryHeight using (cancel)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
import Cubical.Algebra.Group.Subgroup
import SmallPrimeTest as Test
open IsGroupHom

private
  module A = Test.Arithmetic
  power : (n : ℕ) → Inverse n 2 → (r : ℕ) → Inverse n (2 ^ r)
  power n t zero = inverse n 1 1 0 refl
  power n t (suc r) = compose t (power n t r)

module For {G H : Group₀} (c : Comm G) (h : GroupHom G H)
  (r : ℕ) (x : fst G) (killed : Period (2 ^ r) H (fst h x)) where
  private
    module B = GroupStr (snd G)
    module C = GroupStr (snd H)
    Y = Reach h (fst h x)
    scale = Torsion.scale G c
    v : ℕ → fst G
    v k = fst (scale (2 ^ k)) x
    abstract
      remove : (k n : ℕ) → Period n G (v k) → Inverse n (2 ^ r) → Y
      remove k n p (i , t) = T.∣ x B.· B.inv z , image , k , order ∣₁
        where
        z : fst G
        z = pos i ℤ[ G ]· (pos (2 ^ r) ℤ[ G ]· x)
        image : fst h (x B.· B.inv z) ≡ fst h x
        image = pres· (snd h) x _ ∙ cong (fst h x C.·_) (presinv (snd h) z
          ∙ cong C.inv (homPresℤ· h _ (pos i)
            ∙ cong (pos i ℤ[ H ]·_) (homPresℤ· h x (pos (2 ^ r)) ∙ killed)
            ∙ rUnitℤ· H (pos i)) ∙ sym (C.·IdL _) ∙ C.·InvR _) ∙ C.·IdR _
        order : Period (2 ^ k) G (x B.· B.inv z)
        order = pres· (snd s) x _ ∙ cong (v k B.·_) (presinv (snd s) z
          ∙ cong B.inv (homPresℤ· s _ (pos i)
            ∙ cong (pos i ℤ[ G ]·_) (homPresℤ· s x (pos (2 ^ r)))
            ∙ t G (v k) p)) ∙ B.·InvR _
          where
          s : GroupHom G G
          s = scale (2 ^ k)

    find : (m n k : ℕ) → suc n ≤ m → Period (suc n) G (v k) → Y
    find zero n k le _ = Empty.rec (¬-<-zero le)
    find (suc m) n k le p with A.result 2 n (A.two n)
    ... | inl (j , d , e) = find m j (suc k) (≤-trans d (pred-≤-pred le))
      (cong (pos (suc j) ℤ[ G ]·_) (multiply G x 2 (2 ^ k))
        ∙ sym (multiply G (v k) (suc j) 2)
        ∙ cong (λ z → pos z ℤ[ G ]· v k) (sym e) ∙ p)
    ... | inr t = remove k (suc n) p (power (suc n) t r)

  abstract
    lift : (n : ℕ) → Period (suc n) G x → Reach h (fst h x)
    lift n p = find (suc n) n 0 ≤-refl (cong (pos (suc n) ℤ[ G ]·_) (B.·IdR x) ∙ p)

abstract
  lift : {G H : Group₀} (c : Comm G) (h : GroupHom G H) (r : ℕ) (y : fst H) →
    Period (2 ^ r) H y → isInIm h y → T.∥ Σ[ n ∈ ℕ ] Killed (suc n) G ∥₁ → Reach h y
  lift {G} {H} c h r y p hit finite = T.rec2 T.squash₁ (λ { (x , q) (n , t) →
    subst (Reach h) q (For.lift c h r x (subst (Period (2 ^ r) H) (sym q) p) n (t x)) }) hit finite

-- With an odd exponent in the kernel, comparison is faithful
-- on the union of all binary torsion subgroups.
module OddKernel {G H : Group₀} (c : Comm G) (f : GroupHom G H)
  (n : ℕ) (u : Inverse n 2) (k : (x : fst G) → isInKer f x → Period n G x) where
  private
    abstract
      mono : (r : ℕ) → isInjective (restricted c f r)
      mono r (x , p) q = Cubical.Algebra.Group.Subgroup.kerGroup≡ (Torsion.scale G c (2 ^ r))
        (cancel {G} n (2 ^ r) (power n u r) x (k x q) p)

  abstract
    agree : (r s : ℕ) (x y : fst G) → Period (2 ^ r) G x → Period (2 ^ s) G y →
      fst f x ≡ fst f y → x ≡ y
    agree r s x y p q t = cong fst (isInjective→isMono (restricted c f (r + s)) (mono (r + s))
      {x = x , widen G r (r + s) ≤SumLeft x p} {y = y , widen G s (r + s) ≤SumRight y q} t)
