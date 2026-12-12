{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddUnit where

-- A finite test of both odd components. Only the residue modulo
-- 15 is needed once the binary computation has been supplied.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; snotz; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type; _and_; isProp-Bool→Type)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Residues using (left; right; reduce)
open import Cubical.Data.Nat.Mod using (zero-charac-gen)
import StemSeven.TorsionTransfer as TT

Z = ℤGroup/ 15
module M = GroupStr (snd Z)
Nonzero : ℕ → Fin 15 → Type₀
Nonzero n i = ¬ pos n ℤ[ Z ]· i ≡ M.1g

private
  live : Fin 15 → Bool
  live (zero , _) = false
  live (suc _ , _) = true
  yes : (i : Fin 15) → Bool→Type (live i) → ¬ i ≡ M.1g
  yes (suc _ , _) _ p = snotz (cong fst p)
  give : (i : Fin 15) → (¬ i ≡ M.1g) → Bool→Type (live i)
  give (zero , _) e = e (toℕ-injective {k = 15} refl)
  give (suc _ , _) _ = tt
  both : (a b : Bool) → Bool→Type a → Bool→Type b → Bool→Type (a and b)
  both true b _ p = p

test : Fin 15 → Bool
test i = live (pos 5 ℤ[ Z ]· i) and live (pos 3 ℤ[ Z ]· i)
Unit : Fin 15 → Type₀
Unit i = Bool→Type (test i)
prop : (i : Fin 15) → isProp (Unit i)
prop i = isProp-Bool→Type (test i)

-- The eight accepting residues are exactly the units modulo 15.
allowed : ℕ → Bool
allowed 1 = true
allowed 2 = true
allowed 4 = true
allowed 7 = true
allowed 8 = true
allowed 11 = true
allowed 13 = true
allowed 14 = true
allowed _ = false

abstract
  verify : (i : Fin 15) → test i ≡ allowed (fst i)
  verify (0 , _) = refl
  verify (1 , _) = refl
  verify (2 , _) = refl
  verify (3 , _) = refl
  verify (4 , _) = refl
  verify (5 , _) = refl
  verify (6 , _) = refl
  verify (7 , _) = refl
  verify (8 , _) = refl
  verify (9 , _) = refl
  verify (10 , _) = refl
  verify (11 , _) = refl
  verify (12 , _) = refl
  verify (13 , _) = refl
  verify (14 , _) = refl
  verify (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (n))))))))))))))) , ())

  period : (i : Fin 15) → pos 15 ℤ[ Z ]· i ≡ M.1g
  period i = toℕ-injective {k = 15} (reduce 14 i 15
    ∙ cong (Cubical.Data.Nat.Mod._mod 15) (·-comm 15 (fst i)) ∙ zero-charac-gen 15 (fst i))

module For (A : Group₀) (χ : GroupHom A Z)
  (kernel : (x : fst A) → isInKer χ x → pos 128 ℤ[ A ]· x ≡ GroupStr.1g (snd A))
  where
  module H = GroupStr (snd A)
  private
    open IsGroupHom
    act : ℕ → fst A → fst A
    act n x = pos n ℤ[ A ]· x
    abstract
      forward : (n : ℕ) (x : fst A) → Nonzero n (fst χ x) → ¬ act (16 · n) x ≡ H.1g
      forward n x nz p = nz (sym (snd (TT.inverse 15 16 1 1 refl) Z y (period y))
        ∙ cong (pos 1 ℤ[ Z ]·_) (cong (pos 16 ℤ[ Z ]·_) (sym (homPresℤ· χ x (pos n)))
          ∙ sym (homPresℤ· χ (act n x) (pos 16)) ∙ cong (fst χ) (sym (multiply A x 16 n) ∙ p)
          ∙ pres1 (snd χ)) ∙ rUnitℤ· Z (pos 1))
        where
        y : Fin 15
        y = pos n ℤ[ Z ]· fst χ x

      back : (n : ℕ) (x : fst A) → act 15 (act (16 · n) x) ≡ H.1g →
        (¬ act (16 · n) x ≡ H.1g) → Nonzero n (fst χ x)
      back n x q nz p = nz (sym (snd (TT.inverse 15 128 2 17 refl) A (act (16 · n) x) q)
        ∙ cong (act 2) (kernel _ (cong (fst χ) (multiply A x 16 n)
          ∙ homPresℤ· χ (act n x) (pos 16)
          ∙ cong (pos 16 ℤ[ Z ]·_) (homPresℤ· χ x (pos n) ∙ p)
          ∙ rUnitℤ· Z (pos 16))) ∙ rUnitℤ· A (pos 2))

      closed : (n : ℕ) (x : fst A) → act 240 x ≡ H.1g → act 15 (act (16 · n) x) ≡ H.1g
      closed n x p = sym (multiply A x 15 (16 · n)) ∙ cong (λ k → act k x)
        (Cubical.Data.Nat.·-assoc 15 16 n ∙ ·-comm 240 n) ∙ multiply A x n 240
        ∙ cong (act n) p ∙ rUnitℤ· A (pos n)

  abstract
    Pass : fst A → Type₀
    Pass x = Unit (fst χ x)
    unfold : (x : fst A) → Pass x ≡ Unit (fst χ x)
    unfold x = refl
  Tests : fst A → Type₀
  Tests x = (¬ act 80 x ≡ H.1g) × (¬ act 48 x ≡ H.1g)
  abstract
    detects : (x : fst A) → Pass x → Tests x
    detects x p = forward 5 x (yes a (left (live a) (live b) p)) ,
      forward 3 x (yes b (right (live a) (live b) p))
      where
      a b : Fin 15
      a = pos 5 ℤ[ Z ]· fst χ x
      b = pos 3 ℤ[ Z ]· fst χ x

    complete : (x : fst A) → act 240 x ≡ H.1g → Tests x → Pass x
    complete x p (r , s) = both (live a) (live b) (give a (back 5 x (closed 5 x p) r))
      (give b (back 3 x (closed 3 x p) s))
      where
      a b : Fin 15
      a = pos 5 ℤ[ Z ]· fst χ x
      b = pos 3 ℤ[ Z ]· fst χ x
  abstract
    proposition : (x : fst A) → isProp (Pass x)
    proposition x = prop (fst χ x)
    listed : (x : fst A) → test (fst χ x) ≡ allowed (fst (fst χ x))
    listed x = verify (fst χ x)
    passes-one : (v : fst A) → fst χ v ≡ (1 , tt) → Pass v
    passes-one v p = subst Unit (sym p) tt
