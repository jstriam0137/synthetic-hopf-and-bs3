{-# OPTIONS --safe --cubical --guardedness #-}
module StemThree.Cyclic24 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
import StemThree.BoundExhaustion as Finite
import StemThree.CyclicPower as Power

private
  zero twelve eight : Fin 24
  zero = 0 , tt
  twelve = 12 , tt
  eight = 8 , tt

  -- A nonzero residue generates either 12 or 8 under addition modulo 24.
  -- Every displayed equality is checked by normalization of finite arithmetic.
  test : (i : Fin 24) → (i ≡ zero)
    ⊎ ((Σ[ a ∈ ℕ ] (pos a ℤ[ ℤGroup/ 24 ]· i ≡ twelve))
    ⊎ (Σ[ a ∈ ℕ ] (pos a ℤ[ ℤGroup/ 24 ]· i ≡ eight)))
  test (0 , _) = inl (toℕ-injective {k = 24} refl)
  test (1 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (2 , _) = inr (inl (6 , toℕ-injective {k = 24} refl))
  test (3 , _) = inr (inl (4 , toℕ-injective {k = 24} refl))
  test (4 , _) = inr (inl (3 , toℕ-injective {k = 24} refl))
  test (5 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (6 , _) = inr (inl (2 , toℕ-injective {k = 24} refl))
  test (7 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (8 , _) = inr (inr (1 , toℕ-injective {k = 24} refl))
  test (9 , _) = inr (inl (4 , toℕ-injective {k = 24} refl))
  test (10 , _) = inr (inl (6 , toℕ-injective {k = 24} refl))
  test (11 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (12 , _) = inr (inl (1 , toℕ-injective {k = 24} refl))
  test (13 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (14 , _) = inr (inl (6 , toℕ-injective {k = 24} refl))
  test (15 , _) = inr (inl (4 , toℕ-injective {k = 24} refl))
  test (16 , _) = inr (inr (2 , toℕ-injective {k = 24} refl))
  test (17 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (18 , _) = inr (inl (2 , toℕ-injective {k = 24} refl))
  test (19 , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (20 , _) = inr (inl (3 , toℕ-injective {k = 24} refl))
  test (suc (20) , _) = inr (inl (4 , toℕ-injective {k = 24} refl))
  test (suc (suc (20)) , _) = inr (inl (6 , toℕ-injective {k = 24} refl))
  test (suc (suc (suc (20))) , _) = inr (inl (12 , toℕ-injective {k = 24} refl))
  test (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (i)))))))))))))))))))))))) , p) = Empty.rec p

module Generated (G : Group₀) (x : fst G)
  (period : pos 24 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (nonzero-twelve : pos 12 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nonzero-eight : pos 8 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥) where
  module P = Power.Generated G x 23 period
  open P public using (map; hom)
  private
    module G = GroupStr (snd G)
    kills-multiple : (i j : Fin 24) (a : ℕ)
      → pos a ℤ[ ℤGroup/ 24 ]· i ≡ j
      → map i ≡ G.1g → map j ≡ G.1g
    kills-multiple i j a p null = sym (cong map p) ∙ homPresℤ· hom i (pos a)
      ∙ cong (pos a ℤ[ G ]·_) null ∙ rUnitℤ· G (pos a)

  kernel-trivial : isInjective hom
  kernel-trivial i null with test i
  ... | inl p = p
  ... | inr (inl (a , p)) = Empty.rec (nonzero-twelve (kills-multiple i twelve a p null))
  ... | inr (inr (a , p)) = Empty.rec (nonzero-eight (kills-multiple i eight a p null))

  distinct : {i j : Fin 24} → map i ≡ map j → i ≡ j
  distinct = isInjective→isMono hom kernel-trivial

  exhausts : Bound 24 (fst G) → isSurjection map
  exhausts bound = Finite.exhausts {m = 24} bound map distinct

  equivalence : Bound 24 (fst G) → GroupEquiv (ℤGroup/ 24) G
  equivalence bound =
    (map , Finite.finite-equivalence {m = 24} G.is-set bound map distinct) , snd hom

  at-one : (bound : Bound 24 (fst G)) → fst (fst (equivalence bound)) (1 , tt) ≡ x
  at-one bound = G.·IdR x
