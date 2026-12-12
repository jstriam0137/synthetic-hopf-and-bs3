{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Order120 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _≡ᵇ_; _·_)
open import Cubical.Data.Nat.Properties using (≡ᵇ→≡)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→≢)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Fin.Base using (Fin; finj; flast; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
import StemThree.BoundExhaustion as Finite
import StemThree.CyclicPower as Power
open import StemSeven.Residues using (each; reduce)

private
  data Prime : Type₀ where
    p₂ p₃ p₅ : Prime

  target : Prime → Fin 120
  target p₂ = 60 , tt
  target p₃ =  40 , tt
  target p₅ =  24 , tt

  -- Each nonzero residue reaches an element of order 2, 3 or 5.
  -- First separate the three possible submaximal 2-adic valuations.
  -- Then invert the residue modulo 3 or 5.
  choose : ℕ → ℕ × Prime
  choose i with i mod 2 | i mod 4 | i mod 8 | i mod 3 | i mod 5
  ... | 1 | _ | _ | _ | _ = 60 , p₂
  ... | _ | 2 | _ | _ | _ =  30 , p₂
  ... | _ | _ | 4 | _ | _ =  15 , p₂
  ... | _ | _ | _ | 1 | _ =  40 , p₃
  ... | _ | _ | _ | 2 | _ = 80 , p₃
  ... | _ | _ | _ | _ | 1 =  24 , p₅
  ... | _ | _ | _ | _ | 2 = 72 , p₅
  ... | _ | _ | _ | _ | 3 =  48 , p₅
  ... | _ | _ | _ | _ | _ = 96 , p₅

  ok : ℕ → Bool
  ok i = ((fst (choose (suc i)) · suc i) mod 120) ≡ᵇ fst (target (snd (choose (suc i))))

  -- Agda evaluates the complete table of 119 congruences.
  abstract
    test : (i : Fin 119) →
      let j = suc (fst i)
          a , p = choose j
      in pos a ℤ[ ℤGroup/ 120 ]· (j , snd i) ≡ target p
    test i = toℕ-injective {k = 120}
      (reduce 119 (suc (fst i) , snd i) (fst (choose (suc (fst i))))
        ∙ ≡ᵇ→≡ (each 119 ok tt i))

module Generated (G : Group₀) (x : fst G)
  (period : pos 120 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (nonzero-60 : pos 60 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nonzero-40 : pos 40 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nonzero-24 : pos 24 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥) where

  module P = Power.Generated G x 119 period
  open P public using (map; hom)
  private
    module G = GroupStr (snd G)
    nonzero : (p : Prime) → map (target p) ≡ G.1g → Empty.⊥
    nonzero p₂ = nonzero-60
    nonzero p₃ = nonzero-40
    nonzero p₅ = nonzero-24

    impossible : (i : Fin 120) (a : ℕ) (p : Prime)
      → pos a ℤ[ ℤGroup/ 120 ]· i ≡ target p → map i ≡ G.1g → Empty.⊥
    impossible i a p e null = nonzero p
      (sym (cong map e) ∙ homPresℤ· hom i (pos a)
        ∙ cong (pos a ℤ[ G ]·_) null ∙ rUnitℤ· G (pos a))

  kernel-trivial : isInjective hom
  kernel-trivial (0 , _) null = toℕ-injective {k = 120} refl
  kernel-trivial (suc i , q) null = Empty.rec
    (impossible (suc i , q) (fst (choose (suc i))) (snd (choose (suc i)))
      (test (i , q)) null)

  distinct : {i j : Fin 120} → map i ≡ map j → i ≡ j
  distinct = isInjective→isMono hom kernel-trivial

  exhausts : Bound 120 (fst G) → isSurjection map
  exhausts bound = Finite.exhausts {m = 120} bound map distinct

  equivalence : Bound 120 (fst G) → GroupEquiv (ℤGroup/ 120) G
  equivalence bound =
    (map , Finite.finite-equivalence {m = 120} G.is-set bound map distinct) , snd hom

  at-one : (bound : Bound 120 (fst G)) → fst (fst (equivalence bound)) (1 , tt) ≡ x
  at-one bound = G.·IdR x
