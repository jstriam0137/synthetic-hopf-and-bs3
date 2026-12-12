{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Cyclic240 where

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

-- In a group of size at most n+1, distinct powers from 0 through n
-- already force the period n+1. This version needs no prior exponent.
module Distinct (G : Group₀) (x : fst G) (n : ℕ) where
  private module G = GroupStr (snd G)
  powers : Fin (suc n) → fst G
  powers i = pos (fst i) ℤ[ G ]· x

  module From (bound : Bound (suc n) (fst G))
    (inject : {i j : Fin (suc n)} → powers i ≡ powers j → i ≡ j) where
    exhausts : isSurjection powers
    exhausts = Finite.exhausts {m = suc n} bound powers inject

    private
      close : (i : Fin (suc n)) → powers i ≡ pos (suc n) ℤ[ G ]· x
            → pos (suc n) ℤ[ G ]· x ≡ G.1g
      close (0 , _) p = sym p
      close (suc i , q) p =
        Empty.rec (<ᵗ→≢ {i} {n} q (cong fst
          (inject {finj {k = n} (i , q)} {flast {k = n}}
            (GroupTheory.·CancelL G x p))))

    period : pos (suc n) ℤ[ G ]· x ≡ G.1g
    period = PT.rec (G.is-set _ _) (λ { (i , p) → close i p })
      (exhausts (pos (suc n) ℤ[ G ]· x))

    equivalence : GroupEquiv (ℤGroup/ suc n) G
    equivalence =
      (powers , Finite.finite-equivalence {m = suc n} G.is-set bound powers inject)
      , snd (Power.Generated.hom G x n period)

private
  data Prime : Type₀ where
    p₂ p₃ p₅ : Prime

  target : Prime → Fin 240
  target p₂ = 120 , tt
  target p₃ =  80 , tt
  target p₅ =  48 , tt

  -- Each nonzero residue reaches an element of order 2, 3 or 5.
  -- First separate the four possible submaximal 2-adic valuations.
  -- Then invert the residue modulo 3 or 5.
  choose : ℕ → ℕ × Prime
  choose i with i mod 2 | i mod 4 | i mod 8 | i mod 16 | i mod 3 | i mod 5
  ... | 1 | _ | _ | _ | _ | _ = 120 , p₂
  ... | _ | 2 | _ | _ | _ | _ =  60 , p₂
  ... | _ | _ | 4 | _ | _ | _ =  30 , p₂
  ... | _ | _ | _ | 8 | _ | _ =  15 , p₂
  ... | _ | _ | _ | _ | 1 | _ =  80 , p₃
  ... | _ | _ | _ | _ | 2 | _ = 160 , p₃
  ... | _ | _ | _ | _ | _ | 1 =  48 , p₅
  ... | _ | _ | _ | _ | _ | 2 = 144 , p₅
  ... | _ | _ | _ | _ | _ | 3 =  96 , p₅
  ... | _ | _ | _ | _ | _ | _ = 192 , p₅

  ok : ℕ → Bool
  ok i = ((fst (choose (suc i)) · suc i) mod 240) ≡ᵇ fst (target (snd (choose (suc i))))

  -- Agda evaluates the complete table of 239 congruences.
  abstract
    test : (i : Fin 239) →
      let j = suc (fst i)
          a , p = choose j
      in pos a ℤ[ ℤGroup/ 240 ]· (j , snd i) ≡ target p
    test i = toℕ-injective {k = 240}
      (reduce 239 (suc (fst i) , snd i) (fst (choose (suc (fst i))))
        ∙ ≡ᵇ→≡ (each 239 ok tt i))

module Generated (G : Group₀) (x : fst G)
  (period : pos 240 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (nonzero-120 : pos 120 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nonzero-80 : pos 80 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nonzero-48 : pos 48 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥) where

  module P = Power.Generated G x 239 period
  open P public using (map; hom)
  private
    module G = GroupStr (snd G)
    nonzero : (p : Prime) → map (target p) ≡ G.1g → Empty.⊥
    nonzero p₂ = nonzero-120
    nonzero p₃ = nonzero-80
    nonzero p₅ = nonzero-48

    impossible : (i : Fin 240) (a : ℕ) (p : Prime)
      → pos a ℤ[ ℤGroup/ 240 ]· i ≡ target p → map i ≡ G.1g → Empty.⊥
    impossible i a p e null = nonzero p
      (sym (cong map e) ∙ homPresℤ· hom i (pos a)
        ∙ cong (pos a ℤ[ G ]·_) null ∙ rUnitℤ· G (pos a))

  kernel-trivial : isInjective hom
  kernel-trivial (0 , _) null = toℕ-injective {k = 240} refl
  kernel-trivial (suc i , q) null = Empty.rec
    (impossible (suc i , q) (fst (choose (suc i))) (snd (choose (suc i)))
      (test (i , q)) null)

  distinct : {i j : Fin 240} → map i ≡ map j → i ≡ j
  distinct = isInjective→isMono hom kernel-trivial

  exhausts : Bound 240 (fst G) → isSurjection map
  exhausts bound = Finite.exhausts {m = 240} bound map distinct

  equivalence : Bound 240 (fst G) → GroupEquiv (ℤGroup/ 240) G
  equivalence bound =
    (map , Finite.finite-equivalence {m = 240} G.is-set bound map distinct) , snd hom

  at-one : (bound : Bound 240 (fst G)) → fst (fst (equivalence bound)) (1 , tt) ≡ x
  at-one bound = G.·IdR x
