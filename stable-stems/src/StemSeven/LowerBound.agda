{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.LowerBound where

-- An eight-divisibility detector on x and an independent element y
-- of order fifteen exhibit 120 distinct classes. The argument does not
-- assume any period for x or any commutativity of the ambient group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_; _≡ᵇ_)
open import Cubical.Data.Nat.Mod using (_mod_; mod-rCancel)
open import Cubical.Data.Nat.Properties using (·-comm; ≡ᵇ→≡)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power
open import StemSeven.FifteenIndex using (module Order15)
open import StemSeven.Residues using (each)

private
  Pair = Fin 8 × Fin 15
  code : Iso Pair (Fin 120)
  code = Iso-Fin×Fin-Fin· {n = 8} {m = 15}

  check : ℕ → Bool
  check i = (((15 · i) · 15) mod 8) ≡ᵇ i

  abstract
    read-index : (i : Fin 8) → ((15 · fst i) · 15) mod 8 ≡ fst i
    read-index i = ≡ᵇ→≡ (each 8 check tt i)

module On (B : Group₀) (x : fst B)
  (detect : (n : ℕ) → pos n ℤ[ B ]· x ≡ GroupStr.1g (snd B) → n mod 8 ≡ 0)
  (y : fst B) (p : pos 15 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (three : ¬ pos 5 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (five : ¬ pos 3 ℤ[ B ]· y ≡ GroupStr.1g (snd B)) where

  private
    module B = GroupStr (snd B)
    module M = GroupStr (snd (ℤGroup/ 15))
    module Y = Order15 B y p three five
    open Power.Generated B y 14 p using (map; hom)
    open IsGroupHom
    pow : ℕ → fst B
    pow n = pos n ℤ[ B ]· x
    row : ℕ → Fin 15 → fst B
    row n j = pow n B.· map j

    -- Cancel common powers of x on the left. At the last step the
    -- surviving power of x is a difference of two powers of y.
    abstract
      cross : (n : ℕ) (j k : Fin 15) → row n j ≡ row 0 k → (n · 15) mod 8 ≡ 0
      cross n j k q = cong (_mod 8) (·-comm n 15)
        ∙ detect (15 · n) (multiply B x 15 n
          ∙ cong (pos 15 ℤ[ B ]·_) (sym diff) ∙ Y.annihilates (k M.· M.inv j))
        where
        diff : map (k M.· M.inv j) ≡ pow n
        diff = pres· (snd hom) k (M.inv j) ∙ cong₂ B._·_
          (sym (q ∙ B.·IdL (map k))) (presinv (snd hom) j)
          ∙ sym (B.·Assoc _ _ _) ∙ cong (pow n B.·_) (B.·InvR (map j)) ∙ B.·IdR _

      read : (n m : ℕ) (j k : Fin 15) → row n j ≡ row m k
        → (n · 15) mod 8 ≡ (m · 15) mod 8
      read 0 m j k q = sym (cross m k j (sym q))
      read (suc n) 0 j k q = cross (suc n) j k q
      read (suc n) (suc m) j k q = mod-rCancel 8 15 (n · 15)
        ∙ cong (λ t → (15 + t) mod 8)
          (read n m j k (GroupTheory.·CancelL B x
            (B.·Assoc _ _ _ ∙ q ∙ sym (B.·Assoc _ _ _))))
        ∙ sym (mod-rCancel 8 15 (m · 15))

  grid : Fin 8 × Fin 15 → fst B
  grid (i , j) = (pos (15 · fst i) ℤ[ B ]· x) B.· (pos (fst j) ℤ[ B ]· y)

  abstract
    injective : {u v : Fin 8 × Fin 15} → grid u ≡ grid v → u ≡ v
    injective {i , j} {k , l} q = ΣPathP (left , right)
      where
      left : i ≡ k
      left = toℕ-injective {k = 8}
        (sym (read-index i) ∙ read (15 · fst i) (15 · fst k) j l q ∙ read-index k)
      right : j ≡ l
      right = Y.mono (GroupTheory.·CancelL B (pow (15 · fst k))
        (cong (λ t → row (15 · fst t) j) (sym left) ∙ q))

  enumerate : Fin 120 → fst B
  enumerate a = grid (Iso.inv code a)

  abstract
    distinct : {i j : Fin 120} → enumerate i ≡ enumerate j → i ≡ j
    distinct {i} {j} q = sym (Iso.sec code i) ∙ cong (Iso.fun code) (injective {Iso.inv code i} {Iso.inv code j} q) ∙ Iso.sec code j

  embedding : Fin 120 ↪ fst B
  embedding = enumerate , injEmbedding B.is-set distinct

  -- With a matching upper bound the 120 exhibited elements exhaust B.
  -- In that case 8x belongs to the order-fifteen subgroup.
  module Bounded (bound : Bound 120 (fst B)) where
    equivalence : Fin 120 ≃ fst B
    equivalence = enumerate , finite-equivalence {m = 120} B.is-set bound enumerate distinct

    private
      abstract
        solve : (i : Fin 8) (j : Fin 15) → grid (i , j) ≡ pow 8 → map j ≡ pow 8
        solve i j q = sym (B.·IdL (map j)) ∙ cong (λ t → row (15 · t) j) zero ∙ q
          where
          zero : 0 ≡ fst i
          zero = read 8 (15 · fst i) fzero j (B.·IdR (pow 8) ∙ sym q) ∙ read-index i

    abstract
      eight : Σ[ j ∈ Fin 15 ] pos (fst j) ℤ[ B ]· y ≡ pos 8 ℤ[ B ]· x
      eight = snd pair , solve (fst pair) (snd pair) (secEq equivalence (pow 8))
        where
        pair : Pair
        pair = Iso.inv code (invEq equivalence (pow 8))

      period : pos 120 ℤ[ B ]· x ≡ B.1g
      period = multiply B x 15 8 ∙ cong (pos 15 ℤ[ B ]·_) (sym (snd eight))
        ∙ Y.annihilates (fst eight)
