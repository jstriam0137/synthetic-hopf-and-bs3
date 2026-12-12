{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Index240 where

-- A bound on the whole group suffices. The image of a lower suspension
-- need not be computed. Neither x nor the group has an assumed period.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_; _≡ᵇ_)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_)
open import Cubical.Data.Nat.Properties using (≡ᵇ→≡; ≡→≡ᵇ; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; finj; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; pigeonhole)
open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; not; _or_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power
import StemSeven.Combine as Combine
open import StemSeven.FifteenIndex using (module Order15)
open import StemSeven.Residues using (each; reduce)

private
  -- For 1 ≤ d ≤ 16 the condition 8 ∣ 15d leaves only d = 8 or d = 16.
  -- In either case 15d divides 240.
  factor : ℕ → ℕ
  factor d = quotient 16 / d

  check : ℕ → Bool
  check i = not (((15 · suc i) mod 8) ≡ᵇ 0) or ((factor (suc i) · (15 · suc i)) ≡ᵇ 240)

  apply : (a b : Bool) → Bool→Type (not a or b) → Bool→Type a → Bool→Type b
  apply true b p _ = p

  abstract
    divides : (i : Fin 16) → (15 · suc (fst i)) mod 8 ≡ 0
      → factor (suc (fst i)) · (15 · suc (fst i)) ≡ 240
    divides i p = ≡ᵇ→≡ (apply (((15 · suc (fst i)) mod 8) ≡ᵇ 0)
      ((factor (suc (fst i)) · (15 · suc (fst i))) ≡ᵇ 240) (each 16 check tt i) (≡→≡ᵇ p))

    code : Iso (Fin 17 × Fin 15) (Fin 255)
    code = Iso-Fin×Fin-Fin· {n = 17} {m = 15}

module On (B : Group₀) (x : fst B)
  (detect : (n : ℕ) → pos n ℤ[ B ]· x ≡ GroupStr.1g (snd B) → n mod 8 ≡ 0)
  (y : fst B) (p : pos 15 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (three : ¬ pos 5 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (five : ¬ pos 3 ℤ[ B ]· y ≡ GroupStr.1g (snd B))
  (bd : Bound 240 (fst B)) where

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

    Goal = pow 240 ≡ B.1g

    -- A collision of different rows puts a positive power d·x in the
    -- fifteen-element subgroup. A collision in one row is impossible.
    Cross : ℕ → Type₀
    Cross n = (i : Fin n) (j k : Fin 15) → row (suc (fst i)) j ≡ row 0 k → Goal

    abstract
      cross : Cross 16
      cross i j k q = cong pow (sym (divides i (detect (15 · d) killed)))
        ∙ multiply B x (factor d) (15 · d)
        ∙ cong (pos (factor d) ℤ[ B ]·_) killed ∙ rUnitℤ· B (pos (factor d))
        where
        d : ℕ
        d = suc (fst i)
        diff : map (k M.· M.inv j) ≡ pow d
        diff = pres· (snd hom) k (M.inv j) ∙ cong₂ B._·_
          (sym (q ∙ B.·IdL (map k))) (presinv (snd hom) j)
          ∙ sym (B.·Assoc _ _ _) ∙ cong (pow d B.·_) (B.·InvR (map j)) ∙ B.·IdR _
        killed : pow (15 · d) ≡ B.1g
        killed = multiply B x 15 d ∙ cong (pos 15 ℤ[ B ]·_) (sym diff)
          ∙ Y.annihilates (k M.· M.inv j)

      collision : (n : ℕ) → Cross n → (a b : Fin (suc n) × Fin 15) → ¬ a ≡ b
        → row (fst (fst a)) (snd a) ≡ row (fst (fst b)) (snd b) → Goal
      collision n f ((0 , r) , j) ((0 , s) , k) neq q = Empty.rec
        (neq (cong₂ _,_ (toℕ-injective {k = suc n} refl)
          (Y.mono (GroupTheory.·CancelL B B.1g q))))
      collision n f ((suc i , r) , j) ((0 , _) , k) _ q = f (i , r) j k q
      collision n f ((0 , _) , j) ((suc l , s) , k) _ q = f (l , s) k j (sym q)
      collision (suc n) f ((suc i , r) , j) ((suc l , s) , k) neq q =
        collision n (λ t → f (finj {k = n} t)) ((i , r) , j) ((l , s) , k)
          (λ e → neq (cong (λ a → fsuc {k = suc n} (fst a) , snd a) e))
          (GroupTheory.·CancelL B x (B.·Assoc _ _ _ ∙ q ∙ sym (B.·Assoc _ _ _)))

    family : Fin 255 → fst B
    family z = row (fst (fst (Iso.inv code z))) (snd (Iso.inv code z))

    abstract
      solve : Labels {l = 255} 240 family → Goal
      solve (label , control) =
        let i , j , neq , eq = pigeonhole {m = 240} {n = 255} (14 , refl) label
        in collision 16 cross (Iso.inv code i) (Iso.inv code j)
          (λ e → neq (sym (Iso.sec code i) ∙ cong (Iso.fun code) e ∙ Iso.sec code j))
          (control i j eq)

  abstract
    period : pos 240 ℤ[ B ]· x ≡ B.1g
    period = T.rec (B.is-set _ _) solve (bd 255 family)

  module Cyclic (comm : (a b : fst B) → a B.· b ≡ b B.· a)
    (two : ¬ pos 120 ℤ[ B ]· x ≡ B.1g) where
    private
      abstract
        period-y : pos 120 ℤ[ B ]· y ≡ B.1g
        period-y = multiply B y 8 15 ∙ cong (pos 8 ℤ[ B ]·_) p ∙ rUnitℤ· B (pos 8)

        read-y : (n : ℕ) → pos n ℤ[ B ]· y ≡ B.1g → (n · 1) mod 15 ≡ 0
        read-y n q = sym (reduce 14 (1 , tt) n) ∙ cong fst
          (Y.mono {x = pos n ℤ[ ℤGroup/ 15 ]· (1 , tt)} {y = (0 , tt)}
            (homPresℤ· hom (1 , tt) (pos n)
            ∙ cong (pos n ℤ[ B ]·_) (B.·IdR y) ∙ q))

      module Result = Combine.On B comm x y y period period-y period-y two
        (λ q → snotz (read-y 40 q)) (λ q → snotz (read-y 24 q)) bd
    open Result public using (generator; equivalence; at-one)
