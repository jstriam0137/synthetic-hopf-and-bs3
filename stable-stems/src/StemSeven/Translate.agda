{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Translate where

-- A subset with at least half the elements controls the values of
-- group homomorphisms on squares. It need not itself be a subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin⊎Fin-Fin+; pigeonhole-special)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Functions.Embedding using (_↪_; isEmbedding→Inj)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound; Labels)

module Positive (n : ℕ) {B : Group₀}
  (bd : Bound (suc n + suc n) (fst B)) (f : Fin (suc n) ↪ fst B) where
  private
    module B = GroupStr (snd B)
    N = suc n
    m = N + N
    P = Fin N ⊎ Fin N
    code : Iso P (Fin m)
    code = Iso-Fin⊎Fin-Fin+ {n = N} {m = N}
    a = fst f
    inj : (i j : Fin N) → a i ≡ a j → i ≡ j
    inj = isEmbedding→Inj (snd f)

  Hit : fst B → Type₀
  Hit v = Σ[ i ∈ Fin N ] Σ[ j ∈ Fin N ]
    ((a i ≡ v B.· a j) ⊎ (a i ≡ (pos 2 ℤ[ B ]· v) B.· a j))

  private
    module At (v : fst B) where
      -- Compare the first two translates and one point from the third.
      row : P → fst B
      row (inl i) = a i
      row (inr j) = v B.· a j

      special = v B.· (v B.· a fzero)
      family : Fin (suc m) → fst B
      family (0 , _) = special
      family (suc i , r) = row (Iso.inv code (i , r))

      extra : (p : P) → row p ≡ special → Hit v
      extra (inl i) q = i , fzero , inr (q ∙ B.·Assoc _ _ _
        ∙ cong (B._· a fzero) (cong (v B.·_) (sym (B.·IdR v))))
      extra (inr i) q = i , fzero , inl (GroupTheory.·CancelL B v q)

      rows : (p q : P) → ¬ p ≡ q → row p ≡ row q → Hit v
      rows (inl i) (inl j) neq e = Empty.rec (neq (cong inl (inj i j e)))
      rows (inr i) (inr j) neq e = Empty.rec (neq (cong inr
        (inj i j (GroupTheory.·CancelL B v e))))
      rows (inl i) (inr j) _ e = i , j , inl e
      rows (inr i) (inl j) _ e = j , i , inl (sym e)

      collide : (i j : Fin (suc m)) → ¬ i ≡ j → family i ≡ family j → Hit v
      collide (0 , _) (0 , _) neq _ = Empty.rec (neq (toℕ-injective {k = suc m} refl))
      collide (0 , _) (suc j , q) _ e = extra (Iso.inv code (j , q)) (sym e)
      collide (suc i , p) (0 , _) _ e = extra (Iso.inv code (i , p)) e
      collide (suc i , p) (suc j , q) neq e =
        rows (Iso.inv code (i , p)) (Iso.inv code (j , q))
          (λ h → neq (toℕ-injective {k = suc m} (cong suc (cong fst
            (sym (Iso.sec code (i , p)) ∙ cong (Iso.fun code) h ∙ Iso.sec code (j , q)))))) e

      solve : Labels {l = suc m} m family → Hit v
      solve (label , controls) = let i , j , neq , eq = pigeonhole-special {n = m} label
        in collide i j neq (controls i j eq)

  abstract
    collision : (v : fst B) → T.∥ Hit v ∥₁
    collision v = T.map (At.solve v) (bd (suc m) (At.family v))

    agree : {C : Group₀} (u w : GroupHom B C)
      → ((i : Fin N) → fst u (a i) ≡ fst w (a i))
      → (v : fst B) → fst u (pos 2 ℤ[ B ]· v) ≡ fst w (pos 2 ℤ[ B ]· v)
    agree {C} u w same v = T.rec (C.is-set _ _) conclude (collision v)
      where
      module C = GroupStr (snd C)
      open IsGroupHom
      compare : (i j : Fin N) (z : fst B) → a i ≡ z B.· a j → fst u z ≡ fst w z
      compare i j z q = GroupTheory.·CancelR C (fst w (a j))
        (cong (fst u z C.·_) (sym (same j)) ∙ sym (pres· (snd u) z (a j))
          ∙ cong (fst u) (sym q) ∙ same i ∙ cong (fst w) q ∙ pres· (snd w) z (a j))

      conclude : Hit v → fst u (pos 2 ℤ[ B ]· v) ≡ fst w (pos 2 ℤ[ B ]· v)
      conclude (i , j , inl q) = homPresℤ· u v (pos 2)
        ∙ cong (pos 2 ℤ[ C ]·_) (compare i j v q) ∙ sym (homPresℤ· w v (pos 2))
      conclude (i , j , inr q) = compare i j (pos 2 ℤ[ B ]· v) q

collision : {B : Group₀} (bd : Bound 240 (fst B)) (f : Fin 120 ↪ fst B) (v : fst B)
  → T.∥ Σ[ i ∈ Fin 120 ] Σ[ j ∈ Fin 120 ]
    ((fst f i ≡ GroupStr._·_ (snd B) v (fst f j)) ⊎
     (fst f i ≡ GroupStr._·_ (snd B) (pos 2 ℤ[ B ]· v) (fst f j))) ∥₁
collision {B} = Positive.collision 119 {B}

agree : {B C : Group₀} (bd : Bound 240 (fst B)) (f : Fin 120 ↪ fst B)
  (u w : GroupHom B C) → ((i : Fin 120) → fst u (fst f i) ≡ fst w (fst f i))
  → (v : fst B) → fst u (pos 2 ℤ[ B ]· v) ≡ fst w (pos 2 ℤ[ B ]· v)
agree {B} {C} bd f = Positive.agree 119 {B} bd f {C}
